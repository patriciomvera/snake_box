import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s35622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 8560136018197622521894) (lf 57349)) (node (lf 1564833) (lf 927831143905607708) (lf 1564833) (lf 1564833)) (node (lf 1712331) (lf 123156577386536) (lf 1712331) (lf 1712331)) (node (lf 9076870068535266164902) (lf 15570108479) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9739988966106397196292) (lf 3375405) (lf 134154512400466) (lf 9739988966106397196292)) (node (lf 1333122667058085924) (lf 981890282822516800) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 118211795902611) (lf 136353267253326) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 1062972121565462608) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 1548437) (lf 9663873040) (lf 1548437) (lf 1548437)) (node (lf 53332287348821) (lf 860280996443275272) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 6272559594774731063308) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135012671898730652) (lf 16107044888) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 12986944728738332016672) (lf 1044916484390510612) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9298289549712696230074) (lf 7305793440084505690132) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335435) (lf 3211529) (lf 8707709972986590625834) (lf 1335435)) (node (lf 6509830173) (lf 11275624488) (lf 6509830173) (lf 6509830173)) (node (lf 1941645) (lf 9150593962542034059310) (lf 1941645) (lf 1941645)) (node (lf 9150666052579048063144) (lf 1062972119552196658) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2885804043) (lf 3408183) (lf 7969885260326791331908) (lf 2885804043)) (node (lf 1053944579064422562) (lf 15033983072) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 138553095848026) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 1099008066416705644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936836693155233932) (lf 3440993) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499305) (lf 8265006115321614434320) (lf 1499305) (lf 1499305)) (node (lf 136904298930389) (lf 1062972116733624328) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130775) (lf 93467883945996) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 819744752043212816) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 1135043453861691416) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 115455096930340) (lf 1990885) (lf 1990885)) (node (lf 17249050861) (lf 936839987327189028) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 114361826410556) (lf 9463472261)) (node (lf 319523) (lf 963877534318641198) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 119859250413626) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 972885278027612228) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957195) (lf 3506497) (lf 9003074066341757288518) (lf 1140957195)) (node (lf 1351139265865875468) (lf 1080977173353726030) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 16443449557) (lf 8265105231896812109908) (lf 16443449557) (lf 16443449557)) (node (lf 7852679251) (lf 972852292208590856) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 3342697) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 954848888546885656) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846119115) (lf 1004410478438940684) (lf 16846119115) (lf 16846119115)) (node (lf 13872528070710125199448) (lf 7748434228663000907788) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10478020867438799962124) (lf 89620666875928) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940565910645915652) (lf 116558702215196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 1004413778718703654) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 14496235556) (lf 974943) (lf 974943)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 118760544075846) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 1135014320695902262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573265) (lf 131954281152576) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980484325) (lf 1099000917913403462) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3244363) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 1080983768276009050) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215052822) (lf 14965792804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 129751499767816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 3375481) (lf 10537312389) (lf 10537312389)) (node (lf 8389107771) (lf 12214255640) (lf 8389107771) (lf 8389107771)) (node (lf 16980385949) (lf 122605478903828) (lf 16980385949) (lf 16980385949)) (node (lf 9445854497302812360920) (lf 91269397528596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684861581) (lf 123158389325848) (lf 12684861581) (lf 12684861581)) (node (lf 8486466157489704943750) (lf 9150593952646429409308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1062972119015325738) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 1062968266563715108) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 17248952513) (lf 8560199068592405823526) (lf 155655)) (node (lf 1564827) (lf 981874339434151964) (lf 1564827) (lf 1564827)) (node (lf 1941707) (lf 8265069178910537269288) (lf 1941707) (lf 1941707)) (node (lf 66528037642281) (lf 15839256684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9740061028098951421956) (lf 3506477) (lf 129757942218856) (lf 9740061028098951421956)) (node (lf 128104447402121) (lf 1135012670153392192) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092909203) (lf 123159530176596) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 1004421478253002834) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512728588) (lf 3490135) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134153036513428) (lf 7084252365015470014480) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332287348761) (lf 1004400582565707784) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114405) (lf 8559955859918876213260) (lf 16712114405) (lf 16712114405))) (node (node (lf 48929945329673) (lf 89619861889040) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 1008919572671741976) (lf 516143) (lf 516143)) (node (lf 15101272273) (lf 122606955348004) (lf 15101272273) (lf 15101272273)) (node (lf 68727329366077) (lf 8560172037099036901396) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 103366038880306) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 981891932425502760) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806795) (lf 116560447045686) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117024664621449384) (lf 936852082962071612) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 80396297311661228071944203) (lf 3522871) (lf 9002947964452679057476) (lf 80396297311661228071944203)) (node (lf 4093992997) (lf 16107724912) (lf 4093992997) (lf 4093992997)) (node (lf 64327135043605) (lf 136355548954736) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 6272523563778688778248) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 3539297) (lf 1812111379) (lf 1812111379)) (node (lf 1581225) (lf 119856431841296) (lf 1581225) (lf 1581225)) (node (lf 136354006221012) (lf 76972189581324) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577781943) (lf 8707628891700623392780) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 864780748316999696) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 127550328922148) (lf 1990887) (lf 1990887)) (node (lf 139104664527037) (lf 11408850980) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 129754989428796) (lf 13221601413)) (node (lf 1400995) (lf 878304194132918326) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 138550948364346) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613))) (node (node (lf 1946263557) (lf 3195205) (lf 9003074068540780544074) (lf 1946263557)) (node (lf 11142328850567594852366) (lf 981901277938794580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704738771093) (lf 8855446079352376918102) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332435) (lf 93467615510536) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1134992876326060056) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843419) (lf 1004413776973873164) (lf 1843419) (lf 1843419)) (node (lf 16712130793) (lf 8707745985290935238668) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361557) (lf 107214597963800) (lf 10537361557) (lf 10537361557)) (node (lf 1630279) (lf 131951865233436) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 1044932977064558628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 118760812511306) (lf 13355835527)) (node (lf 100617059360903) (lf 927843788759089210) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948497) (lf 8265096213702441074752) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3490127) (lf 5301723143) (lf 5301723143)) (node (lf 12550856883) (lf 1135026965952036954) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 122608834625599) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415253) (lf 7748515291257270468616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 12482723864) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266031145116) (lf 14966489108) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 8389615675) (lf 97866467393556) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 138549404860440) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 8855220874082240544808) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047274535) (lf 14966816828) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 1099008059235991588) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 107763548586026) (lf 1204357)) (node (lf 1826967) (lf 1080953531236483100) (lf 1826967) (lf 1826967)) (node (lf 15906513093) (lf 105564793733166) (lf 15906513093) (lf 15906513093)) (node (lf 13282196226605860044840) (lf 16376389748) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 79174032212100) (lf 3457327) (lf 9002947954557074407474) (lf 79174032212100)) (node (lf 3959808043) (lf 14228414548) (lf 3959808043) (lf 3959808043)) (node (lf 8929206032956583854226) (lf 119861129461846) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722695761) (lf 1098993765584617535) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059465) (lf 3359067) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437260579116744491030) (lf 8264843985735028801552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865689) (lf 1004411577682149384) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547861) (lf 9395535884) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 105564055560256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564847) (lf 1008923970718318616) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 1826852) (lf 843877) (lf 843877)) (node (lf 14020102025498824900668) (lf 7969939277134040809492) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 114361155321906) (lf 2483101701)) (node (lf 12953329821) (lf 1080956277062393896) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 136351656640566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 1062952873400983612) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3473723) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 7315365931) (lf 16912449603) (lf 7315365931) (lf 7315365931)) (node (lf 119311307530389) (lf 8265096221399022469198) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837160) (lf 666607514057605128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570453523) (lf 3342691) (lf 5570453523) (lf 5570453523)) (node (lf 136352328237224) (lf 138548129792016) (lf 136352328237224) (lf 136352328237224)) (node (lf 67626072694859) (lf 765688908842614796) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393833) (lf 108861046964236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8043618171440365453450) (lf 927848735286345744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 7822239228152575868956) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1004396186532397094) (lf 1925315) (lf 1925315)) (node (lf 1056891) (lf 1062942977795899428) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 114362363281476) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 927848737836482614) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1513271053890756686) (lf 8855446063959214129210) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389501029) (lf 1004417079401119814) (lf 8389501029) (lf 8389501029))) (node (node (lf 86321394720901) (lf 3342661) (lf 9003056058540317540434) (lf 86321394720901)) (node (lf 131403384971407) (lf 981902379597906006) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 8855446081551400173658) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 103363220307976) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 927833887449874456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980336853) (lf 972854491702034444) (lf 16980336853) (lf 16980336853)) (node (lf 17249018101) (lf 8707836057283482812428) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521223348365) (lf 1335320) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 8265069172313467502620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 14966669354) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 945863679390810148) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 115462680232016) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 1080966176089964602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 9150593972437638709312) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 1062960569982378058) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3260753) (lf 11745239183) (lf 11745239183)) (node (lf 16308920467) (lf 1117015865977405536) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 127556167467103) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389332) (lf 7969885227341442498568) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 3375485) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 981890277923356696) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 111060607123476) (lf 16980599019) (lf 16980599019))) (node (node (lf 778267) (lf 878297595318222876) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 8264979106917989695528) (lf 14698537163) (lf 14698537163)) (node (lf 16577798375) (lf 14966898758) (lf 16577798375) (lf 16577798375)) (node (lf 8658034753) (lf 107763280150566) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 118758665027626) (lf 1204359)) (node (lf 1318945) (lf 1134996726765027356) (lf 1318945) (lf 1318945)) (node (lf 15906513037) (lf 123156980039726) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803301) (lf 1004417078058942514) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368641532036) (lf 3195187) (lf 7969930291925018607676) (lf 92368641532036)) (node (lf 102816082649227) (lf 14631329882) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610195) (lf 138552827412566) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577312605488510992464) (lf 1062972122102333528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817673) (lf 3539291) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282290327) (lf 100065222246416) (lf 12282290327) (lf 12282290327)) (node (lf 12691900407449987481624) (lf 1004418174752014344) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 8121147447) (lf 1044912086343516172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 107212047581200) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 1117015860944044056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 122608834625572) (lf 942187) (lf 942187)) (node (lf 139105067180221) (lf 9003056024455457079316) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3490067) (lf 129754318340146) (lf 4630618117)) (node (lf 15101075617) (lf 11678277678) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 8043645209526441345082) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 936856481008582724) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3375425) (lf 7969939304621831503942) (lf 13624500363)) (node (lf 7315169293) (lf 981897981551394894) (lf 7315169293) (lf 7315169293)) (node (lf 134704470319301) (lf 9150566958536455831630) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011597586640) (lf 9002677715489687502856) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 819740897712504856) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696389844702937114) (lf 14966423564) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872528070710259515496) (lf 118756651761676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537050976269) (lf 981891930814890000) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 7822284264148849655836) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1597603) (lf 1004400584578973734) (lf 1597603) (lf 1597603)) (node (lf 1007735) (lf 13288128548) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 129755526299716) (lf 4764852231)) (node (lf 56628540153895) (lf 1008913531129298998) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206735) (lf 116561118134336) (lf 15101206735) (lf 15101206735)) (node (lf 16980484331) (lf 1044943972181205062) (lf 16980484331) (lf 16980484331))) (node (node (lf 702640716170477700) (lf 3293511) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 1117010366271782998) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587159) (lf 9298240000213807661152) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 114358336749576) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 3277173) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 1116985074618007576) (lf 4362575931) (lf 4362575931)) (node (lf 16980336797) (lf 1062926485121916940) (lf 16980336797) (lf 16980336797)) (node (lf 141303956185305) (lf 945837291111481364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894365) (lf 117658683621400) (lf 12684894365) (lf 12684894365)) (node (lf 1035945575865442498) (lf 9150539909450900865052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 1004418177033715754) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 1098986069003108388) (lf 2023647) (lf 2023647)))) (node (node (node (lf 22541666164743) (lf 3375401) (lf 134154378182736) (lf 22541666164743)) (node (lf 22542605918217) (lf 12886237248) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 117661569302606) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 972891875097378896) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3227987) (lf 11745222791) (lf 11745222791)) (node (lf 1466517) (lf 1135039058432458864) (lf 1466517) (lf 1466517)) (node (lf 9076798002144061571222) (lf 1004384089891045384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798484) (lf 8707836055084459556872) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 3506557) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 14227767320) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 936830092729516052) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 127553281785876) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 878304192388087836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 113260972589096) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 13959422032) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 118758396592166) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 7453367402570055188518) (lf 90117)) (node (lf 1826977) (lf 927848736091652124) (lf 1826977) (lf 1826977)) (node (lf 1663173) (lf 131952670539816) (lf 1663173) (lf 1663173)) (node (lf 1908841) (lf 15570821224) (lf 1908841) (lf 1908841))) (node (node (lf 9740061023700435124228) (lf 3391789) (lf 127557845188696) (lf 9740061023700435124228)) (node (lf 1333122667058085896) (lf 1008911880586788928) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 120410819158163) (lf 138552290541646) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 1098992666072973375) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 3408215) (lf 44531361898505) (lf 44531361898505)) (node (lf 2007229) (lf 927820693310210064) (lf 2007229) (lf 2007229)) (node (lf 66526426882133) (lf 9127321608) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662549) (lf 81373255860236) (lf 16443662549) (lf 16443662549))) (node (node (lf 48929945346069) (lf 3441023) (lf 48929945346069) (lf 48929945346069)) (node (lf 532543) (lf 16643981336) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 1062930883168428052) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2072701) (lf 7674728321559367811092) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3293449) (lf 8707746001783609655338) (lf 1597579)) (node (lf 2214797329) (lf 13087604776) (lf 2214797329) (lf 2214797329)) (node (lf 1062963874826322060) (lf 102266795671606) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1080992019110461608) (lf 1099000916571226162) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033287691) (lf 3424567) (lf 9002902928456405270596) (lf 5033287691)) (node (lf 1053937981793255562) (lf 16107044899) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610181) (lf 131956428636256) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107217) (lf 5460866824533992112136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155233928) (lf 3473761) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2039991) (lf 113259361976336) (lf 2039991) (lf 2039991)) (node (lf 1117015867454570708) (lf 1099000913752653832) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577880279) (lf 6567806579146423091212) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 878301992559493136) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 7084306414808068325404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 122609640030244) (lf 1876163) (lf 1876163)) (node (lf 141304224653501) (lf 945847186716147748) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3326231) (lf 115461338054716) (lf 10000343173)) (node (lf 352291) (lf 981891932828155950) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 123157785346106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 1004421477313478724) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946263563) (lf 3522881) (lf 9002947967751213940810) (lf 1946263563)) (node (lf 1433647) (lf 1135020366734786638) (lf 1433647) (lf 1433647)) (node (lf 14564368533) (lf 9150548947436481200212) (lf 14564368533) (lf 14564368533)) (node (lf 7852679219) (lf 91268592222216) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 1008892084880637976) (lf 138001394393267) (lf 138001394393267)) (node (lf 16846119067) (lf 891789698409218060) (lf 16846119067) (lf 16846119067)) (node (lf 136905775554793) (lf 7969840193544191967244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020865789331144716) (lf 107212852920344) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369674949) (lf 117658213859356) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 1004417077253636134) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 15570108452) (lf 909407) (lf 909407)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 127556637229126) (lf 11208302727)) (node (lf 100617059377319) (lf 864793393975787578) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178595473) (lf 136352327729216) (lf 132505178595473) (lf 132505178595473)) (node (lf 1135039063399416036) (lf 936859779543466058) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239499) (lf 3342667) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357227327522) (lf 1080983770423492698) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748167) (lf 122606687084582) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 3408249) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860061) (lf 981884780365135896) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072789) (lf 747678908379611156) (lf 2072789) (lf 2072789)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 131954482479128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 9150666010240467468316) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167)) (node (lf 2105473) (lf 1098997064119549988) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 981891931620196380) (lf 1826971) (lf 1826971)) (node (lf 1663117) (lf 8855364989270316662824) (lf 1663117) (lf 1663117)) (node (lf 13282196226605860044900) (lf 15838576735) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 92918464454791) (lf 3359023) (lf 134155988795496) (lf 92918464454791)) (node (lf 15637749897) (lf 13825064995) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056162730178) (lf 131955623329876) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856946281) (lf 1044950569250971730) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389081661512728584) (lf 3539287) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1499191) (lf 85771570872336) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 1004406080123928584) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114389) (lf 8707529812508821061644) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330320810210796666888) (lf 107212852977692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581247) (lf 1080977167783411736) (lf 1581247) (lf 1581247)) (node (lf 17248821465) (lf 516132) (lf 17248821465) (lf 17248821465)) (node (lf 14020102025499227619436) (lf 9002902902068126203924) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1089541) (lf 3375377) (lf 107764085456946) (lf 1089541)) (node (lf 6509830161) (lf 1008898686447255592) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139599) (lf 117659958689846) (lf 44535523139599) (lf 44535523139599)) (node (lf 1925227) (lf 945859282216828988) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3359035) (lf 7969939303522319876164) (lf 9597722763)) (node (lf 2885984269) (lf 16644333688) (lf 2885984269) (lf 2885984269)) (node (lf 14564368595) (lf 138554572243056) (lf 14564368595) (lf 14564368595)) (node (lf 141303419347153) (lf 76974940848136) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (node (lf 2040001) (lf 123154966773776) (lf 2040001) (lf 2040001)) (node (lf 136354476007638) (lf 122604942032908) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577650871) (lf 97865930522636) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 10939924496) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 9297915703657241051164) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 129749620613156) (lf 1892547) (lf 1892547)) (node (lf 16980549821) (lf 846770192460890148) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 134153036005436) (lf 13221666949)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 8043735281518988918842) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194667) (lf 909835982755938374) (lf 7584194667) (lf 7584194667))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 9002956978249003581520) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 981901280086278228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416773) (lf 9150593984532266614870) (lf 16443416773) (lf 16443416773)) (node (lf 8255332403) (lf 6936741458422261956616) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 819747494782369816) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386011) (lf 1004417075508805644) (lf 16980386011) (lf 16980386011)) (node (lf 16712130777) (lf 9002893890470824935436) (lf 16712130777) (lf 16712130777))) (node (node (lf 103914386186381) (lf 102265520603160) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834057990151) (lf 136349911810076) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 1062972118746890278) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 972880879511109668) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 127556905664586) (lf 11208417415)) (node (lf 127005875364007) (lf 981886984287633466) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353681) (lf 9298113881832055013440) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449960527) (lf 972888576562495562) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3178833) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 1080987066810892384) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 122609640030271) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 7969876220142187741192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 3539321) (lf 1677910023) (lf 1677910023)) (node (lf 8389107741) (lf 1008908577555300376) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 801722103908155412) (lf 1826911) (lf 1826911)) (node (lf 8255266875) (lf 103364025614356) (lf 8255266875) (lf 8255266875))) (node (node (lf 778273) (lf 138551552344088) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 100066832859176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 6912794663) (lf 13154902084) (lf 6912794663) (lf 6912794663)) (node (lf 8658067521) (lf 93469628776486) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 108863060230186) (lf 1335429)) (node (lf 1564815) (lf 1080971123422527516) (lf 1564815) (lf 1564815)) (node (lf 14027366541) (lf 113261375242286) (lf 14027366541) (lf 14027366541)) (node (lf 13282196226605860028456) (lf 1004406082942500914) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 756683911430455428) (lf 3506479) (lf 8707809056576439468082) (lf 756683911430455428)) (node (lf 3154468875) (lf 14228676692) (lf 3154468875) (lf 3154468875)) (node (lf 8929206034056095482002) (lf 123159664394326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186193) (lf 1099000918718709842) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88520417976457) (lf 3391835) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437512784544503578646) (lf 8855139796094808195088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 909832137216704520) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298276040563618513108) (lf 846753699786424332) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573015638421454856) (lf 119857706909763) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1581121) (lf 1117010363385823256) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 122607492284452) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 8560235087493820203028) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 115460666966066) (lf 4630585349)) (node (lf 15100813469) (lf 1080971124227833896) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 138550679928886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266891) (lf 1004411581708681284) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3506491) (lf 9003056050843736145988) (lf 11476787339)) (node (lf 7315218445) (lf 16913031292) (lf 7315218445) (lf 7315218445)) (node (lf 14295916741) (lf 8855392031758801862734) (lf 14295916741) (lf 14295916741)) (node (lf 1085498367919587536) (lf 81372987424776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1531963) (lf 8265069165716397735952) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1004396184787566604) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621122665) (lf 111060070252556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1286173) (lf 954870333050617872) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 102265050841116) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 11140587558) (lf 1925283) (lf 1925283)) (node (lf 1056887) (lf 11945787428) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 115461874925636) (lf 2617319431)) (node (lf 1368103) (lf 954870335600754742) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 9298167921729048674362) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13429788193594314408036) (lf 945864779774967878) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940485) (lf 3162439) (lf 8707908156658962727000) (lf 9731940485)) (node (lf 131403384938639) (lf 1008923975214694486) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 9298167939321234718810) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 107761266884616) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 3506545) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 954855485616750616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698586269) (lf 1004421473555382284) (lf 14698586269) (lf 14698586269)) (node (lf 136905641238745) (lf 765693303332306964) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805813397) (lf 1597464) (lf 10805813397) (lf 10805813397)) (node (lf 12027736550504384708614) (lf 8855364982673246896156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1004400584847409194) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 972885277557686308) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3211559) (lf 118761215164496) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1080971125435793466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222141603906) (lf 9298239982621621616704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 110620845065368920025317422) (lf 1099000918181838922) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892722831) (lf 3293521) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 1135030262339436640) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164759) (lf 134155384815679) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936103172250681444) (lf 8560226073697495678984) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84023517546404981246148614) (lf 3391869) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107357) (lf 1008911876090232856) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 114359142055956) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 819744752848519196) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 9150422822457658785832) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 13556768842) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 108862791794726) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 127554758180906) (lf 1335431)) (node (lf 2214830105) (lf 1135014318951071772) (lf 2214830105) (lf 2214830105)) (node (lf 1941701) (lf 131953073193006) (lf 1941701) (lf 1941701)) (node (lf 132506789388457) (lf 1004418177570586674) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3309875) (lf 8707836083671761879100) (lf 1138699)) (node (lf 129205167055019) (lf 15033172003) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369429) (lf 123159932829786) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323242064) (lf 1098997064119550015) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 720655664502898824) (lf 3318163) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577388711) (lf 102264245534736) (lf 16577388711) (lf 16577388711)) (node (lf 123709622509781) (lf 1004421473286946824) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 734172510832263184) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1135030259721961496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 111057050353700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980598973) (lf 11140382756) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 107764756545596) (lf 2483200005)) (node (lf 1008911880453062800) (lf 13087653934) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532684431) (lf 9298023806540972556346) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 1004417079266902084) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 9002956972751445442630) (lf 7453250302387237781643)) (node (lf 7315365901) (lf 1008919577168183374) (lf 7315365901) (lf 7315365901)) (node (lf 117112149942421) (lf 9298140911126400680014) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 9127100424) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 837755296490422296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569931) (lf 1004400582834143244) (lf 14698569931) (lf 14698569931)) (node (lf 13872528070710259515480) (lf 127552744914956) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 85835946946058649289785356) (lf 1008895936393117712) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463387459588) (lf 8265006121918684200988) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8929278100447367282850) (lf 1004406082137194534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 13556596772) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764917767) (lf 3359007) (lf 134153572876356) (lf 4764917767)) (node (lf 56628540203047) (lf 1080971125167358006) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948559) (lf 117660629778496) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091621) (lf 1062958370959122502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1135024766928781398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 9298276029010826690656) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315731) (lf 115457848393736) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046451145187332) (lf 3309941) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738222026781) (lf 1134999473395925016) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843413) (lf 1062972117002059788) (lf 1843413) (lf 1843413)) (node (lf 17249018089) (lf 1044916484390027284) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914386137229) (lf 117660831105048) (lf 103914386137229) (lf 103914386137229)) (node (lf 963883583311200390) (lf 9298113862040845713436) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 1004421475568648234) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 1044949469739221028) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13745036271621) (lf 3424553) (lf 118761349382226) (lf 13745036271621)) (node (lf 57727112241189) (lf 13087801408) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 119860592590926) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 1004421478118785104) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3277139) (lf 13892706439) (lf 13892706439)) (node (lf 2007219) (lf 1135039060579942512) (lf 2007219) (lf 2007219)) (node (lf 9076798002144061472918) (lf 74773166325768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250566740) (lf 9002983960264349253640) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 14362001432) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 1004417076045676564) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 129752305074196) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 864780749122306076) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 116559507521576) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781959) (lf 14966997074) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 127554489745446) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 7674728331454972461094) (lf 155653)) (node (lf 1269911) (lf 954870333855924252) (lf 1269911) (lf 1269911)) (node (lf 15906463941) (lf 136350717116456) (lf 15906463941) (lf 15906463941)) (node (lf 66527500754985) (lf 15570108511) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9740061028098481635332) (lf 3440941) (lf 129756868477016) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 1080969474624847936) (lf 11342766217) (lf 11342766217)) (node (lf 133605361377491) (lf 117661971955796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 1099000918584492112) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 3424599) (lf 44531361882121) (lf 44531361882121)) (node (lf 2007189) (lf 1008885487810838544) (lf 2007189) (lf 2007189)) (node (lf 48934106603545) (lf 12818907144) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104933028069) (lf 7231790286609372577804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48929945346057) (lf 3506559) (lf 48929945346057) (lf 48929945346057)) (node (lf 516155) (lf 16912449560) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 1099000914557960212) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727732084845) (lf 7748515297854340235284) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335443) (lf 3326217) (lf 9002893906963499352106) (lf 1335443)) (node (lf 4362346521) (lf 927848736896958504) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 105565330604086) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425576) (lf 882808887433527356) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033385995) (lf 3473719) (lf 9002920942854914785348) (lf 5033385995)) (node (lf 1053944578863022218) (lf 16107462768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972254741) (lf 136354475212896) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 630578717038575624) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155217544) (lf 3490145) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953510057) (lf 116557896908816) (lf 12953510057) (lf 12953510057)) (node (lf 123159866687700) (lf 666609717040283660) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577880247) (lf 6936741460621285212172) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 837759150552727568) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 92369446043676) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 118753631862820) (lf 1876131) (lf 1876131)) (node (lf 17249050813) (lf 972868784883023908) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 118759872987196) (lf 13221568645)) (node (lf 417827) (lf 1008913530592428078) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 131953878499386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 1044942872669577284) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3547567) (lf 9002956974950468698186) (lf 15944059559941)) (node (lf 61026049777679) (lf 1135020368882270286) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 9150593983432754987092) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896979) (lf 6936723444023752441864) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 3244397) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 1080949679992307736) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130805) (lf 8707709956493916209164) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478020867438799912972) (lf 107213658325016) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295801989) (lf 119857237147676) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 1004418176765280294) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 15838576676) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 129755660517446) (lf 13355786375)) (node (lf 96218610196615) (lf 12483584058) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079633) (lf 138551351017536) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 1004417079669555274) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3359055) (lf 5301723147) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 1117012567442522202) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 1826879) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867123) (lf 7969840191345168711688) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 3424633) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 1080963973643681816) (lf 4362575901) (lf 4362575901)) (node (lf 1745053) (lf 1004393986301149204) (lf 1745053) (lf 1745053)) (node (lf 8389615723) (lf 8707628896098669903892) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 136350381572120) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 9298275991627431346204) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986815079) (lf 14966734898) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 1062977062656868388) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1106053) (lf 9482761497348356702400) (lf 9002947947960004640806) (lf 1106053)) (node (lf 1237135) (lf 1008895937198424092) (lf 1237135) (lf 1237135)) (node (lf 15906463885) (lf 9298113868637915480104) (lf 15906463885) (lf 15906463885)) (node (lf 13282160193960349040680) (lf 15839518828) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 92918464454789) (lf 3408175) (lf 134156257230956) (lf 92918464454789)) (node (lf 127554691580040) (lf 13825761358) (lf 127554691580040) (lf 127554691580040)) (node (lf 8043744303020015894674) (lf 136353669906516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946257) (lf 1062964968028889170) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 3211609) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 7600761199080276983824) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1004410478170505224) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 9002677717688710758412) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054144109948558278664) (lf 89620667195420) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 1008922871206674456) (lf 1564859) (lf 1564859)) (node (lf 15101272225) (lf 1564708) (lf 15101272225) (lf 15101272225)) (node (lf 14020102025499227619388) (lf 7748569341049868779540) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 872488965) (lf 3408145) (lf 108863597101106) (lf 872488965)) (node (lf 6510092321) (lf 1008913530189774888) (lf 6510092321) (lf 6510092321)) (node (lf 61028331806791) (lf 123157516910646) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 1004418178241675324) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3391803) (lf 8560235113882099269700) (lf 10403029131)) (node (lf 7315218469) (lf 16644595832) (lf 7315218469) (lf 7315218469)) (node (lf 119311307530437) (lf 138555109113976) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419314385) (lf 6936606350433440595976) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 3260771) (lf 5570207763) (lf 5570207763)) (node (lf 2039977) (lf 131951059927056) (lf 2039977) (lf 2039977)) (node (lf 136354476007636) (lf 1004393985764278284) (lf 136354476007636) (lf 136354476007636)) (node (lf 9150697582724241866934) (lf 103363488743436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 13087408144) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 95667980976156) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 129757338239012) (lf 1892515) (lf 1892515)) (node (lf 16980484285) (lf 882798990016725028) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 882786900221427845) (lf 3522841) (lf 108864805060676) (lf 882786900221427845)) (node (lf 2751766533) (lf 12215148598) (lf 2751766533) (lf 2751766533)) (node (lf 62127843434513) (lf 8265105217603160948794) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389501035) (lf 1004413780866187334) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321394720907) (lf 3260741) (lf 9003074071839315427408) (lf 86321394720907)) (node (lf 96218744414351) (lf 1008922877850550356) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 9298167937122211463254) (lf 14295802005) (lf 14295802005)) (node (lf 7718199347) (lf 7231889363602151653384) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010609527555859234970) (lf 837761893560287256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101288605) (lf 945832893937762316) (lf 15101288605) (lf 15101288605)) (node (lf 141303956283625) (lf 9002956940865608237068) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361549) (lf 107214866432024) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504854511682) (lf 138548935098396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 1044938474622779428) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 129755928952906) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 1008908582051905594) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1080987069898670224) (lf 8265105220901695832128) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449960495) (lf 1004421477716131914) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 3211601) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 1080987068958376032) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 115461539487826) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306045013) (lf 8560172030501967134728) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691192343) (lf 3187075) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 1080966172666970136) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 1004400583371014164) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 107762072190996) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 756694358065217564) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 8264961092519480180776) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108203214782563847118569510) (lf 13154115652) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658034801) (lf 97867675353126) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 111062083518506) (lf 1597573)) (node (lf 1826959) (lf 1116982328255512604) (lf 1826959) (lf 1826959)) (node (lf 1941713) (lf 116559910174766) (lf 1941713) (lf 1941713)) (node (lf 136905372803303) (lf 1004411580500721714) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368171745412) (lf 3522863) (lf 7969876248729490063420) (lf 92368171745412)) (node (lf 7181033515) (lf 14362894422) (lf 7181033515) (lf 7181033515)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 70926084153425) (lf 1044953867785855064) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 114908697043081) (lf 3440987) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503480342) (lf 92368640737296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987498068) (lf 909801897895477256) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023543) (lf 882782497342259212) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421438472) (lf 138549404860483) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187619047702560) (lf 1008926169741606936) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 876647) (lf 122608700391460) (lf 876647) (lf 876647)) (node (lf 16980599029) (lf 8707809040083765051412) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 118759201898546) (lf 1409392645)) (node (lf 12953329809) (lf 1116999921246863400) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967751) (lf 8855446061760190873654) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255266859) (lf 909834883244310596) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476885643) (lf 3522875) (lf 9003074065242245660740) (lf 11476885643)) (node (lf 4093943821) (lf 954876383787122766) (lf 4093943821) (lf 4093943821)) (node (lf 16443416787) (lf 8265105228598277226574) (lf 16443416787) (lf 16443416787)) (node (lf 1153054011731837136) (lf 7231790284410349322248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 8855446040869469945872) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765570287405265141786) (lf 12818939916) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 66528306077785) (lf 114358605185036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944730714125) (lf 963877532305375248) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 7822257242551085383708) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 12819152934) (lf 1990851) (lf 1990851)) (node (lf 1056879) (lf 12616957988) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 118760409858116) (lf 4764803079)) (node (lf 30239724216359) (lf 981891933365026870) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271052884099088) (lf 9150666026733141884986) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104396091627) (lf 1004418178912763974) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537279629) (lf 3211591) (lf 9003074076237361938520) (lf 10537279629)) (node (lf 855780147877691534) (lf 1008923977362178134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 9150666044325327929434) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 108860778528776) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046451145187346) (lf 3539313) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227823600260169882) (lf 1008898681950502936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072795) (lf 1044912086343999500) (lf 2072795) (lf 2072795)) (node (lf 16712114409) (lf 9932406804) (lf 16712114409) (lf 16712114409))) (node (node (lf 103914654638221) (lf 113262784528408) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 8265096193911231774748) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 909820589593149482) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 1044942872669356068) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 127557308317776) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1135009371618508858) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 9298276011418640646208) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 945870277333106768) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3342673) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1135030264486920288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 630578720997998600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172250681428) (lf 8560235080896750436360) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 1135012667535654936) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 1004411578487455764) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 115458653700116) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 878301993364799516) (lf 778263) (lf 778263)) (node (lf 13893197963) (lf 105564391079976) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 14966931530) (lf 15638257831) (lf 15638257831)) (node (lf 8657969217) (lf 111061815083046) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 129753781469226) (lf 1597575)) (node (lf 2214830097) (lf 878301994170105896) (lf 2214830097) (lf 2214830097)) (node (lf 1613965) (lf 136351119769646) (lf 1613965) (lf 1613965)) (node (lf 136905372803241) (lf 1044932977064927282) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3326259) (lf 9002983988851651575868) (lf 2885787659)) (node (lf 129205167022219) (lf 15033720928) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 131956025983066) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323209296) (lf 1099000919121363032) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674566190327676371080) (lf 3375457) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 105562780467216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 1062954524547579912) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130803) (lf 91268860657676) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 756694357259911184) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 1117024657037197336) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892581) (lf 122609103093796) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 846767993437601828) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 108864268189756) (lf 4630683653)) (node (lf 1335331) (lf 927848737299611694) (lf 1335331) (lf 1335331)) (node (lf 8781650092566125297862) (lf 113262180548666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 945863680263340100) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3440961) (lf 8707836089169320017990) (lf 1155085)) (node (lf 1351112876378849292) (lf 1008919579315667022) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 134704470319253) (lf 9150593980134220103758) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 846751500763168776) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 864776894657298456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846119123) (lf 860290892316508172) (lf 16846119123) (lf 16846119123)) (node (lf 13872496543863466164312) (lf 129751768203276) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10477894764999764770828) (lf 1080953530431176720) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 9150449837458353291292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 1004410480183771174) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 13959299108) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 114362497499206) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1116999922186387510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448465) (lf 119859653066816) (lf 14027448465) (lf 14027448465)) (node (lf 16175177957) (lf 1062972120894373958) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973579) (lf 3162443) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 1008926174237950042) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 9298276037806919712880) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 118756383326216) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3342709) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 11677319192) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072801) (lf 1099000914021089292) (lf 2072801) (lf 2072801)) (node (lf 17249018073) (lf 1062930883167944724) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537312397) (lf 119859854393368) (lf 10537312397) (lf 10537312397)) (node (lf 1035941177349128326) (lf 8265105201110486532124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547845) (lf 1044928579018416170) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 1098993765584617508) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666230281) (lf 3457321) (lf 127557442535506) (lf 22541666230281)) (node (lf 57727112241161) (lf 927847087293972544) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 123159127523406) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 1044949469739343952) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3293523) (lf 13892968591) (lf 13892968591)) (node (lf 12685041813) (lf 702640708586242064) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 122604673597448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 9003056017858387312648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 3359103) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472861) (lf 14630469656) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 134150351650836) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 10940022812) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 117659019165736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 14496292952) (lf 16577781927) (lf 16577781927)) (node (lf 17249050849) (lf 129753513033766) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 90119) (lf 17248952545) (lf 7969876236634862157862) (lf 90119)) (node (lf 1269903) (lf 963877533110681628) (lf 1269903) (lf 1269903)) (node (lf 13624713357) (lf 138549740404776) (lf 13624713357) (lf 13624713357)) (node (lf 66528037642341) (lf 15571083368) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9740061028098951421958) (lf 3457325) (lf 134154915053656) (lf 9740061028098951421958)) (node (lf 15637749927) (lf 1116998271643877440) (lf 15637749927) (lf 15637749927)) (node (lf 120410953375891) (lf 119860995244116) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 972892974609006674) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 3473751) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443220117) (lf 1080943082922508304) (lf 16443220117) (lf 16443220117)) (node (lf 66526963769431) (lf 14966390792) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 7748299120674179547148) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 981897974504865816) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 122606686879780) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 70926889558125) (lf 7969876226739257507860) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597587) (lf 3440907) (lf 9002956957358282653738) (lf 1597587)) (node (lf 6509830169) (lf 963877533915988008) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 113261912113206) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465768) (lf 1004411581171810364) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5033517067) (lf 3506487) (lf 8707800059272789360708) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 16107044931) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 138553498501216) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 6124949611188743929864) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 16711688375) (lf 117657408552976) (lf 16711688375) (lf 16711688375)) (node (lf 1117015867454570708) (lf 1004384090159480844) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577781975) (lf 7231889365801174908940) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 878304191582781456) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 8264898035527627112476) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 122610042732580) (lf 1925351) (lf 1925351)) (node (lf 16980549869) (lf 1098969576328445988) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 127555966140476) (lf 10000375941)) (node (lf 1368227) (lf 1080971124630487086) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 136351925076026) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1062957271447494724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946296333) (lf 3178821) (lf 9002983996548232970314) (lf 1946296333)) (node (lf 11142328850567594852390) (lf 963886881576763476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311307415701) (lf 8265123247394833252438) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896947) (lf 7674593206973476683784) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 1116978477548142616) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101288661) (lf 909804096918732812) (lf 15101288661) (lf 15101288661)) (node (lf 136905775456473) (lf 7748515293456293724172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 107214061027352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 123155772080156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1004421475300212774) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 16375513124) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 134153707094086) (lf 11208351879)) (node (lf 127005338443943) (lf 13087752250) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206673) (lf 8265069192104676802624) (lf 15101206673) (lf 15101206673)) (node (lf 7584211023) (lf 945866978798223434) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239495) (lf 3457359) (lf 3154239495) (lf 3154239495)) (node (lf 11289920815357025861650) (lf 1135026963804553306) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 107764958093380) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306159701) (lf 8560136001704948105224) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954848892909928580) (lf 3449251) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389140541) (lf 1135007169977434136) (lf 8389140541) (lf 8389140541)) (node (lf 2072733) (lf 9932890132) (lf 2072733) (lf 2072733)) (node (lf 8389615707) (lf 9002776801278559600660) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 136352529055768) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 95668786282536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047274567) (lf 12819333180) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 1099005860212703268) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 103365502009386) (lf 1138821)) (node (lf 1564823) (lf 1008913529384468508) (lf 1564823) (lf 1564823)) (node (lf 1712325) (lf 9150666016837537234984) (lf 1712325) (lf 1712325)) (node (lf 13282196222757368004648) (lf 16375513183) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 756683911430455428) (lf 3440943) (lf 7748515314347014651954) (lf 756683911430455428)) (node (lf 1400875) (lf 13826023502) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 138552693194836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 1062972121699680338) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059469) (lf 3277145) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 7822122127965194256400) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 891817738707189768) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549845) (lf 747674506507878412) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573015638421454868) (lf 102265520676922) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564855) (lf 1117009263874179096) (lf 1564855) (lf 1564855)) (node (lf 9445746397715736690848) (lf 778276) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 14020102025499227553852) (lf 9002947938064399990804) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 111062620389426) (lf 1409359877)) (node (lf 10805813393) (lf 1080956280485314600) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556295) (lf 131953610063926) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742795) (lf 1044938474623066172) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3440955) (lf 9002956971651933814852) (lf 11476770955)) (node (lf 4093992973) (lf 16912769148) (lf 4093992973) (lf 4093992973)) (node (lf 134704738771155) (lf 8043735292514105196622) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445818464107210014928) (lf 8559919828922833928200) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (node (lf 16711688361) (lf 136349106503696) (lf 16711688361) (lf 16711688361)) (node (lf 1794139) (lf 860280996711710732) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 107761535320076) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 927831143100301328) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 100066027552796) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 134155384815652) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131196) (lf 936842186350477348) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3375389) (lf 111063828348996) (lf 1105927)) (node (lf 6778331173) (lf 13087719478) (lf 6778331173) (lf 6778331173)) (node (lf 62128917192721) (lf 8265123232001670463546) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389533805) (lf 936857580520210502) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731940491) (lf 3293509) (lf 9002984000946279481426) (lf 9731940491)) (node (lf 131403384971431) (lf 1080980471888609364) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 9150666042126304673878) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 97865662087176) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 11274616856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794261) (lf 1004418175020449804) (lf 1794261) (lf 1794261)) (node (lf 141303956283609) (lf 8560262104693537964044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12684861595) (lf 286744) (lf 12684861595) (lf 12684861595)) (node (lf 12027664488512300269574) (lf 8043708243428550230044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564517) (lf 12819185706) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 1062952873400696868) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 134153975529546) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 1008913531397734458) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 1044946171204460618) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956871) (lf 3244369) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 1117015863829921888) (lf 16308986035) (lf 16308986035)) (node (lf 135804116164807) (lf 122610042732607) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300565) (lf 9002893888271801679880) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 12885426200) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 108861583835156) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 878294296783290396) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 102265856147496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 14966882372) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 103365233573926) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 114360618450986) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1116999920441557020) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712269) (lf 119858445107246) (lf 1712269) (lf 1712269)) (node (lf 132506789404841) (lf 1004413779524010034) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368641532038) (lf 3162419) (lf 9002902924058358759484) (lf 92368641532038)) (node (lf 7181131819) (lf 14631067738) (lf 7181131819) (lf 7181131819)) (node (lf 48933972369477) (lf 136353804124246) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 1062968266563772504) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 114909770817677) (lf 3490139) (lf 114909770817677) (lf 114909770817677)) (node (lf 12282388647) (lf 95667175669776) (lf 12282388647) (lf 12282388647)) (node (lf 12691792317210438565912) (lf 936853734980976648) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8121147479) (lf 972854491231846412) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 89619861536784) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320508) (lf 1080987063388209176) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 942183) (lf 108858027065380) (lf 942183) (lf 942183)) (node (lf 16980599021) (lf 9002956945263654748180) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2483134469) (lf 3424531) (lf 127555295051826) (lf 2483134469)) (node (lf 15100813457) (lf 878301994572759086) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 105565599039546) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3350935) (lf 9002947965552190685254) (lf 13624369291)) (node (lf 7315365925) (lf 963883583041880142) (lf 7315365925) (lf 7315365925)) (node (lf 14295916693) (lf 8265123242996786741326) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011731804368) (lf 7748299118475156291592) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 756690501989793816) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002650) (lf 9396019212) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 113643749955258445950943320) (lf 115458116829196) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143888187405) (lf 981874338628845584) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 105563585773596) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 14966636582) (lf 1990819) (lf 1990819)) (node (lf 1056863) (lf 13153894436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 127556503011396) (lf 2617368583)) (node (lf 56628003282983) (lf 1008906383028650038) (lf 56628003282983) (lf 56628003282983)) (node (lf 1513271053890756624) (lf 113262583201856) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175177963) (lf 1004421477447696454) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246853) (lf 3227975) (lf 9003074085033454960744) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1080981571400237142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 9150666047623862812768) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 111059801817096) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 3178869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 1080956277062172696) (lf 1548349) (lf 1548349)) (node (lf 1794205) (lf 1062954524816015372) (lf 1794205) (lf 1794205)) (node (lf 16712114393) (lf 882786895388770324) (lf 16712114393) (lf 16712114393))) (node (node (lf 10805813389) (lf 116561319460888) (lf 10805813389) (lf 10805813389)) (node (lf 118211393151111) (lf 8855392004271011168284) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 936842187357421610) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 1062957271447273508) (lf 2023663) (lf 2023663)))) (node (node (node (lf 22541129293831) (lf 3326247) (lf 129756331606096) (lf 22541129293831)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 116562057658446) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 1004418179583852624) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3162451) (lf 13892706443) (lf 13892706443)) (node (lf 1548467) (lf 1117024662070427760) (lf 1548467) (lf 1548467)) (node (lf 8191327264458147414166) (lf 1004379691844468744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724918087124272316500) (lf 9002956938666584981512) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 13825064984) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 118757188632596) (lf 16846315739) (lf 16846315739))) (node (node (lf 778255) (lf 837759151358033948) (lf 778255) (lf 778255)) (node (lf 15772377291) (lf 9298023796645367906344) (lf 15772377291) (lf 15772377291)) (node (lf 16040911047) (lf 13959299135) (lf 16040911047) (lf 16040911047)) (node (lf 8657838145) (lf 114360350015526) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 134151828045866) (lf 1204363)) (node (lf 4362346525) (lf 864783498371137576) (lf 4362346525) (lf 4362346525)) (node (lf 15906414733) (lf 138550143057966) (lf 15906414733) (lf 15906414733)) (node (lf 1117024664621465828) (lf 1062947375842844722) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3359031) (lf 8707908141265799938108) (lf 5033271307)) (node (lf 837765199679471754) (lf 15033172035) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 136354072559706) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132188991568) (lf 1062977062656868447) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 936828446616682632) (lf 3408225) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1581239) (lf 7822284257551779889168) (lf 1581239) (lf 1581239)) (node (lf 136904298930391) (lf 1062924286098661384) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130791) (lf 8560036924712169029644) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 878297594512916496) (lf 3959644171) (lf 3959644171)) (node (lf 12953559201) (lf 1135039055815114776) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 114355585286180) (lf 1925349) (lf 1925349)) (node (lf 17249050869) (lf 882796790993436708) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 111063291478076) (lf 4630814725)) (node (lf 303139) (lf 954870335063883822) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 116560715481146) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 1004418178778546244) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3473729) (lf 9002983994349209714758) (lf 15944059559947)) (node (lf 1351139265865924620) (lf 1080977171206242382) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 14564368581) (lf 9298167932724164952142) (lf 14564368581) (lf 14564368581)) (node (lf 8255348851) (lf 936823494652755976) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 3309929) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 10469212184) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698569883) (lf 882782499154460684) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259417176) (lf 134149814779916) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10478020867438799962132) (lf 1134996725959720976) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565910645915652) (lf 113260167282716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1004411579695415334) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 14093533220) (lf 974959) (lf 974959)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 115462009143366) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1135007172595253302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353743) (lf 123158187999296) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980517101) (lf 1098987168514752575) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3195211) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 1008926176385433690) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 122604673818632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 127552476479496) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 4094124061) (lf 1008901980485435416) (lf 4094124061) (lf 4094124061)) (node (lf 1843357) (lf 81370236092436) (lf 1843357) (lf 1843357)) (node (lf 16712016089) (lf 1098959680723779604) (lf 16712016089) (lf 16712016089))) (node (node (lf 12684861589) (lf 123156241842200) (lf 12684861589) (lf 12684861589)) (node (lf 1035945575395639430) (lf 8855446047466539712540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008067021611204) (lf 1062942977796333610) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1958079) (lf 1044953867785797668) (lf 1958079) (lf 1958079)))) (node (node (node (lf 79790579942186610048679940) (lf 3506473) (lf 129756465823826) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 954868685058244672) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092925651) (lf 131955220676686) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 1062963868517261392) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 864770297587499024) (lf 16443138197) (lf 16443138197)) (node (lf 1777753) (lf 1004393985495842824) (lf 1777753) (lf 1777753)) (node (lf 16712114419) (lf 666609713080860684) (lf 16712114419) (lf 16712114419))) (node (node (lf 963870385950048390) (lf 3383707) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091037) (lf 15033171992) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450662480) (lf 1004418175557320724) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 16846119099) (lf 8707664924895688933396) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 13087506460) (lf 1319055) (lf 1319055)) (node (lf 14027415749) (lf 119858042454056) (lf 14027415749) (lf 14027415749)) (node (lf 15503777959) (lf 14967046232) (lf 15503777959) (lf 15503777959)) (node (lf 17249050817) (lf 134151559610406) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p35622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fe2bd843e887b15ec21e44438af6110a18ec38f0639122e1da848a86ab0e341aa434f871a0d3a1a6c38d069909ce123827284df091c1374275848e09d2152c2490549124e1da8492891b0ed4246426d848e09b21efc3b107bd13f62bc84fc89f715e427d44f98af213e217ac24b05e90a9e12482a687bb0ec41ee43d987620f621edc3b107b512461da849089eb15e427a44f78af213da878c67921e115162bb854487c30ec41f051bb876a46ea8d4c2492351471e2dc91c6a31b08c48c6511f8af2447a359c2470d65483633d86b6a41703548c752098246019c1385207831e4816490884992ce2122901c2911f51480616a80f901e2023a42ec85d03f147fe01e83bea3fb46641df487b92ce21ea484c9271211228e4b388a2a213442417251fb8cf61ac28fcc6f7077e47de467895aa3eb04ac8e851f3a2ca21e28f8c231074547be41f895a85a71f84169821687c301bc2ff83e0a3db03e407a8028877f0e9c1df51e78ada1fdc2c14f918fee143c0a791d522be479a7c2cf910932129c2518f84a1570d6c8e54f919f22128424e8f869f233e4425490aa891f0ed424751eb86ca472a8f4c39101e2442a8f3c21f06b6066c0df50ad8952128485651e58fde15c48f084711222244c4bf8975123a240c8ca81e709bd478e2e9862490b3231442c51cb845a472a8f0c1a10eda11c429b51df8eea0d3a2c3c56d0b0d0f1e02283c6a3bb17d431251db8a2214342818b90a3b319dc33a85baa3af24844b2c96712c947562b682210b05474e2fa8620a3a30e9c01e815723320efa247c6df091d473e6c28e93093e39228e6d05b1efa127c840448f828a123a8e5c56d0fee160c8a7839aa3930ecc32285baa38f16ac00e827286a30e341a851c5827612428e1c015003a023a8e0d1b9237946fe2bc85750a4d46f60318272a37715dc2bc848aa37317f42fc87e085cb091417251b785763c428dac3b50276123a8d9c77506a145163fd9144a3630ed424751af927e208e48d8822a35b010c04a50a5876217cc1ee50a3a146429421390a8a20b091c2fa826e9117441444551ab81be0b2a1a9c38d06a546a632280b905490b6e1c882daa34f170c30751a585ae468e341867f0b750eee1d383baa343142c2848ca4a33f170c1df519d8fce1e3236ac38d0da21b541aa519b80720f062e483c0919f246c467483f923620fa8ccc8d1108322dc42051978b4e16a43c050f38bfe43ca8cac50d0b05464e405823907454646334838901be0b224a6c97312ea25328c7c0f1024146361be918b8ffe0e8a8c4c6690c9e1a6a1ccc7eb0731461e2b687f3089e16128c2c2350745460e1d385c907794606092883aa2ff1dbc3fc87e0a2fb0ec42bd857907c145ee11b915a8b1f202c2c751798e921d6c3f048978312129c0ab412592da225a08fc12503fe047a2c7c5750472163a8bbc0f3023945d68ba85cf0b9642d28bacfd70b8e3f628b9cfb704f23fc2853d171214e173486651718b8e1724854516f828a124a189c387062545b641088c8a2970e0c8a5516b80660ef28b4c31721e5121e2408487195d459e45c916592fe222a8b1c18922c33d5413c8f60a2bf247c428c97510a11dbe3b8876f0b75457611a915b81e2048a8accfbd1fee09e476c4271848e09c2879c24721e5455e2ea87550c4145560f78108a2a7067429c44418af603f422051518ada08b48a58585229f2304492c927124945361c3914b845a0e728a4c047026a00a28a3c38d0efa451633a87e0a28715dc1c6877f0fc145060788235023544fe254812b02b144f62e28250a27717ac02e83d2a27302d42d685ab0b4e0a9c89bc1ab005144d6041913390d220864b78820a26319ec35a512f8eea1f82896c23f04fe0942895c811118d20f62d1859d07b9205e4668817107a0562894c0d9038e074410b494592be2512893c81712b21be246ec8dd12da231a892c5cd007a12a41e051238d4e1a843f05121894204b40ac511f8e5605f427c511d844207e42c1885b12fe247288dc159223321ac88bc94910791d360fc891312ea21723a1c7430e9a1f8288ac16f0e2e444e0c9873f2223212c4938968a21f116c886c6790d69442e33d82da92c30e1c0b68719062a1cfc44f897f12c1026605780d8812f026400680968e8f15d42c746b98e8e1d643f046b38bea0a1c18c806b04e504de35987cb0d7104d609b8135042d442644b896d12ad1106342844085b30e4416c51078af61a1422248778af6110240ec81d10ed236648d88d8a20b25fc4a548d392da2372408c81111a5440e469896d1271235646a88de91f7205c47d493b8bce0f42409c81312751bc630785970de1235640988d4913323844af88f890e721cc4b7889885ab0e4416a51018fda1cea87fc4c721f921c64b68870a1fb0ebc1e350fb924620c64a88830a1f305dc0bd802882f305e40ba802887470e2c1d150f781be042a87ac6b50ba61ada879c06f04e543c62bb845b07e21102877c8ab12fe25c21cdc383073543b6045808d005143ae0638106a1d33c8415c901ca1cf3c447e282b31f51439615c8f3e9727143c28685011725438e3e787c7034e0d42870d0490d22411a86fc7cf0f9a4376033806b042d3ac61d384a5077500b686e8eb1005a00c477f4eb1a1ba3ac401b8ea2a1bb00bc01a803b1d49436e15d82b11e41436615882b71f51) (ReplayFast.packedGroup 6 0x240448e8586834b20248c241a38346069487652d7835e085a955c19b25554b560d181a500514aae1b192aaa31708d48c548439062210a4a5c94b0d354b2633480df123a248c8b28831126e46449648108a5a71c8c3f052d18ef20d4436cc6d90fc14b3e11892cd90120e8a965c67105914b26159869aa58f183c962c81310d14b0e3e582daa583230495fc9250b0d4af60328090a577037c3349188a573066c1ad81c0a56f0da41cc52b581be0422959c7e90b094ac61479190a55f1f4c1a952ad83364aae3b4833ca55318f415052a78bba43f2952c7eb25414a8e40486b6a5430e6c3c7929f926a22ea94ec29106792416496890509c148f691e869aa537161c9028192a4fb1fd493e529985aa0b6c33f82a4a52f174494ac03f07724a4e128929190de2342947d16510554a361cd923b032510ce0758432a5171dfc2a25289829e063a928c221089e031c8c39251124607bc4188108a50f113c925528581be4a0e1cd925702110bce3bc82f2a50303bc09142f383560bcc1aa527f8cd249f692e89550d3549ee488884ea4f3214442e527787fa108a93ac78f10b321644bd527383421db419e527180c609c2937c2ad1fd5485690a8584a2ab45540e0526d8bea09c2935d257073549a60b78192a4cf199c2185265840e047229cc7670a7149461109250a4731da44be86690522252c8b288ab24720b22931c0d5024149860f9818aa4bf053c0df484d8fae13ea3dac18d0d3f213448c46998d3e1ed434c525d843e496292dc91f124624d449b878f0f761a6a92cc7f50735495e41988c0a4ab03c416c52538fee0e6a928d18722bf457c0e0524f833a0702926c0f12459492e3fb839b229e1612924c0e123c9491e2ea8624a48b24dc34e51f7a3ee1bea921c857038149063d8839aa47f0e6c4aac8c312a9211e4288846a47b48bc2c3523b9096230291cc1ef067948de0ce8767246b11c429b52338a92122a918c585245f24944a9522d8cf60b62915c68505b148a633882caa44f175c2f98624a44b3e148e652239dba3b4c2518ee2906b042c41a869ca44320c442a521f88ce1d1a90ec8fb1199486e3b38536929b25343c75219926a24c290bc583242b1e3c909c935123d48468c391e5a1f6042a8f0c27d1f8547062238584a36f233c42d51ab925624728d2c8271239467e02f8061042d206640c885aa32b07e4497518982121a6c41ac83512a945ae33c8442a2a717348fc51519266166a8a6c6790d5d25263b38948a28b0384085513f9f6e17347e3513d8fd2160a894c49d1ed9447601e91f8a22b19ec16b50f79dc2172476942d387220b4a875c04722513ac62b6911c8de3170437849878e2e47924c2c3912349260e12391c09303142c88a4897805e225a4bfc7ef232925f63f3918892eb0e0c8a84973843a43aa4b7c56f23c125b6019919e92cf1dc48a2495f856e46da4acc38923550e661c1839887830e9c1e04951874e45aa4a7c8090d6925262b7915292770ea449d4947847e44f2493c7f72299246e01e913e873b0e0c1ce42c987120b221f7c3ab07dd245e11490f68b0b15b42c243cd87520f321e9c3a907a50c561c3831484bf090412f425d84820972130c24104c10b2e1c482ca87d70eac1f54311870e0c42163c389058d094611f825085cf091417342e3848a0b8a1cbc383072d0e561c18394877b0e9c1de48c5807a3ac21dcc3a7077111de1d68476879f0ea41e743d187520f42239c3ad08e511ee1d6847a88eb0eb423a45358ade14d229cc56f0a7110c62b984309073231441c48c3918a230a45ac8c5116922a646288a8912b231444a484d918a213241ac8c5106907e649381f88267249c0994857924e215a474c92711d122de49389169067249c419484b924e212a0b9c8b702e5002e45b800a90df22dc4374829916e20a2412c8b71049227645b889c9033246c40c48f3923623ca47ec91b11f924de4a8894e91cf2544473489192a22242443c951110d21f64a8887c90cb259c432481b92ce206a482c967120924d64ba8972922725d448948ad92ea22b2441c975110524ae4bf892a904f25fc413491192fe2442480c97f120123964bf88e4915725fc455489f92fe227a499c94912b1243e4a4890e91df257c47748e192be2382339c96f0ce524364b7890c91db25bc476486192da2182407c96d101d23de4b688f68f8b261c3e2493193021f12497c9850f8924b64c187c4925725f43e24673928e19ca2f6c9370bd9219649985ec90c724d42f6459b925a166a430c92b0b35217e498859a90b724bc2cd41f990c607e2421c86103f120e643281f8906f217c0fc482790b607e20b9c84302e504ce41c8132903720dc09940a9904e02a2005c81b0015206640c800a902b2054005480f901e002a19dc38506750cf61c2833c8a6f15bc29b44df8ae2137a270c57109c110ce2b9843287d30eac1f443ed87560fb21f3c3ab07cd11e61d684788b0715b42c1457f8ada15fa2c0c56d0b01479e11691e6a3bf0e348ef43c7875e0f1a8dec2472379472612491c8a3670e348d951c5876a47128b4c5ff22d1461e1159186a2971fdc8a5520f846a463a8b7c6df22dd44961d39124907b019441e513b875244ea885c391221543fe2eb90fe85af0e4416b42dd87220b72222c57b08890a7e124829e8547092415142a184920a821fec3b307f9)) (q (ReplayFast.packedGroup 6 0x2ebc9c787e9044e08d40788311015e4e44194828f017a0e2c611836d07461f2418f90f30c9e2f8c62a80d31d8e08140d78cd526e613fc28484fb199d308e611864f18ab0dac5f14c238c9e308a4a5c94b2559308e5f18c55181f4ab40cd894a97e71fa45f98ba9181e193c93a4bafa6ee144c9c787e9044e08d40788311015e4e441298329051e0c7c9cd939d272e0a941ab85a7237a45742238587123a22ac5d792ad18454e761b69396a6c70c440579362a737144c113816d25ae229c492884b0b0e064c223807322b94e5e18880d3046a0e8c19480f1062202bc9c8831f238e09241c58ec7272e4e660d5802900c64e4a9cbc23501e20c44057832927220c7c15285a7237a4e4e20b915ca6ef03541884ec7a38e1f343e390df042e09cc7639376a71f4e4c9c75395915224a29c9c311015e4da43f987ef06564d8c66e538f846a03c418880af2722094c18f938ea7230b6c3e583a306da4a629c7c329062202bc12480f1046a4e441d187c70f960b6c8e3938f22ba010403191bd0052169c15281ab05da0d429c7c23527220e8c4029369088e4e3a9c8c329062202bc9b480f106da4a6415285a7237a4574223832b271f089c65685130b0e248445192d718654526057824922914e3638c8738a71732949abd35719514e262248bc8a6f313fc289850709ea2dea9b9c221033a457e8af8582a6270884989431186520c429b8c8ab25594d8622e83dca5af05b438c8314a13f3cec5b3c2b91f850c46188914126e2201440480f10f960b6c40587c70f921f8c11a936b26d20e845b34ec784920a64763835097c3142c2888cc096cf0c7c8de85a70b3a43cc313806304a602540078043054a198c9b08b6717c22dfc6528c01194630b4304896097c313fc27d820506a20bec8728be10e6a329c5e3909f19452f8666b8cdb17c2193c1b59048a13f0dac327909e96cf14ac9c38b6596fe2ce68d08c928623483c8a09371100a202407887cb05b6018c129880b0f9a1f1c3e487e3046a4dac039844726d20e2c5b2814307420c7c04a91bd21e6003c9bc859d0b4e16a415286630622124c0bf92d686230c449c384ab0a590c4627f84fb02d208141a882df06222ce45b1d37317052ce69b69374862311bc23e8b39044e4db42c28c311242228c1884b39967216141108b3e9673248448e88a312220c445b18b3916ce4c1e3b3930696cb483c8a0937101e208d49b48b64a70f3f04842938585723ce23c8c64f0f214a6e0be84fc96cb4dac3e582db00c602549bc80430022003c402880904a6202c039844707160e8418f91bd21e6169c5b2525b844e4a6a5b2c7cd0f921f8c152925b09fe14ac296857f09fa153c260892102d20c2442488a305be0c449c08b3916ca2d9c5b182210c9e0dac9c1c76724294e061138192a1cb3f1c872908ca4b713d40bf821706920c24371925b26ff4df464b851316f54df628385091705496e2bf89211092259492d937d1706089c934525b992a2f0c64c864f06d6496a9bec7170e754dee0b6936ca6f3010c0079361063e46f49bbc5a70549050e0a1813f042d4dd62878c8c97432d1c1b58ba0a6e714345bc5371846a03c48a0936b07460db418f937105b6018c8de85a7054a003c04a537181e20b3c94c936f801e005c04a536d8fde089c289929aa6d70b6416a868306520c7c8de536381e220240d2910b06da0a942d3859f0c7a4d8a9b4c37b23154d9e33184190b3a4d968de915ca6c747ec1438624a6c3069c1b981e2a6bf0e340d38216a6bb2cbc654844d190143d63e387790efa43d42dd535b8a1e472a9acc7f30c9e4cb2978c2a30cfa4bc29abc44919014d5606a811ea4a708b445c9252a6a71a1407e8442a6a30aac6c6534f9f6a3cb4155900ea69b0d649a5c29124e54d2614883590eda0684929833d115a22ea9a3c0af268b18f415141e98cd20d6414882bf1102221c8b288bf059207a492c5343a2ce0b229a0c22d24a54cfe6528b2f0896320299ec22923221fd48b288b907394cee0638f10a627066c3b6833d12974c4c0e046299256252a313c6270b3a18a28aac21d1066215c8aa5339a56643ee87d8108a5c31fcc11592e09087210c08453378082036299ac47d09f146962b6850902de46942c3531d8d0a4c72999c2d52663083418e532f8c860a92996c7670f1d4cae98981bea64f089c993532982fa13ea993c50f264b160c909878ca647099494c53218c7a412290ac7e924294c7e8f682daa63b03f416d531185224644988833ca63707cc0855319888246a49155317923a161241bc837032546263f3821d0c9e031c8c4531590b20702989c85711654c46456888ca4eb066c3b49275038120de4248836a61f170c1de481980a617a440c530d808e0262985c8590f194c2602380d8a4f749ec0e05307833a14da982c5ff00de0f7a915c0fd24554c0e41488d0a603204c46452ff8a1e479a97ec0d522ed4b461c692d0a5f7010c8cf8028a5f3484c2c152f7840e048a97ac36525d14bce42488bd07394bc63228876908f086c0a78195108e06f2977c8510381492e26890fc9de708b49254ec7827a00a23b8c77105493afe7798ebf04f63b1a976c913123d4bae03e810aa5d30e6c973c1c125cb215c46052e381c20422948d291077d4b8633392df81c2462296ed077056e3ef296dc41b20ed4b6633c92a2a30b) (q (ReplayFast.packedGroup 6 0x1b4c8d853d78baa131487e53d5a5260ef29e9c7530c3d4f468b683bea79f00cc1df916d0105216e46c885aa79b0e341c78391274b0a849d2829ea797208c9e148e791ce241a888d111031d4f262ec87a70e254f1e29d848aa78b12a48fa53c1807e4f0412853c380aa02129e0c8691026469a3eac7d5071a1f7c1c783912782169c3238275002e0a7a9e0c38d07220ab41508dcea77f23449dec86f128d4eee32280b9054d4ee60188946a76f18c443053b58c6e0faa95fd2bf114d4ece2898cc6a75b17049d652c78b8a4b1c4a353b18ae603ac0fc53af8e161d82990c12b26414eb63619392a757062439a8b829277204449d53a9871e0e449d3c5ff00de09d29d2c5a7002e09d29d1d2e5037d4e862f383cca73f138c9cec06507bd4e6e2c48524a7331eb40f08380a72f233c1df53938e6a129c37b5391919e0ef29c7c6d30e254dde3f28960a6e3051436f82f4a1ff012c87f536b871a0e449925367871a0e44954536588d204828b5c04b22d54d8e2eb90fca64b02bc14f532182ae44644a352838bce49d602a83d2a4af00ec0ab911904a1469e2f391a6a36b138c8da524b89c617cc1ef52438d9a04c423b51c18bba13141e3516b8bba492a89bc93310d513462689133809643f286fc5dd078d3b1e36186f699ab175c1e34ccf871e0e4462ac06304d92e8622f8ba0986b118c8b54b378a162cda611c3850ed224aa44fc89f1171303e3fa8c0984524a0a5f8c8c30f892fb65f68bf118fa11345954bf1889e11245914bed965a31fc2258ca297c7092412382d68dbb122427e46d98dba1b625d4c7690f1d2e9e11b846b1743201c3a34b9f83fe21da5cec2050a892d6e0428b59a26609425abd16d07752d563f4932496a303b40778028969b495c1ce4b4b83361da419d4b498e520c725a2c22b08964b8a59dc71b02e20c52450c36b05224ab2188c0f1062222849b59392966f05bc38b84de914308d4078936906220ca4195936316762cdc45080d301aa2d140579391272e0db415285a7063e46f48ae864f168d2d16057939104a60cac05e838b19ae33645ef836b172e086c5a2836d07460c7c61a8ec725ae065c92188a6968b086c1b5828f181e3142450c8a1166f08d40788311015e4e44194919306da0c7c5a248a1a6d20c4411a832b26c62cec59b80f1015e4e441298329051e02f41c58cd719b22e5c18f8c3525ae22844418b4b06da0e8c15f836b16922f7a5a5c28f017a31441b082be966f08d40788311015e4e44194831f166e464c1b68b45854a169c8de846722b92cde59d832b194a08d40788311015e4e441948b37169a0c7c59d8253017a0e2c5a283a316962fb496b88a71142215c4568b5116aa034c7634b55832e069c5d3821b06d607025a8c28f054a2fc42d3876906c209cc19e819721bd2d2e11a8b4507460ca40788311015e4e4418f91c706564d8c124838b0c1247041528b4b0082018c89b8ec696970c44195832926c6189c8ae841916952d1611a80f1062202bc9c88329169a0c7c8798b3b06564d8c167828f06ae0de41b6862723520a94222863d18862d2c3b483850fce2e9c5f68c09255a1c645a24b4d96760c440579369063e2d34152836d2326329a5a6cb3b046a03c418880af27220ca49b485a7237a2d1c8ae4b4b8c1242225a3c467194d2cde59d823501e20c44057939106524da459b8b9b23260db418f8b46966f0c7c59d823501e20c44057939106522cdc5a58b47968e0a925a5cb3b046a03c418880af27220ca41c5836d23260e8c5a18b4981a2069c7634b37966e2cec11a832b26c603c418880af27220ca43138b47054a0db48c98b990c120dac8234b478b4e46f48ae846716fd2cde3f38b3b046a03c418880af27220b3c194828f06562d645aa919306ae0de41b6831f166e46a45a690f3169611141c28769255a1c645a88b45915a15cc5f14b3b846a0cac9b180f1062202bc9c88329017a4da45d4831f167608845a28b5b16ae1fa43278baf168e2d325a2c32b17524da45a28b490c9e2e125b6c2df0dc60c225a4c23506564d8c5d49369173e2cec18f80f1062202bc9c88329051e0dac0698b49054a333c2d3844726c92d2659d823506564d8c5d49369173e0dac5ce87ef04420c7c0788311015e4e4419480bd06da308a5a2cb3b04420c7c11a832b17524d8c0788311015e4e4419480bd26d22d145ce8b9f0fde2ebc5b68b4786da31525a2cb45167608d40788311015e4e44194831f06562ea49b193690c4e2d1c31e9366968f06cc8448609174241225a2c23506562ea49b180f1062202bc9c8832906da0a942cf863d23a642243048b8296770c7c11a832b17524d8c0788311015e4e44194936919aa2cec1d1837906da2d1c5a48b45054a182432791c18b3e18f48e9908896770e8459d80d516912cee8e380af049203c411a838b01aa2d1432780d31d8e47049cc8b3aa3830ccc1b09321054933561958ba906220ca406a8b36999f0884959864f123a4dc45b64bf38ba20efa5f1c6671261252e0cd836312952ebe1b1927497534d8c5d7938f044e08d40788311015e4e4419480bd17c64ddc9ce82a50b4e167c31e91d317520dac6678bf297532ea4667cfc521120c7c13f91bd1dc131561b580d31847471c11a83a3049203c41c58ec7032e06ac0e0802910a2018c48f91c122b92f8e18880d526c6) (ReplayFast.packedGroup 6 0x844a4983b522de12f4a1684b90da635d47198493007a049c00c83bf23a245f446381891b7e344470a81252935336e01d81568423336c23794970bce17a42c885970bc20844105830505f60c0ca398d75028e00ec096942102ae20ec88b812510d6094413f9491289636fc70a949ba8465232a10c3af0fba08540c49491289601146df8e27048e0a140319271056a00a4a1080af05b1336ea4b85e70bd216442cb85750af215ec719949b099e35d4096803d23a20efc46388d111ee210423b81590a12142c181870b0e1e336c1b58e2707c236eaa4dce33292e16442ba85771afe04b401e91d1077e2454468884102b206cca4cc7070ad1525e2f385e9092a5264a2f942d292e524c24b8e32a933179c2f48499094e524ca3a8d68a92f12542f385e90c0650b4a49849b1bd21074a105495807e47e2a49c5790af637141f08e54a92315e42bd8d1107c233faa47c5790af60f629dcc27f277150862bc857b2841523614291bca91709ec13f8cfea8e715e42bd9472a91302bc151542f8eae50ba46dc82511b5521e2138df4a85f13248df53d5807e4f5225ec4bd285d35fe1828d689adb35fca138d6ca90b24e4408913aa76f090c2df93b6a90704c436693dea90312d4a165425a88a0acc6c44e0d8d821bda6f0c2b9055637826f4cd691b2237a415c8e0c9bd35204a1282b51bd150962ba8577284952067038495099e130c20d80371bde38446ff94751bf6171439a86c123f151fe39a85c123f151f609882e6916b109c45a4cc5998a2322a3dd44b1b3151e60d987830ad151de31e82a4a8eb12dca1754738bd2179ca38cd8707c236624b6c3ad093a25b2a37c22d28db1fdc1ce914f23cd51ae2ba85790a5535d62bc857b0bd2179c6b283e11ae951a62bc857728a312b4a285467802243f2a32c4c701d1501e2cc8595280d38ce2bc857b0bd2179c6de83e11c65395e2bc857b1b8e0f8472b5463808651861429434a8bf15e42bd8dcd07c23982a0dc5db21f94ab631e8662998b204c3054817902e0eea661cc9d089231ea5f0c9651259246664984491929245648a85750af2330c2848cc4922b15d42bc851317c122d602e85eb07a1205640a88e127ed14de02c880e80af1b0c42085cd074e246c09586f90dee086c0ce941b05ce0b9429b836302da245448c88a3116a20e496b805725595176258942ea76715d42bc85770a164ecaa2dc6c30df1516626191bea8af1cbc2955455824e4742a29c053101d514624691bb0022168487e544f897250b2a26c757237d512e2bc857b283d449e89388cca89312eca175447895a0f1aa22c5770af6510e05c864507f9510688b88cd077550fe00b80d881d315d42bc852481cb0394074880ea87b15e42bb9426a87747bc37c52cb81d64b2aa1cc221245e1612a1bc65f0d61243648688c8a68703ac3389342a48b49141ce51878fe6113c8c3922fa45e1a72922d245117d4a7e94f878c96731cbc2ba85790a262ce296fc8d1104a4b7aa1ac06301294b7e96f93c2a867125424b942f1a9d50c62bc8577024e04b40958d4f1a761b7c249542f8af215dca15542d8da646eaa15c13b091950a66a78d3b284f0ed48b754258f5a077c2b4542386160b9296fc8c91026234441288c71022179c68e93f900aa1834041866704464b7aa10cd4507c234b2a0fc06507b550763bf81af06a54a863f587672541506e365876905cd50662b686eb12fe475c39d541786ea46ca9c4d389177d505625c83c6a25f1fec897518182561b0c0ab918105cd4c06980860ca4cb07ec93253938b824e4aa09c05d04b9504631186250cf245e2a07c75f0c4950362fa93f4a8170cfc8d448fd91fa226aa04c7d70d5d501e23b800907a5501639a8514a80706e489054018546169c13853ff884a11529fec52d27f620043f041a9835215129fdc52d0e4214929fbc09f27ed4fe62f3805507a14fde31783ea9a2f179c68b53f5862e09ca9f9c7750f5d4fc62f3860ea7c71bdc9f18476a7df135429453e389aa1cbc294529b8e1a1eba05bc0b701720d4a6f3c72b253534f629d91c49a5f00fc5f94d139b1a344c6f38d2f1a79379e9f18de6a7330d8c37c4d139a6a3634689838d07164e62689ce0926d6344a9f6c5cf0d860944172812510cd4ba695b88271171355e10f92e890a7070439f896510a534be15482b71a5e4d9c6ab53eb831202129f4c86d27cf233c9f2c5d1007e0ef29f1c2a926d6373a9f0c8c312d54f7e173889d10bd015e12080a100ae002a9edc5af0e254e5e36182e5272e226a8dbc5e9236d4ea613c825096b7014c13c8b5a9c0716240904db58d761bda34fc69f032534762f380550c1a020c22683d09a2f01549ef4d018d2218323eac7d51a01344e1568dce9a1f020c8d7860c8fab0edc6c68db51a1e1f549ed4d019a0234d4687cdb5279a36341558dce9a034f846da8deb1a02333c13b8d8d1c0617149df83bc9a034f846f58db5279a363470185c527520ef446388d327c6343c68082ad1a3a103420c8d131a2e029c31b842707d54f8e468886f27c23634701827f128d4f866c6803f006e4f6c9f08deaa7b736d49e68d8d1a5e0ab49ed53e19b1a00fc6da87d5883e101c3ea93daa7bf109c1e8493b884e24ea9eec5e70c19235646a83ea9c07380c6da838f07220a1c88253db9b6a4f346f58e091b9e107c1558d34a7b3)))) (q (q (ReplayFast.packedGroup 6 0xbfc05f80631bde208425c83e10b8600f41df88c9102615e42bb81530da6124c0088dff1672025413b91a682a70f2c1f0815309ae37ea0a9c8210aea15e464981530af2144c3858c9682a715d42bc8c850a12322205fd481017e0f846f788210b8600f41df88c91026231c47b88110aea15e41e581891a32135c096815319250f2e25c8dfe82a7089c1e482110ad61f649bc81890a12182c68c8cdf079a11dc33384490fe61b14364892b262d02fe25c83e11bde20842e1803d077e23444128841118e15d42bc85770af62dec5bc8b7d16ee2dfc4e78d2d017e04b4744870b26f902fe1e583a90ad6054c072880f044206741f284db19de346c744808109ba112c05f884289b715ac26d84d719d61d3429a4d2d8aee15e43699455092533fe01d911b04a12e3e2e2860c914f0ab4699489b8fde4dca25cc7570aea15e4260852685ff180c17f8dc7097237a46b48d2d28ba371444d942f1b9a127420e8dbc91370bfc6e38603097235a46f48d2d1b0e51746e285c511363734360841d1b7a36fc8fc872f28b1226e17f8dc7097250bc6b444b9897237345c78821113636f46df85c3077e23444208e2305fe371c2ba857702b206cca4c91be89732e3c410889b1b7a36fc2e183bf119a24cc25c8dc505fe371c36088a70ded2e3e67f8dcb10420f8444d8dbd1b7e170c1df88c70972371417f8dc7098237343608b8f1b82234442088d3024a1f7410a8421082a34b46e19403013e109c6dd83eb0c5618dc6d88d7505b60a826bace2306660cfc1738db899ff12e46e2882107c2226c6de8dbf0b860efc46382ff1b8e13046e686c1171e37041d482110c5e218411f8d86971f0f841d48211288a10246d893b71b95226e17f8dc7097e0bfc0748dc68973208417f8dc728d236f42e18dbf28d236f42bc8577076a45bc6dc8575097212bc6e686c3171d12e6a348dbd0af215d4291942d23761cbc6e686bb23f10bfe1f087cd0aea15e43ec860309fe0bfc6de8d751042226c67f818916fe2de45bd84d726fa371425c87609aeb15e42bd8de91ad234b4a2484071b8a370426b8c79084e104c6e142ff87c208442e18dbf1aea35a46c3823f05fe51d46e242ff8752135c24b83bf118e204447b940710c21b043668dcd05fe36e26bacdbf0b860edc1f084ff0af2052441083bf118e233447b89331c4635d46e284d708ee32143668db905f6134a6bac5790aee0ed48b794811ae9388e2bc8577025a04ac6e294271b7136fe01f8d869aeb36e49d68dcc9137011441083e109fe1f342bc87d90c0635d43b0889b191a325c25984d71b8935d62ee84cb21f933a609586c322124eb244dcdcd0e6a371a410c495113650b441084a5093e51347444821892a226ca1688211c7e126ca268e42913720846f78ce900761714410849502920f842ba85790aee12a425291cf1b9a3a741da916f091a46ec7118127003216a435d889b05ca0c2c139827727821cbc291489ba722226a674c82119d236542548dae99d333a424a942d1b4533a6410849f1b29208624a88210b4217748dd8ce91b5e12846d14ce9904212542d091bb0bba176c20e8ce9094235d2410c495078e20826bacd5d05723a82674cd4f05723a3a410c49507c215e42bb841d19d212544108d190942126c691944d1a3520860a4802d092a100c4108da30942126c6d7944d1b4d208602a83a90b8a09fc6ba93c3104221a48964d7584fe171411f8495042206240a6825110ce21a440788130c1e1cbc8df8e6d013e354a674d4670919336e46c886c971f515c8fc49058af215eca3848a78e5e46fa1f0c5790af637c41f08db68c0b003487e45e583b64c22108c5e70bd217841088e570c0a38cca478dbf114e52442f294651ad1229e02294608bcb179c2f488a728be084472b86051c66336c2f285e30b22165c2bc856b0aee00bca39912d10ce21b443588f7107e24cc48294512925241609684a108ee055c23c86f70df205bc39987671209229e3028e330bce17a41088e57098a5132302c5e70bd22e3c30284950952127ca2f942d292518165c785e70bd2084472b85e50b22165c2bc857b0c0a517c3ab8ce907c2512ca4888a705f636e2674cb8f007a16442f385e90422395c302945f0eae0efc46381250bca165c2f08dbf19d25234a4888a705f63852453c03d077e231c47b81251cae15d42bc812b23a20b940c083150a4e229c25789092926138423b4ce986160c5c70a812b05c918165c7803d0c0a51ca671c03d077e231c092812b05ca4b5c8e84cdb8af215ec67483e119c518162c885970c092e3e2f385e90422395c2c885971ad251cca2e942f007e524ca2f849d0c0b47e41df8605252512f689b82508423179c2f494970422517c25e8e331aea51ca25ec4bd0bce17a4108945f0e6a13fc3ec86030f9a1d84a4b8cdb1ad213345c74cdb897a179c2f4821128be1cd427f87d90c061f343b0949719b612cc5c74cdb897a179c2f4821128be1cd4a4b85910b2e1bdc4ad883f292651cc0968cda897b179c2f485e122fa062425e9491289636fc142806327e945f62f485e70fb213fc30187cd04221d84a4b891528be35a4a398d75099a38ca6bac7350b22165ca4a44bd8bce17a4108945f0e6a525c2c885970dee255c09285e103125244a258dbf1c2a523409594228423525c2f385e90b22165c2f085790aee) (ReplayFast.packedGroup 6 0x48142c15543845e03cc06a845d02415506113911aaa7f1904a4454dba9b6063aa9ec7d30f960dfc3d752378ae248dc3b3891312614cae5a5836303364caaa9dc5ef0c3d36ee3408dbaaa731f94375873aaa6f1f7c3ee813502cd54c628e95308e071f4c3eb847f0e061b82a9ac3010f5d54ce0238166aa6311fca97c4f909ea05ec1ee552d876a0ec427a552b8842047aa94c2eb05d2468c0119298aa4f092c1da86df0b7554960208094aa4711fc29647b38492091ca284741a1f213ea39ec7410f661cf2a90c6eb0f19547e32e9518aa3b03fc10b531385224c4aa7ac4fb29ea13d2a8dc0b3054554662348136aa2f151410284fcaa2b1d9c0ce878d10b321640df528d82de4a3297cd2f91751543e295950f0a59544e0968cfeaa2312b427e4195829e0652a87c47d1bcd48269389208aa1b053c0e1550ba2221ceaa84c33f0541541e41988b2aa0b1fbc2c3550388ca04da2c0d2070b0154060be831ca59f0de4967417182e2137aa7fd49325314dee03e937aa9fb01cc14654fb80aa4a0c46d8082a9f3019421f5263845e498aa7bc369239553d60bb8490a9e71084a57525b82da496a884c16d22112d663f7822716b153c63f98586a9df05b40c752bf88924b025acd2d70a264afa03fcb5900fd53b62f392c6a35f01548d793dca9d7034c0bc54e98a26318aa63c711298d539e0a08216a2271c640b691129097212c0c954e5807e0942a71c01901213b36018803f1d99504e2f59412a9c307f43a354df922622eaa6ec143092152be11b8467024125a63af94ae83cb067498a932c838b1d7c31341c3838607940e241958e8225a44258191832a079c0c854db83da06faa6cc37923e1535e3978626a9ab0f7407c82d4a80752fc0379402a9a717ac02e949b04b9520e8c79482a9a314b429584ab09f9533e0d590eca99b1fc494654cb80d609caa41d48302414a36112928ca993017468254c78786177aa62c0450121530e03084fca98306bc1aa54bf80de09c2a54c06b295152f65c094bb9952144c651549381ea524a44fc7f1044a227aa5cc39b27c21cfaa5bc05328b95266103949905a952d603684eb07bd2d8e9948b62a967149424884fca9631c640b69194a95f1d5c2ef54ad80c6018418e54ab8fde089c2898586a87f0034a1f54a7a94e5142a54c31904e54b0611692c0a94f0d1494c54a591462ceaa51c51b07b150be007942ea94301549e7549f8a1644ea44fd2d7113e0e6aa4ec52d095a379a90fc237243d526e43a88d9227552661a280b52531525e1a282a4a92702bc16a5465a8ca523e106811aa90703cc34352c18fee4b049a051afa35e020aa39c58908d951c63b691aaa8cf007c06c54658b3e16743ef942d02362bf40788686a8c31c6439f545d80665172a2fc06521495176041916d12a1515611780d502352f865f0873ea8a303c416a544f859e1a1aa26c0f1289308bc091542f802e0242a16c1fb040e046aa11c22f03c5508601e84a90d86454aa0cc06507b9505609294078d8604ac17354038d0a3732980d30107792fde22e8686907b17a43064435886a20f25d1cbf706d62e8a9fac22f02354f0609583e4a76f0b3c150529b8fa61f2c94d53b1875a520a87ac7d321e9469611391a49a0316fc680539180720ef288dc7e522354c8601d9320a64f170c9e0509fa13e42223c8c7e70f214b8622692e0a50b1fa4993527f8fea49fa91cc3612471333e1149284930f141c4c34983999e260a711c5ef1c454df68ed8b928797141c1e55379807609428ffc5c323fd44be1c6912ea6eb00e41df537387124ec2994c51326e94c5e11492b4a5fb0dac928528784564a1a97ac223072925fe2b6897ea5db0d9492e4d1b88ba346a677c49519dd4ae62ee94148dbb1c8c36e4b4b86c62d2a8dac4b123694ade10f92b6a33708849594dc9874e466a61ac0f318690bfe17f8dc8a5270ca41c051f983f6081c09051cf802600548ec51858b8625428bec5cd077d45be94c829ea26f1cac994512d8bde17c43f0511b8a1a5062884c71906253a7605780ab05b13a2664d8b29089631ea72bc7d70fa61b848ec4e3380da0f6a31fc63f07f9388e31c85d30b75378e14580969b9b17dc1ee4dcb80d2085a6e3cca7191e143c5c24dc3a0e63b740828f389b7f08bc07782169b7b0c8c196826e9a0b17a412e4ccb8faa09e46824afd8af603cc10b49db844a063a4ecc9d913b616ea577c21f0452089457e4ad995b214245774b998ada15c46654b9397262e645c98505199536ee33e85ba9b731f4c43b4db184421fdc97a49758fee25d26bfc64f0fce1a6a6bac0af054934ce3fc87609a5b08dc23581209a3708bc97e4cef8936129c2528e49285a38fa675c19d0d9132ce280896f25da16024e7c221037d1d36115844b25651b2611081c08a6b087c95c44db9252230c8a544d19ce651146f143e58d860b921e5c7ef044e461459b40bf87c2180c25c80bf07960f946a98de910421f743e6857b0c06132c201841b081e39b474c86af09a239ea1f2c3cb017e513c1f087dd0f9a15ec30183e51a9e37a426584030836103c4108e691d1e1abc73b84d1884e1a4465943e5817e177426883e1017e135c2bc8d691042132c64243cb883a02fe05f8d7e82a7135c92140bf85f602fc6f788210b8647440938153025a04ac70d41538af215dc3698492817f)) (q (ReplayFast.packedGroup 6 0x585c19685630aba58965b19602ac470b3cac655ab865a02dc20e96170ac6157413b810116c63b748428ff92b564152b10c5cb226b00c489a8250a9cf092ca7355f39b9a57cc00c8490ac3f00f42549152ac3b0bec3d756178aba585ab0dd61b2c260ab4766561b90da233c9f29619855a4042b0bc5632c2b0cb429641458dbe0512b09c5cb04a140268058427201158462e4917496bf472c1ca88bd11722124455819316bd583e7de960d85723cd2aecc7d30f961ebc94d95d8ac0742147e082ad20312eee5dd9602ac171c342ef56099f86406c1569088ac0f40441568fb6ac0b3ee41569012a1b341dc80b82ad1f792ece5d98bb706be30da5ddd0d9203a0aa47e24b4396862eeab01d00f20920ab47da56018fa61f2c3d7929b0e0236ea853d0511db2429ca5b8ff6ab4b45949654bb386ca0d645d955118fe251b60cd8d56a043087ca5c45b9802a0ec42dc802321aa51b45504fcf86ea0d4a458c52d2a2214aa448c8b111224b2a5ddd5a517753d167a2902105563f3a39ec7f10e7a0e72affc143091951b6add946cab470a4496555a1ab42568c6468505192d57ce3eb85f72a5e564aaddc22d044a2dfa29acbc70a6a310aa6ec7df0fba5372a91c225043e2cfa05bc415016d53261ba9298a64f41848419055264e3f024e7c19d139d02dea95828b016d4c8e62f95f318c102de05b86850d0654aca0c808d0f6615743eb832d26460ed41d78023004e4354210918f2aa208bc3d3856329a2059c8438f8515254c8ea95832d016e1a1434194190f660b0c330855d04ee1f5c8d1870126465544a918b650a563ce48419061050a3fe47e094c9006e21c44338946a647023407887b30fbe1f4c3ee87d7019e044c876932302861b825fbcfc11ff2415476e893b8ba252da05bc4150c72197c2108bf70116157413b87d30fae56ccaa883212b1256ecaae95b91b9a388c19695ff09f62d9479c908320e63f047fc95fd20c200dc15082a300ba251c1ba80b710ce24ec83455ff865a022c6e687d70aba5342addc42123f2554431c865f2b66198491e82a10d0203cc3eb8bf70aba0cb4acb95fd16ca13ec27c8437017657fc555caab2b762742affc5bb091243b2afecf391f820aac80c55978ac614b25fbd59717ee047aab5c7d30fae55aa5b1cb6326522dfaafdc7f5073957e627d8b64a7db04ac9f655f78fea1a6a894d1291ee90636112818cabeb459416555f38892315a91ec3752aaa48f41258dbaa47b0dd41779554914b112491e42c7862a229416355f18fe648f2af7c51318bd57b601b92c6abd747ac5e455e988420472af3c7f50d2d2e561f8843e96d71fd434b895524b12d7e5af8b95269a2daaa75c0cf29d5579660c8291188555568ef95552365578e0fe820d023957866218c9b269a30625d6cbc517664d345d655df898614b2aeecbc70a262cfa5a1d5a5044a087c5a155db8a5a120429548598ed2066c42c878eabb31c048d150d589fe4352aebc6eb0a1a2d52aeac44b18ad1cf69f0873c84bf017412f55d38896304aae8c7e50a26160a877d0ef2555573e3808308914b224445250d58e822d92866d0d50b124332584c22504362c22ae6c7671871572e1168586ab9324d43c554e7a9ce00a20a2c145092152e638c94b8ab8f0104048407187ae01c2ae2c2330e8d56563509594ab87153cae0c49309a54ca65b193290a223222a3ec6c328f955a61299568aa2f1f4c3eb9516ab7f11a42115571aae22dfaa73c7df0fba04f4a7354cf835a533aadec23701e6118409055bb8a262a727c3c03f00763e1aadcc5ad0b661a1aad9c3b12b6556de09d8166ab6b0d745d955b387665524ad8c0f3087d56be3f787f118dd52e63f894b8ab5b03bc03855ab8b9252daad4c06b2b11569e24084f8ab4b08b411082271679568e288850b190956865bc8b7b0a062e0aacfc2370e8d567689b8b64ab371754a9d55998bae54eaac9c5f707b1523e0fe948ea6ff1674ac94b65a6fe2d92615c16f02da30aa3a0d52d0e81554e0fe955297772dcc10d8bbaab2f17bc2fc828cab2b174ca9d55938b3e1a1aa2ec5c928b955262d59548ab131f7c3e987dd0f965622056c7df0fba02ae05680ab042d564602480d8ab1f01a41ee558d8c820a8aac5c0b5042d56268dc8274a5ef07ec97b5587804e009417991d8a6534ca46525585803e059aac1c4c10956395aac0c20706a955fe2138c56aafb09241258a812982298aaa8c1fd2aa14a163b48361250955ee3f894daa1df43bc5d455798a22556aabbc01707b916062878580a8e315b4a3891d4aaeb1d9c6274eb1833a3ac24aec6410541207640e895ca9b70d940a794daa223444439f55738fca086c288814f0dd6556290cc767243155c62248b76aa47548c27e53238b6e16d417882ef264600a2ab7c7012adb1f4c3e584210f5d55ae38086e0aad3180c14653338492091c1259332aacf1f5c0be95271bce0ec48d1824704960c72a93c67f0d061f5c1da95272346091c18e5565aa4e13f2ab1c5ef0c45558600d83dcaabf08ac2258586aabb16a42d78686a9b7086ca6d839aaab7053c11283690732536e45e88c11092215ca6d555982da1c64a85555783fa13e2aaac1ad0545554e1068122aaa308340905523aa4613eaaa7c469023d553623f84f8aa9718fc21155498b621a1aaa3c245276155161ee8de6a40b) (q (ReplayFast.packedGroup 6 0x1ebc1ba953d065602dcaec956b0d0a0d6aaecd40f23de07a4873527da6d249f2ad5cec521ce0b3cab5552997ea25d4600527d83d2523c78f80b70c4e47bca0787d721ce103c124956b059e582c07883312a520c728f7d36924fa1f4c3e5940f2bb21c1c3d7830105ee1cbc3c18ee1211a40e47bd95ab0d8604ac3af91ef210949f63e987cb281e576438387af06ae54f478f80b724f957ce2c494652ac6585aaecd40f016e189cad595d89e530ad479455d982023f1477090890b8a570483285f728063f347fe55c18b8a015489a50e985f60c72873d0e7055a43a2ad5d40f2ae35444844556f9e7a3f14155901caad71f4c3e5956a8b0308840a785809f570acc15d8faaaad719044ae83752c3a5552a88cee104fe3f1293ec4470cca49f24aac9552bcd49669899258a9931c3c383852ca94355c45c0540f83d24ed620a811ea47f199491f9646a6272554afb51f7814e4ed28f7c4a7112e47bc37a4ea985523aa278fc1e9023d3c6678c82791e3d3abe8fb83bc9d4f3a9c13d8eae9e1f3c6413e8f0ea53744fc19852238b9a3f9a8f0c12d093e474289fc3170611429e2e7908c9fcb17242e18fe4a00317142e585d1216109c62fc82709fbb42342548f7a9def17a4777c27b258d3ba601991529d7312c4adb4eb7a27e173c2e8905a9d6b3ba475a8eb7093a3ae2774cee90952127c77b4ee99dde12847744fd1893e3f727e6c2792b5515462a895c09f3b421c2548f769f23416c82a84a71ed93e3602384b72b6d3b167c68edf1d8a3aea7c6cf8d23c23e6a7c6c27f04f23fea1f6c8c711a60fb27abcfb929423eda773d1cd094212a48294ec584fe09ec7614ebd8d821be25b4cb691dce3af413d8ec496d32da47e6827d1f392da613c827f20012a4646e83ea914b3f447ab84a11fb11a1e238814f1f1907a63e981e90d0e1a9497b867b016e2294a9f8fcf0bde4da408087cb214e189439787072a7a1ebc2ae85630aaa107494d83011b7a2d0c7c88a9117ee31045b491d922c61aec75d8ed324463b8c759803b22a54a6e2f780b7281d429e45281e90d0e19eca9f86191d7f15742b1852d2c491a1e0f485ef114a4da405b81010fae189c31187070b3e16842d2929b0bae0dd46ba855d0ac6033c0698555082e102cb1f821903fe3afc34286870ebe1d04180848b21b24894805cc8b18ee11246444ebf8bde188c94d83750c4e175c9bf843f28061d7c1808bf718822da48b18cc39dc23aec1568ec896d32dfc5b78b6916ba4d245be4c4197ce2fd46008bef26922ffa5fbc89b17ed305e5bf8bad92ea2dba44dcedd1ff216e613c8fc0891341dc156901683d32294a8c841703d10bc63048ca483d3107445285630aba03549b4889b0f6616e41ba8f910cfe35d434182f103d2034c0679553017a582c2dd87010aaa12222dcc7d30f961f5c3d795d90e0e16e453d489b83d2034c06782f1017a229406a953f0fa64bdc7e78bbb0ac61574aa985550f5612262449369176602dc3eb889b175a2d8ca6895112716420c30495ea975b1f5c69984ff2bd61a44b044489a0ee3b647de907504fe586a178c1e9019e03542ae92f7114a4da405b87df076217dca01963d2b1e373410c801b05e25324aec42f18bee500c2b180bd0fa65574a9f8fcf17661554af984ff23d63afc99191cb072a4b9429a41e983d2102cad841e9914a1a14ad993690aba158c06a8a912c0254fc2aa80d3019e02f43d58681016e500c9b48a910fa64bdc7e78bb30d0a56cc33e81012c1607a45d6848905e12a468058a91153a143c4e842f185e216ea244c01907ae059c292848d244a58243488c8a85e30f7c01482f1091255aa5d6cebf214d229632f80b72c8a1eb4ab7489ba6d24c8c05b87d71686226c69984ff072a230449288570a6a4e243fb91d4913719943eb938b2c5a2294b1593891136330a0f4d55325ee1f7c3428afd043207a45db8c5f182230dc9898c5c83d30e5446088b91176215c4558883175a57946758c41193a07a460b564997ce2fd460181e917dd48feaf8923f18bd591e65192c118c15796af282bea47f1fd4a91923f2bed49f65fa8c0324fa2e92b22c5ef2c73174c311556f8c7202dc32493690cca157433080d5083255b4ab7870f0e0e58e4b2255eb994657ac63056458a5a2d8cb1d88a4ac731a1434095b316c658e2b21c27f2269590680d904705523f0a95fc3311bce14aa1adcbf5174a2fbc1ad92be8d0f17dca018686ac7f554c97b87df02462bf4078937eac7b554c97b812315fa563a343d4510d0d58ee76e8fc104fe420ab1cd00b0b7558de6449635992614145bf5511980a2fd45d2951117dd58ce3e987cb0f5e4a6c38091d8a8db0d6ca36563198c225d4651562f980a30042838bfc9f430cc417b95009d7f3e8475f562d9556435295fcbf518062fe495f8c00ac57317c6528ca32c562f1a452cc0517ea300c5fc8c010fe208b4452562b843e18245b55629980a30042898b4eac2f1c1c69951eb97ea472c6004f9194ce274c5508a9314f63e444ff500b953a29e48f589fc9fb71d5c2964fa19fb609f413f8fa09fb73f6c13c900aa7d30ae47e040b7a7d202dcb0b832d0ac61574b13cb63270d56ae0299134a7d302dcb0b832d0ac6157413b80d501a656ac086811316c654dc7bb856316c6421420e90551f8200f49f49612ab5702dc06795ab2c46) (ReplayFast.packedGroup 6 0x49ae114839aa2332d3408441518076094488c81509f5b08a493581069f3b17649ed86629f333e648594f919f5a3e747c854c38b5a5582a5fc5a92b1d52ce2ce85a70cc501a61ef806910ed079610e836b018e0792a54c63b0cc550e63e987c70d69504630c86150edd02fe05f8e0682b7200c3a3415590021ada002c15b000a0552a01c5f30c454f7e2e985a70c7645e431053b7850e07129bfc7f32871423e096812b211d4d262f793d283d30ec40f4523d859e4732639c7f30fd231ca8f7cca718be0da45e351db8556406a8e7c22d269144a632091ee9fcb17447f24f8d83ba3e32874c6492c212c261118b08a1a31c8caa64fcf8fda56ba219c67108653d7e32093b69e4b17fca5f46dd82ee1b7278fc24527bd2e4e2bd941095b30194a6145518aa23c945c945f98bf2500a31fc6a12c890d6e27e852a83d317dc2dd40b78ca623b44a140ad9f9e02b433d956b02ea02b47e781e90cf202dc3eb835b26de2b6431f96170d4a158c2aa8cd52a9518fe05b81e90fa61f2c7e787af05ee02b43af8f1f0c7e11ac09b46a38022006404a463f816e07a460b936f1f9e02b433b867928321f5c29284690aaa18fc21183af008a025487c80190d453c7e60b87d30fae12fc255960b0dc2560c8e7801d01292b6605b81e926de1f4c3e58fcf0f5e0dd4a9e87df0fba010408980950aaa3d7a1adc0ad1f9e3c7c0568677016e3f3c0f48115026e18942d285a30cf64734a27833129d60d6a4f2d0d115b22792868d0d113be142c56950d18a26141c4ec4f459e263d127e7c65f01593eae8268427209d05d61818bba815b05d405b81e9015a1a14ab58fab1f9e0454a074fcfab62102ca074fab80ca0254020940e99d32d94b01470d80ca0252380c27b1ff905d60ba81e9015a02dc38693690e0e0bec181870f0fae0cc438094ad2b4202540208e028e1b05d40f4870f0e0e02b405b852926d21c0638387010e1a0cc40be9567239a43a20bac1e9247633a40ba4f25a3b61542674c0b716be07a402287d30f9602b43d7837b0fae025400c806300c20d6c3518d3296bf17bc2eb86228d4712fc1e3855d0aaa1684a594551991232342838c8482eb02dc674937f2ac61f4c3e580ad0f5e0decadc955d2a9207a48e686a30fae4dbc5af96171f420d6c198817502f2154402095a1270d2d7e2ae80b719d21f4c3e580ad0f5e0dec0f491cd0d461f5c868872f0ac64dfc3e987cb0f5e0dec05b953d168613fcab1955d06ea0d5c0f4923b00e61e0c3eb85251e4a044408c855529ba13f4773816916be3162792d5eb1f9e3eac3488f249ebf00640d8919e99d302dc0f487d30f9602b43d7837501e248f433f82f70d461f749b782a52532260c18583230c4e582c7af90e719d13d7e05b81e900c60bdc1bd91290b1208dc7af523d808250d4a7f4fad9f223c9e25184a51ef93c5678a82b905663eb278acf27055a3c52674d0851ef6422481c8ce92119436e141887b1179406656b8ae308e22b3a789d0db1e253eae84590571d5e3de2792cf7b20b23abc8464f139f563c4c1568f249f570ae47d540ada6d202b260bc01300360252056cc170d0a198431c845d2b6648f44ae80b703d247342ae87d7015a5914b0b9019294f158c5b15019a032420c7fc86491f8209ec1559648a82f11245524c178ace4da42ae87d7015a02dcb22961703d248ec198913716ca19243328563182d48ee0328dcc9f9f41e48288eaf1ee5380e7e08f39056a4112620cfc1210609ec7fc40ad8aba02dc0f487d30f5a380c8e6936f2c8a02b420a85630aaa159c9a2852d06562d0c8fc8fcf282e31020c6d5fb24760632a0bcbb30691380e07880ad282e08dc701541783d21a0c34294190fa61f2c05b936f015a18e43ee87d70cc210542b1852d0a4a0c8c4c19416982f305caf594a126461fd4a378bc729b63222a0bc0f1253247e4aa89565282d4f560c9923b07294afe2fb8437283147360318270a2531a0c34294190fa61f743e5898329520c8c95f852d0a561c0ca9350d19f4214aa7e8c5d127a93d1e2508f469f33434424f8f989ebf463c1384f599eb23f447af4f59893a12a47ac4eaf8b9a00f42548eae9dcf3b9c89491cca8cb3cec13d8f1c86930d2482340ad8aba02b291fcfbd20ea09ec7fb43499f6a09ec7f740ada99255b40f49369016e010404a8063299201840568065022a02f427f864906ae0dd41bf8b43081a56c491f9323072a22ec44191cb2bc902b60f48113015a1f7c08687dd042e010405b920129fe529c1a48309038e130ca9b544f86f6069278fc67b289d1a8e3e987cb060a54d21add0e9066107a61ad867b03d23c7c351944faad6503e873956ea1d30c8c3e987cb0fae43a418e82f70f5d45de11b846122ed49f6078811a982f305cb18940f18be56ec93e540f844e48c2874d0e906614c4e2fc826e92ab2554afd52318fe648c434d527da62657ea8f7c5f9289d0d6e93e835b046e07a405b87d72be6047a1adcf1f016e07a4a07927d06560d6c38391ef2b5617bc3af86230b3e16842eb84470fa61f2c3d7830106ea1f5c9c390e72ad60a943428017003e37342b1855529ea12449128c5912ea58da1adc1e9016e0d6c2f786232a5208dca325529816e07a493e832b023e111ca94435ba4fa1c1c0f487d71a660d6c2c4811e86b71f5c93e87071a6613fc3e987cb281e))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc2b6965c816315bc2b88c9080ef01dc70785a10b7a04cc058803904c259541de88c71022234c9d080a91b42365c6cd8da50a76138c255848a8163383c2de80b1093a11cc47d88cd077102c60998d29084202c21e7c8d71022238446383e900060ef2058ce0f00ee04cc69485a10b7a15cc2b8856d079e4e8413080b10952449446488ed08a21a447468e971cb6138c255848b0a923302130c5710ada128c39a83b9121a1452058c5a10b7a15cc2b680b1077223244768260879f16f42b9856f0ada235c40888ef11c2231c22883bd0d22000c1f49666816316842b9856d0162098622886911d1a360c74b91b51cb502c62d085bd0ae615bc47588ed11a623241de800307d202c469e840b1cce46d4725413380ee180c2ef813303ef108469b41338b7a00fc1de88c711a602a4060c4091be502a62b9856f2cbd01de70780c11c0a174c13088c711a601dc68f8cfb07ce345420582b919e901de46488ed118e234c2b9856d1c160f9c2298451020a01dc694840b1b3501de05480771fa102c62058d768153234415b88cd121e21043e081f103d61edc2b8856d015212a47e8864f00fa3abc6af851710a502a62b888c7102215cc1e7810111a60f9c2de80332caa234441285a110362194042827704f202a436182ad1ac6254c6ee80b1015e3752054c8af0ae220442b983cf056e08fc09283a70b7a1f0c3e087bd03e207d405482ad0c960cf44308cf10bda22a418a40a98ae220442b983cf11a60f9c2de9655074e08fc3e187c103e207d40fb82ad0c9602a4430880f0266218a40dc1011036219603e8fd0903715c44088573079e08fc46983e70b7a00ccb2a8825074e16843e187c103e207d4042827704f2219432588610d86206c005809b1ac637744a9cd4d12a6351a6b1cd731ad645a46b14ddd83ba4c226d5cd4d1a4a350c8da8d509abf12a40024cf18d860b8a130c5bd12a2347c67d803f2305030670780c10b4216f42b9857119e2013c0328d5f0772231c40888d311ee0f3c1f384731ca6392c4a982609acf12dc8e24d5f99e2019402780c10ae615c4254849d1abe231c40883cf1b2e598c7294d5fa7ca460c6af8da100723e346944cf1818233c46b388c7230600ac0484d6799e209846acc043012134f624a84a31d0e34f47354953896e34f2130cd8f0182595cb08803f27ca234415b88cd1266210443880730b7a1f0c0f881eb03ee0ae4083882f105620b443d88a322ca214415682c90c9e3f446b384a91d5e1be40e085970d86056400291090012098414140c180e616f43e185730ade07ac0fb87b71b5600fcb2a965727ca584446388d111a621044088ddd0ba63a3470e8d591b061a5c4a98833020e25cc06082ab056a246c1f48ddf1c62387ca058e709ab316942d185730ade010c09d802901360fa473880b1017235641558dde9c3b15cc2b8804f00ca0f3c72d4ddd9b564f94463881111a2210446980730ae615c46ee8d811c3a013c03283cf1cb138762de803f2caa3a2c9f288c711a659926eec7c30ae615bc0f581f70f6e1a5c4a98833020e25cc15580c1056a246c6ee83e91c5e387419f91a91cdd59962d285a30b4215cc2b78043096e04ec8e280290a76026c1f48e6eacab1274b344dab9b5636a2678c10119e2013c03285730ae215b4b2b845311d620441e78d9699e304042d085730ae215b4b3284a309521274678965708a623ac47688111192460c00083cf1b2e357c6d091b51b4933c608085bd0ae615b467896550779599608085bd2cc959a61df921d08e5599e6ac840b1ce111ce2b785710d8211ca678c03f19e236ae2e98daaaccb15cc2b684532c020ee2678c03d007200ac2d285a30ad633c46aa8d810226043409a80cf0051598e01f96630572350ab31d6630782231c46983e70816392ab31c4a91f1a35ca1f3c5730ade18bc1f356618106209447a53a18ae615c49d0565f813e0fa223ac56f0ae204b423a565d8d221142b2dc13b005159662b6857318f9595e2b9856d27ca5956b008452ac2315cc2b69610aca71b3417256518fe616129ddc95d277621dab27c7150fae0c5412982daac9701bcb25564d8c3218542dd50dda1ba09d2a93c8090cf6549caf9564b8bfe0f72b24c72709f54cbe1a3932eac3719ec885961b05ad59162d3859f0c49549ea93963f88ca163ab18cba500fa2cfaa93c67b1012162435a8657232619ec40485890d6a1eb42ba838b06520db4b1885492a4d58de111807d130158c68c9867b063e0db4b1682a505ae0b6407c8272ac5b005c07a962b84e6442ab12c6db0dae1f82b0ec7230fc21b6c27e561b81ea0a92b08d3e52c021142ac7d0a50be6563c037910aac1717d4139560191de232aaf9c4650d6d57ae36886cf0fc1579614391dcabb308741b580c7038156e63b3878aab6708a41b3839aa3db05740b091ecab5f200489855ab8452560e1ac839aa45303ac914556f8ce209544ac556d8ba6187aab5c71f0e3a16eaab3c667089a1a6aaaec2292ab955961068442aac308a403e955d969a042aaa5c7f32a9555363df869caa9708ac2278586aa9302f468940898e4213ea043c0890002021aa9ec04926c554de2d385af092200641ee55358bf61f82a94d12d0c3d549e8cb912ca9d74c1416d86852b2553765f1802923da018c16d42dd848e0b72a6dc0130036024a9edc22924b1) (ReplayFast.packedGroup 6 0xf3c27c843712a508ce2b685491539000e11985490ae615b40018c7c80ef1214391952e800708cc1fb800300ee383c3e1856b03d61edc2b6844710ca0ed467a847d090a2a746448dbb11d613bc1ea87770b760fe422088771832084c07987e11656250c65185ed0aaa329c3758ca5100a317c8f78b6b24d6192445c864722ca4ac24a1c56b0ada259c4008ca70dd63292475cdbb087a110c1fc820d2c9216ea432c23307e215c42b688eb0466000c03b8e0f088e250c5648545040e21dc33c8cbb19821bac4328b99065a558a564c447046615c42b688eb15a62b5400180771c1e1f4c3bb843d0be621942a78cc092a708141068db90a8923ae11983f7088e0f3c47587d70fa610dc5ce84f891d7111c11988eb041a1d62475c44707ee0f3c11984f90fa215043acc3f110ed150610384390a890f3e27b84f5041a1f5c2214233915215c42b78c910aba15041fb800300ee383c2238ac9092a23ac1d88b87079e0f5469488650c3e2e8433c81fd046621dc27c83f307ea100c3e8847312a6004c3ac4b8782b61c84aab4ac995920fdc223854109f207f40ad855d1c1e15bc6924ac9888e0fdc2b9856f0f921f5c3a381ff159221dc2ad8cae95930fdc2a084470f921d1c0fe84f707621c9c39087230aba01dc707855b0ade347c5648cb491d715cc2b78b9303fa07fc11984fb01121f5c2218caf19722e1c5e7814f0a2223aa5c9c15b0e8e1f243e587fd09f6559468f45419152156c2a088a907ee111c69e8d2900ee1d1c10081fd0ae615bc2b58571192231ec39080891a861d841ea87d3065a2e4a2a0c8a90aba383c2b785409a870ed4b12844310ee122c24883d507e600942dd4d3d91521574707856f10061502694c3f71c1e15bc22381ff02b61d1c3fe8d258ab6150268fc5730ade0f3c6574cb587e616ea1fbccb50ade15b41fb8c9a92a7254c71e84a91af9254e24e895290cb1254745849d0942219267dc43d087e1f5c676c20d09f932fe103854487ef32d41fb856d0aaa329a4a9c4a11add250e2b8856d0aaa33321fbccb50ae215b464983f719f6111c03b8cb519da15b44a183b1197e2a744a94cbf888e0fdc6768cfb128613a41d88ce7197e32d403b81eb0ada1f4c0d48a9d178e310c6dd86e116fe0b7c0a7932a99f7111c03b83f7196a33b42b683b519ea138c242843d153a36ea67ac5710ada324a676c5730ada32d463e4ce7835e4a2a65fccb50ade15b464d854f196a15b46444cbb8ae215b42b7854f198d32d62a48cb4996f21bcb094cb58162383c28d851f0aba15bc2a48540879f15cc2b783ce996315bc63d4953887a21dc27183d5040e1ddc2a24943aa2e10f247ac56f0a92321a3bbc7770ef616ea478c67910ed23ae3e081eb03ea1edc88848d781e6110a432ce45226636021fbc56f0ae20fdc64885730ae215b42a483f119690fde1fb8e0f0ade235c28d886491af0fdc454c56f0ada326a432c51f0aba15066438ca10dd6327a1fbc3f7000601dc707854110c91d66412847321f2059c27e81390be622a22a0c5410a760ecc2b9856b0ada10242a4855507e2153c55d8cb1197e12a424e86eb1d163a346768d7d197a11cc3c487591c5644b417e88a98dc216ea432c5410a760fdc1d9800300ee383c2b9856b0ada100c20485490aaa0fc42a78e4519ce38f47238abb196232fc250878908e61bac6b78e25197a0bf43ac86e1225a16ea412c013004a059a007c00f2b0911ce2f887230b750fde1fb84728a2f1fec35a44739c1e15cc2b7856d07e632dc28d851f0aba32bc1e7ccb90dd632ea130c6911049000e1e78e0f000609846f643cf879e000c03b84bf078e107420184730d22209415c8d9a88e733d44328d28879f383c2e080030d2237f42b9856d08a223b44a1873511e624fc305859504c22094478890f0ca61e241e7841d0806366c15c8d46879f145c2538d6f06023892130c6910b8204cc412826111d623b440888c9274244941dc918312a2127401c88a9081623d2001ce0f0b8233ec0018e4704c23a5c23984a9093a360c74688d709c6396c9d08811079e231c73883bd0072254a46bc13b092a15c42b6848d0a92324a239c5c11c8e098474b85710ada0ee4463881111ee4e842398e5b1d1a138c058854909563302001c42100050f3e2b9856f079d000e69e8cfb1c1e17042b9856f0812347c6f68d251a864e8446b881111c2231c1de800300720fa46a34d259c1e170424e8d4d095213fc2b9856d0792138c692868908a223b446483bd12a200e44544d259c1e170424e8d4d0952125403b8df3121a34946d5813b0b5e12342aa86629a9b35344868e669a3f33ec6f684091a7a383c2e083b9118e204447b93a108e6350c69b8571121a399c2558d1e9a87350c4868e4a9a7b37f467d8e0f0b8209846f64d1f89c6321268ac04921f933ee20d8e0a91df23bc46b495387c6599a486c039015223741de48a99a9a36ac6a18cf50b5222a247acd471cce3e346bb48a9a73e3542432c6910ae615b422888f510de4ee2412c5730ada0f9c228851591da237a03bc077104a1452429c7210ec120962eb85db10a6111c09b86911049214e2ed8e0a904b15bc2b68ca31037152464e464b8032059a28bc5710ada501228ac0770a2a175c6d485db0a2d17b62b7856d0aae157c64d45179aaa0ae474f4515883a01de03b8dec8267)) (q (ReplayFast.packedGroup 6 0x168fe80049963257c7e282b51e7932be3959500975f12d45d74c6d8c3255aa626c5a90b42187a5eec273220a019c16c4bcfa79621b25d7c6d30a7612425d0c0e10ae622f44608849106607e40c581b5020d2e760cd836303812e6633c83d708852e5614f80f727752e4e266800e972315e49694b6b8b5216843124b5581e208bc06a9364969703c4696880708d6108435a4ad38086596a564c7ed117a22fc4b289372a9a1cfa548c38702da20e24efc7eb033a355a19dc7b9067525ee32781e492c7592c89b49538b864f3a4a1d313220a1ada489c29f0166562a481c7f32a96113c91748f58fe6552c22792c883230644475c22525e5237e0989652831b05b4112818c91530ef444cd303019521962d685a50c3d216632792a0901717242e185cd21ad20162e192228ffb169c2cf86208a83150485047c18b56168c31047b78b5a1694310477b8b4e167c30f42dd84920b723bbc391100e19ec3f047598fa60d423a7cf1520463f5c1558f488e73200435a47378ea6491a388c2150aea080c2bd812117d91b46121809d101d1a0e2bc857b03d5151654893e4897b173c25e8ebc8a8342fc24e90b888f31b0423c44379e4a03f4b2543f784422d521f3d54b229e57ea1ccc913120509861c886830fc107c68ec86b6816308848af40038ae602c40018cb08163152405841eb8be60f62099d3150f1902c6b2c80038006111c1fb85d90baa04dc1f383f104c20fdc21b8447016215b465180030bb217741f386e30f7a07c40f587b70f3e0e640998ca70aae108c74b878b1c8e2f1c05e8979094a215c0de43f781620f9c1fb80030f3e153c3a88712890b20043fd871284c310dc1f380b10f961f1c00184470e9e0fc4260843d04c2138c29344378a920f9e2b7856d193602c4403856f193a02c4405848500061b8c3e0856f0f6e0f9c27f873b12d6230c62e81eb0f6e0e721f3c0b1101612141fb80030ade31742a085dd0bb210dc1f38711190d10de00186e30f8207ac3db8691086d150605887fd090a1cbc1fb80030ab61c4a242c8a90162200c2b78c9e87ef02c42b783f7090a200c64f80b1090a000c2a083f7101613fc2b78c5d0f821edc371873b12d6230c0f5839c8a8302c424287fd100e200c1fb85a10b52187c2ad80030dc61f043de856f0f6e321c64f8c9d19422df4288873b1d2a258c34895c8890b0fdc454447b880e578a1fbc0030da602c43e587c7088e0fc4130c43d0a8221da119cced088502c61308233016215b41ccc54f1911098645482338ab602c447a41f5a39248aa058c0b103ea15c42b6847b199a15bc66382330e5e125400186e30f821ef40f587b707ee19249e4878b0d761b44369897712e22594455839917ba0fc420d84210a8a339c1038c4d21e20d8c5d788591696332413084a5093e1cdc733860712190e662b7856d0ae20e621fbc1f50ae215b423d8ccd0ade331c24a80030dc61ef40f881eb088e12142ee85d5229a33241f8855708462f7405e873906ae0d8c62681af19ce123c1fb4739a62a4672242c2330e5e1254001847b03ea15c42b68ccd0ade331c37187bd03e207ac3db87130da60fc42ab8ce717ba31341b18485172111ee2b7856d0ae207d42aa8cc6887706bc1fbc77f06a10e662ab8cc6846707d40588b99000615c42b686e30f7a07ac3db87070656333463682330f1a25ec4618398846715c42b68367199902c62a480b103eb15bc223823303fe0fdc0fa88a90e8e147c64f41f587ee15bc2b68c9b046607fc223874709fe1cbc1fb81f4886f0e749f087388267000c2ea85dd0d2204cc72243f7886e0fc411985550a92084c2b580032bd612541fb8b630e2614b42ee85d90baa39040998e9687ef10dc22383f1087a08cc2aa82130ad6000caf587bd03e207ac3db856d0e42450c3f0877b07aa0ec42a486e30aae1ddc1fb443784660834001856d0fae1a0433e843b09f613f41da86d3086e147c54e83f6886f1f5c119820d087613f400186d30cf212542b693c90a92155c2aa8ca3194e2f1c327836b060638c2119c47b088e1d6423d87d30466201443284e3086e339c0d4855511311dde57989df141a1ddc53648998ada1edc0f581f10f7a000c3718ca716fe2f1c3bb8c4290cb111c5ca48058a9211ea3bbc363090b4c2c92f447b846622a428f84ff03eb15bc0fa8b7c879f175438941f58ade327c00186e30f8207ac0fa87b7079d0fe634083d508850fde38485ba879f542c0a7855f178909862b785711c6a38f469f813108f622640544233800615bc2b68447046609843eb83cf0da613e40fe874719350f3e3eb952d0cfa125400194f5086e0f3c2ee90fd002607a21e7c679000615bc2428dbb0bb217541f38133079e3272130c233092a000c2b7856b0ada111c43b844304c20f541fc83f70c9212143bb85d50d5e326cae2855d088e163c24a856f16fa31745e28c9d1942053c34895791b02327c8e28b868eef0ecc65a44858ade2a5a1fcc3b30bba43f40098cb487ef10241f3c4951c8e3a5c25284971b0647147464233888e08cc3ac4261abd61b4c367820f09f108ce11983f104c10f3e3488e448467000c22383cf0da61f5ca96867d0d0208cc2dd4261800617742ea83f7026638d41308e44826704cc1f38e6f1b361a44b08413391a6231c46f88ed02664f946d443f78006176470543cf8fae) (q (ReplayFast.packedGroup 6 0x5bc9c080730a5616e20cfc2270fd22bdc2c1892112ca067c6d086c4833f089c3f4856d15ee0e94451819f04ba1b140b687192212518496b818f0e76091409585c104fa17a4029802f224220ec438812510c2160c6828553123a19b461146c58aca27d212ec6c50dca1cea0cfc8a315ee089c0cf818f02da293a0cfcaf7044e1fa42b68495005e160c48e892904ba04a40ac883b024a067c54c81a1149e154e38c91091a3e1cea0cfc3a507660ed4673855313f2262c4fa819f28a64b5a12ec911005e125457b83b3076a486c54c8ce70aa627e474689f518461cfc8848a9125ae0b142f1812b00a209f412e8159107e21d24e6c3b1076a05bc0b689cc9e1f2bdca7b4a3787620ed451b8de714813a361d883b50e2e1c647464e9f95ee580a74bcad11bce295274ad5c9123d2bee8c68a7a95ef2bdc54a8afb0a12274a222c0f308893a1e3f5955c95f72bec5504a4587060e240d48a4493c70ec41d984470892113c4f14e6f95be339c5374d978fea1a725a5c6670cd22af47338a4495f72bec2ad89d30a0a2a4a57dca9515ef13fc7378af713a62a842898aac95ef156c54984ff1cde274c2888aac95af0cac53d4ac19cce28fa533d3a324d5297656b81a5136928d62af89c2946719a45604a2d84f23b3a0dfc21f033a06fa513c0c71aad082e10587e0944b0ae47e54a138ba2539229bc427272223749fb43ef834e0d32051c0a30a6d002e00588e307dd27be3f48eb093cf1fa48af49e3951e56c44d645b99f820ebc82a85d11dba0ec42dc827720c201541da907b065a0c841949135252e2ab45278a7b13a6127424f87f1045255622dcc01d0b4616ac5118fc10b7209fc7fc908304e60c8c8ee425f8bd6097a4f0c7d10f5d27365308de715b5271632490e6906b116c1d883b31cb11f0622e95b08a6719ec5a542d3815a49520d4c1a9062229ea0d4ca7b05a606a43e043cb81b2503a0d4c1a9259e27fa0d4c30b139a26b473389c5044606a45018a1b14261f9c19489ef00fa20d41958a16835326b41bc832b02da088c1c3830b1cce00742d583b107660ed48c991f115e20ca43e487c70f9609cc0d48d9705b613f406d8e9f0ada3a542c2891d124623944138831079628cc9bd8af6879727845128a27145228d493385330795278611192ea938b26b473389c306560de44ea89e313ce199c8c989e1065228b44e249cd94ba46344e689c294bb0dec3ff801d0b560e8c19481ff2c5527364d68e67139928763f68834939b0dec3ff83a3065229723e0c2d314f626b44e68a1d063e1f0250ec31f1439297611182310472280c4f78a0f1426038403e8e95242128761118e6713ea2944530823106560de452e87e50652287403e8835259a296a41ac0e1089a199c3048834939b27344e44a2d8c12461a4e6c31f14f51f068c689f485a729ec16987c12a4e26b47338aa1151e0874559836b018e112c8cd891f10a22e74675895e92f7277467389cc92bf0ecc1da8a6719ce2a623e0c9ad0366008c00a80d91cce168c2d8866300460ecc1da8cb1281e0a9467387c106da464a3e0c0c7075e0ecc21184470f8249445718afb1d2e33aa3e0caed15ea2b7c3f3897a85a706cc53d89ad004600542ae80d9018e0ca48e182d313c228b403e8eaa85a7399c4d681b305a63a54011801501b20ca43ff821d003a16ac8e1837b06560c7c1d18e870f8209cc0ff895f05b63b14332923114653ab6787827f1e313a1e06392511d5a278c03e8a32997f488467542d386521ffc01185b107660ed474383a306e21e6c15282d3197e48b2743c67b072207fc1018e8722161f8418d91c69e9329646f38ad49e2b193c5d449a39346379c4da4ea98c124dfa578cea915e21fcc57b4ea98fda1fbc5764e9f945a2bc457689e115aa1824b1b4e97843a21544288831123e466c9718abc9d2b112c2278ac09d1b27d46f38a069d173ab47548ea49d0f008c2d887d30eea0a9416c42d3804e007401185b10b56586c15281b104e648b40ff8215041a0c6c1694e718cce57c2737c7212a5939ae390851f2a59399e34283b1076603f42224e5b85222d1272cc6790879394e1d883b30cca199c2228ab4968b2d1494792ca9c970ec41da816d02de294a722c0fd220d294e5298de7158d390611395d1272a442271ed0f3263938d609593969c6353a45b74e2f886e0b62715c35d2bad387e98e8dcd05b51e863d087970fc1387622e8e05881221da6fec45d2c95150e2a181b09be7580422a4ddfac4a12426eec2e9063937562248bf89b73088490a4dab8bf61c849ce4da98cf248ea0adc23702b5369631c863b0fc13686289816d2701366e055951c9a4b34941d14d9783fa083496183a299db19ec67646e18f8e1b826c0c53b0ad135f631c863d24a935ce37091c89ad7129494b4d638da612426aac7212b4d0fee07b83fa8e0b40047f28fd70b7e3f5237ec6fd0e0a16ea6a8c2370241353624084d29a8f1ffc9f94d4385460a7c69fc64306a134f639084f89a5320040f84cc98c7a3322692c1ff05b5347e36182e699eb170c2f4930099db1fec35b4ccd8f921f5c35b4cc9a8ee0a8405982da87f70fec43b4b8b88962e2a660d07920e6128c8284cbb81e20b6a231c0f30cf2118c43b4cb9819e554265ac63d1ae9239e115950489bf1fec8fd44318e2e142c0b7844d0cce038421888e709bd) (ReplayFast.packedGroup 6 0x15fc56a46e5888e067c1d883b3076a2ae42af866d106a33ec56f89b90aff113c80c45538b6a168c0cf8713155a0ebc1da855309c242ba2a9c3af0b6a168c0cf87130aa60ecc22383b1214602c4556857187320e961d883b3076a135467d83a5158a280cab989d48aa7149c22385b50b46067c38980b1155a009c00a83b107660ed437584a114ee339c574847115b633ec5628167134d149e2da85a3033e1c4c1d9853920dd10b60018447155a067c1d883b3076a149c6f38cfb0ae21f942a986c515be10b455e4553955a1f942a989c914aa089cadc921312fd154e55687e5000602c438c857f13aa154c216c42d243256e22bfc7192a8115c657b8af513d629843f782272ab114e655684e18dd62aca1ccca9508e2257a1aec7ef0afd0a9e57b83b32186162486341e78e321cea058c0b10abe271c4ff40b183ce271c55689d7141e067c502835d0352008c19985b1054e1bac2da85a301621c4c01383af002a0ed41cc9027204a127c0b38f668733271c55689d7141e067c502835d03520a444f841e7833e2a4c2ab81e7155a275c3758aa107324a14372439989c215b43f28769070a2bdc1cc892c89c30d740d487e515ee0ec41d983b509c214e467d84470afe0e64490453993f228cc51e44e186ba29ec118876909c20d5c96644e18dd61f9457b83e78f1a25dc1ccc9652a710d763b4822d1c55079e1ae8aad15ee079c1f38ad50d8a2b7c52c8171073225ba1f3c9d7155a079c37585b50b4616c42d58987250a27620f3c571155a275c3f28769070a067c57b81e686bb2ab44eb87e50ed20e140cf8af707620ed46f3857113ba079e1f38acd15962b1c0d089b3156a079c460892f0ce228fc0d4835d2681079e4928909116e160c2bf853903ce109c27049b395ee399c3368835147e26cc567954b0cd246aa4eec3b1076a379c2b88aad13ae1f943b485b50b46067c0588713070a0ecc37589dd15aa1b1456f896f08e222dc86290bb125e10bc5a58abd106a2bb24eec9d7155a1bac1d883b51bce0c2c3f28769130e2b440d083612bae1e341168971035222ac94e8a36930f2ab44c389d7155a1bac94289dc93af02c455949c781622acc4e3819f13ae271c1f38363155a1f943b4819b06660e140cf80230b620a945038a3f1cce06a455a92b7144e15cc45c89b3125603c4729924d159d281e725821b03362284459885726e6576455a866d1365271e0d985b50b46067c0588713004e0ebc00a83b502ce3b9a058c555016126c622c8a8e93330894afd40b18aba02c21f3caad033e0ec41da8a1681632ab41f3899915be1fbc57b83af0766197c41a8ab9136226e4adf8567017a282c0cd835f016126c657b955f123a24a48b288c32b5606a4ad18a4293330f9c4cc8aa0933f067c5494999833e2a4c2b389ff15ee266485581a893332bdc5568987106a197c19980230b620a9c74f8999215629ea4ccc221155a1fbc0d0876d0ade0e144cf944f1331267e57b8aad12f624a411081a10ade267c51e8a3701c22a444e3499f955a1fbc1c2819f15ee0ec41da80df1d6205a44cf83a50ce251c438a84fd0a4d267e57b897b125208843f781a10ade0e1438c8a9128e219c44ea49999362267c12e80eb0ce252c44cc43e795522bc457b83e715be281c55c8e670cda290c41d89b8940f15b41c28af707620ed42248a07141608840cd91d5125228a40d48a4301d627748d28a911d2d28a657b90aa940f112457d8af72b9624a4461822d2b050f9e1f38aa082e311c40b843e795e22bdc1f389ad0cda281c3338669147a51bc0d44a07833e281c5494a178e2e1c645294a0795e20f9c4d68a0708921db42b78385155a2bdc1d883b5130e15fc48e892b0e32293c6f38a94940f19b41c28aad033e2bdc55a8987074a1c64a38856714050f9e0d0876d0ade0e14556819f15ee08ac227954b123a0f9c38b8cb3140d0f9e1f38aac940f24ac333866915822ad21f3caf72a9624742b78a0707ce1c6449586670cd22adc7338a4087cf2bdc11583e7107606a451b4a0795ee552c494891d04560ec41da8a07145224ac38a84fd02d220e406f80e1142d28a63338669142f0e947338a36940f2bdcaa5891d04561c64495866914760f9c0d449f98cce19c4523469b889e1a6a4d3c427134d270e7c7849d1f05269e1d783b11f1612747c049a389b6572a4c5c9ad0896113c5478835155125ee3f791d491eb02442dc4875865229ea0cfc563033d21c61b783ee907708ac47a47c187660ed44958c230ece39ba372c5b50b4616c42d583b1076a1c5c38c89d91bce2722362c3b1076a1c5c38c8f488ae315c42b78ad0833f067c2ad8aa08cdb0ec41d987c08aa70ecc1da897a88d7201c23586b4833f274c559819f0aa63c3c53d854f15ca2bdc3f482210b0624844b288a310920c7c52a92d71b42518413e83291451154e57b87e90442160c49488c30aa64adc53d4553833a2bdc3f482210b06247c428855306ae0db4aec87e915ee08842c1891f126a1d9c3c78649033a457c05e891d11560ebc1d9935905664aac4d395bf14e5154e1c981a9033a1d9c57b87e90442160c48f8935004616c41b582a322be1e3c159900e874b0ec41da8a511bce2ada12ec3b1076a268a0cfc19f0aca270a0cfc19f0aca285a0cfc22715661fa457b920515660ec41da819f1bce15942be8af7140e)))) (q (q (ReplayFast.packedGroup 6 0xd441a68643291110b61119261020d008e11684490cce008a1f3c5d10b863f0a1dac27b26410ece3eb87cb0ec10ec638f8600875f1fac94f839686bb00543bc877d2c9906a633c8154831b088410f821d164105c612582490efe0d5203cc21f043a26a2013c17d0e56534489b40238fea491200ec2652b59005600a802303522b5a00ac07902e2008c00e83af0b560ed45118aa10a422a4c1ae801504fa09fc3ab832304e63e7c7d1849d1f4d00564e9801500f2007404a8171004e008c57b83af076a1d5c19583231d6a29ec527814903190d760b880230a422a4c00a8079003a02542d185ab004e1a2431183af076a0d7477a8eed0eae127477e435d86ba01e451189d3002a007404a85a30b56009c344862309c2008c2d58ec522f636f21aec58902e106a601389e3076505c60b8827715ee16e4145835c82e32bdc2dc801d002a0252013c02700f30cb401140279552009c5118079003a145c2d5827302e2008c1d88a4f135a30d48f48a8f147603ac33882550596223c8b288a311722cec4938a951cd62a820b8c01d0b5609cc00a81a9149e28ec12a80951d85009e28b8a4f00f2145c57b8015003a040404985b900461d5c56b8af7002a007408080930b72008c01383af076a0f9c1148aa11cd614844e98a95152630ac0c9871b1d6a21140b389010a9a05c454c43b395ee10ba03cc42d15ee01cc2dc801d0a2e16ac139802307621d7c5548a2313a6293c8f48079147609547f98517149e2aa48f48a3b04aa0ec461a8a8f076611a429c90090b86149a29cc3af0766400c21390048a4f0954011872f0bce182c49c92291022223ca5283d28a2f0c8c01144e1935a01f45114471917e0e52217c7f7134510b64d68a2300fa274a1f3c9ad04522bdc4c587f70b0e0f9c4918a8f1062399c48b8a3a87cf038422591e52abd0e96063839985223c821aec0230e5e2bdc1d783b1264d0a9e46991f684bb0e0c0ce92e8833f08bc90540b181be49e4aec402386ba0a9c05889ff033e2aa432f8022833f0974550866d151e11243338af7155a0974550897b1252230c75492ed10ea288a011c25d033e008c2d88469073219ec29682a31d3d0e6628b80b086bb159c05842a784ba067c57b801d002a14b447a425d8aba02c65598aad15ee16d42d1819f0e2609744cf86eb01620a9c8668027075e00541da8415085902c6153899f155a1bac3f2835d074a15cc12e85b50b46067c38980b107620ecc1da8a6f148a1b146738adf2b72149c4b887c1085e430c20a90c8854f0e642708af70b6a168c0cf871304ba267c55686eb07ce150415383a50a7210bc3f2857307620ed43c6897112561c642388de7149d11c657b801d002a15c423885b908ce02422a0ce9b0b123a0a29ccaf7075e0ec41da85410b1242da1f3c99f155a1bac3f2835d01622bdc1d983b514de1b146738adf0ece0f9a1ccc35d154216d42d1819f0e26267c55686eb0aa60e6400e85ab0a7206a413a85b50b46067c389825d054e18bc4cf80b1075e0ec41da8589215242dc8659171201a127c12085eb1f1e0be49d890908a730e641b48589155a267c37587e504ba16d42d1819f0e262bdc1d783b52152432c51a849f044a55642af89f487330ec41da8de70a7216241cc4571833e14a229cc3b1076a379c0cf85228a4f42dc20a90c086bb2acc1ae84e18ece02c44af435d955a2bdc559825d06ba1fbc27083b1076a149c6f3891f126a15f42da85a3033e1c4c3c6878b0a46154a293caf7155a09744cf8ab306ba24844b280b10a72149c524453995ee2ab412e899f15660d7449089650a4e0ed41d98ce714aa16d42d1819f0e26138455687ef15662bdc12e835d123e24d4adc87670f1a154c2be852c89c32ab4270899e874b267c55684e1074a2a8412e80b1155a2bdc3f78ab30a720d7448f89352b72257a29cc0b112be2bdc556825d06ba247c49a87ef074a16d42d1819f0e261d9c3c685390aa72bdc15b8fe28a73067c29645278e3254e21d2c9b1133e2ab41cc855f07490e664cf825d0b6a168c0cf871301622ab41da8ab307321bac8654471933e09740588aad033e009c00a83b3076a11c43758a7715b627ac673855f15d2059c3438a1a88e3267c12e85b50b46067c3898027075e00541da842da152432c24f89c30abe059a12ec19f1526111c2da85a3033e1c4c0588aad0a4e154c12e8539085a11c4213857088e3127c0cf8027002a0ec40b38f8a885b2ab455987e5076214e42da85a3033e1c4c1da90bb0a4e109c748825d088e02c41d983a512be2a3c4ff8a95087a1c5c332923684bb154c556855f04ba1bac2548af513d62bdc11389cd240e25fa12ec5b50b46067c389825d02920ed41d78ee684bb0ec42da85a3033e1c4c1da825d21763a4457b90cf0aae157c22383af07663e5c0ee84230c9210b212ec5570abe154c29385b50b46067c3898aad093e097437284710afd09762af8447075e0ec41d984271cbe3e2c0ee81df0846425c324825d15d22b7c225844913722b8c0d2836714f50976214853108e22acc0018af707620ed43f295b912f225c4492892b0e321b14225844923ce097453d81a514ba379c52d45538aa6155c55684e10b6a168c0cf8713075e0ed485785530766111c1d890a30dca11c42af857f8afe20d4547457f833e2a3c22383b107660ed43368cfb136a) (ReplayFast.packedGroup 6 0x174c331406d80da372a52ac0c71811294e1b681a4817302e432282a294a303ec0144a4f86ca3bca525c22b2bad29260689422948f0354a114a45833a486ca6f92b694873c94220964a80030004004815690b7216c1e84a418b5a16943124a3f8ee61eba309c09306ae27f46ab8a788c23173488e425fa936097a2c8c6130b22184251ec02f27d517de2fb9534802b005469446fd802a1bf251dc015263d28e600a8c6c946f00545694473802a11ca0f8c01503e128d600a94dc9467005496a4a2b802a5042514c0152ad5288e00a91ec943f0054b264a1b802a539a50bc0152c65283e00a94ce834700540d14a0b802a36ea503c0151cad281600a8e22940700545a849ff802a45224fcc015234527d600a90f493e7005497d49f1802a47624c2c015130927b600a917e8edf00543b74179802a05e24f5c01521f1279e00a90ec8053005401445bb802a16ea19dc8bd1172228c455833a93cb1b6c29e849293c70c047aa49df848e3b1413b8c1693bb406c13d8fea93272a34a0b8a9c932304ac3618f1e931b26344c886e51325276611293d491eb23d421149d78fa61ada105c2dd14f22a748e78a96841308241054971844225c24eac22113cd06be1b081ae8a9b0d9c2a6401d811600724e9c6691b2d14de2e4853693a303cc70e49cd80720eea03bc5a900ed257e2ea93488e3b1c744af492d88fe24b24e4c51d1aa9271e6658d8c938703ec5cc48058ba220124e0c809226126e611495fa8eef15d43bb49b58a3e2e1a4d9c7f718e519f6057932e87f719f41fd49b1800635e24d6c0031bf1269e0018e389347000c73e499f8006375a4cec0031b3d262e0018e7e930f000c731497f800639d24bdc0031c9d25e60018e7880af15bc02b4977870e52c24b8c7e925f125be10d925e92bf16a4a98492d8b525512493c27f2b81245e10d95d092031fc4a3048f58aae0ff2445c2490b691e3618180928b6b16d480b471b9f521e347f5469b81e621da163cf2105523c42049c2c70ace024a163c2c70aba024a2d1d34122ce0b2a1a7ca63033627ea163c2c70496092404991df05ba0a44536824b0492024c8ef82dd052227dc14982950042004c1a7836505520abc531936901b23c421a7c2491776092c04991df0b463ed4206841f0cbe106481f903b14e241042248544858f092c124809323be0b1c1a788f514c50d3e12582490126477c0108013069e036439d8f20858f0924163835f201d0d3e8c58092858f1a6c16e871b142219a41a7835913f60cac194831f138228544f689f304aa05b438c82c68e37092c124809323be069438d89fa8d37092404982dd0042004c06c8f13120228344cd869b1422222c32f82491e523ec2445c0930492197c7a2469b8cd21fcc8c8888b0d3524061af85a291eb092c124809323be1c6e38d900e87df0a44532434f8492403a1a6ca831352112c53e4093812610841a640938b462abc049824b04920d9c1b5834f07de27ea447c7630ece1da4abe48718fd649ac95b899a908b0c845254835800638a23c6c279011e3b22343d0fb0b0919b610f92a4812716942d98093034a198c1a6c2491775024e19485a50b66092404986631775024e04989ab144201f44e84093955e004c00d809304960084124866d0d0e0364745873b069a07ec966473b93ee031c4d246878496092443880130036024c532866d85ba09241b082911d9516de2d285ad0c450f2e13c8ed085bb28e4123824928a20b7219cc5b7049616942d982470b5a32bc19189e4866b0084124801307950b7651c86870cda0b7441a846c85bb28e419c82dd0f661cec422844b106a26f216ec3390f1a28e416e824b048e09243d98be3222a0b544ce86650fa626f410383550652269412489a9045a0d6480b8fbd055a496216ec2dd02021e3451c824704922f8c88a82d50f9607fc19a8a1f0746169401085b30492004ca6c837b10eb0364331940e866b0b741948a7885bb0ce40808a390d0e21d43c582dd049609248188335202d21d641a8aa485bb28e419c82dd0496091c1248be3222a0b543e9958114e1211634382470492445455f42dd9de61a1c1ab82dd14d2092442292e105620adc7d7484584920abc15a8fae867319b451c868715761e34515883515d6199c2b9824b048e09243d98be305aa26ec39d87d70fa6036c103933306aa295c536833906522a0a19cc3870496091c12487f5045240c480b8ff7066e0c3e19c830d061e465241ac247049244523c6ca39048e092488a878c8f831facad9478d94721a1c3d9878d0f821cec4de844b157d1f062d285ad04ee091c311923e8f1b28e43d982770cda091c124801315d61cec90091588e7719b451c86870f1a1cec4dd478d8cda28e4343844f089a2aea3c5d2871de61cee22489ae8d8b004c01080d9135627f451080c70d891c6e1ac836513ed1c5e6578528869f2a241b08a6285bb092c124834d069e081c3e982dc8dcb0dac4ef46c5848e3ab47538ea48d0f03f434282dc8cdb157c51c87b3048e092488a80210026157406c8249281e16e62d285b30cc516d679a82ab1f7916c633384492bed16ae0c493208b4709249a7433b86760c4a0d7c7e71e2905c60d781708aff092c124837523bd15c6113850f0b0d154e30480228a9b1fac1cb454182922db229cc5d11f99149e2fa82892379145e271930489c3)) (q (ReplayFast.packedGroup 6 0x26dc5108321134206ec0f9833b05c2038c073829113120d34212823d0492032400583f1202906ee0d08093041626fc1bd837f133615fc4d2819b05ba0a444d4821f14420d5c1c4837706420e544cb89a1117205b48b281f90f860b220d0c2dd1442024c1ab8021002606841bd857f06fe036418681bb13ee0cd493588b911564d342aa8a08866b024c1bf87f1065a28520ddca21012606841bd857f06fe008400980d9061a0df41cc8335118206ec0ce855514d506ee06382dd01be024c1ab838910ae20cc0dd8973262e000c0fc818113950e66063809303420dfc010801301b20b741248398861b0df416e80df0712092c1238249069e27ec53180c705220ddc6988f231e3607e4186884486fb08a410e89fa8343082c04981a1045208745448379143106861058093034229d40b8837306da2b9c50c819d018e2a24049835725ce0cd60498357072906861058a21069a0cd40cd81a11432155c573433585ba0a4406f809306ae09241bb83350ada1ef44cf8af32622117c57c433585ba0e240fc83350642297a1bbc2dd0522024c1ab889311660b243dd929c866b05b44f4420b93562884194833506ee0df42ab809306e6082c532437d86ee27f40498783070205c4063837d15062a043f4819d0c250df606381710ed90dde1be834d0042004c2af80d90a92157c33c809306ae006c2d6854b111e27ec540821d018e0674aec884f122225241f18377150e1f942ad81330dd629fa2a5c0930f060e041ab824b049208a43f5839b117624d42a58a09144e15640cb86c58ec60d522acc9c50f1d152e114809306ae4a8412489c4866b1e0c04985a50b660924331940f03c20cd21bec447069a024c1ab845b08b20df44de89bb1de61d321bec7830d8a08ac114821d0a960df42ac46c585ba037c3c1809306ae16942d982490d8a2bac3f486630f1628441bc8a85105a333a3c5c0c726711b162d285b30f06198c3f382dd0492193c41692ba8ab308ac2af8a828a9708ac10e8a0c86fb21d45754377900621dc21e81ff0e8e147c1ef434d8ab2024c1a6857f06fe2a345328a7913560ddc225822901260d5c16e837d05221ec4965888d115a4a749a6819b1412152c506434d8ab226ac1bb80930d8a0dcc1a68ac30896157c579434d951a157c1bb89ab08960d3453682290fd60df2362c9fd155e26ac2ac809306ae1b140b8878b118221c42ac8a788f170874049835710ae1e2c54080c7249d1e2e063876d8dca2a5a362c38101251566194809306f20cac362437d81260d5c16e829126860e6a1bbc37d0ab20ddc11582dd0fe64b242c2437d8eda024c4df837d06f626a23b6c55906ee024c1ab876d0f161d3616e89a90e9a266c8cd8923126e25f23b6c55906ee0b74334822b07df193c918437d8ab20ddc04983570f150dde1be837705ba1db406f85590d12024c1ab85a50b660924331940f017a303c53c437d86ee0fbc2ac837d10eb024c16e8af3141a0dbc52c437d86ee15642af86890b4a00842d98249002621d21bbc3ef01260ddc1be89fc86ef1db41f789fd0f060b7406f85590cd2024c1ab824906ee4f6c6078649105b02f4a07476d87de266c2af89ba8e9b024c16e836f14b50fbe2ac874d07de26bc4dd89a503360b74049835724720a444df92cb111a22b419e876d0a9626da1f7c5590e9a087416e80df018e0424415916523220fbc16e425f82da05bc12f474d8ab21d3441682dd01be024c1ab80c7181e15fc1b68a88905b06cc049835705ba00841248013137e0dc406c89a9138a49fa3a6c1710ab21d3416e85590cd2037c8c4474d8fce024c1ab82dd136e1d9c327894d12f915662ac874d14d22974450882d13fa08ac049835705ba224406392b51062248c45f919b26822a2453187752af920b616e809306ae29b450680c702e2087495a8add105a067497748a18ab21d345348a5d01260b744508a6d141a031c0b88371043a4ad456e8af3105a28060ce88512bb122860108a69002603642ac874d01260d5c124822b114227dc0b88371141228644e29382914308ac04982dd1122031c95a88311246466c450837b14e92286049817106e22b9a448c22b01260d5c16e80c7197e4ad22acc74d14ba024c4dd89a506da024c1ab85588e9b0084534801301b2297416e8a61140229bc3a68a0d05222244450474d85ba0a4416e92cb0e9a224a530ca6914ba024c1ab82dd133626bc4dd822103360a449658893111a2494456929d0f621612500ca6914ba0b745008abb141a0a4410e80c725964a3c95a4a0185ba037c0108a6900260364049835714c229c45008a7d0fee2952538c09306ae0b741488b452596031c8b2925313f5298604982dd06f629bc5308a1894df0b7412483a5140129a6049837914d11d36492874c94d3297453445599de626a21bbc09306ae0b7453e8a8906ee298c14892cb111a1564456934b150129a654e8a7901260d5c7794a61818e396a52ec55f14ba298457c89bd1422087416e809306ae29a4570817114e21da40cd80c7253a541c95a4a69937a284416e80df01260d5c0ce876714d22a143f58a5494d3024c1ab82dd06da29c4063929d22aa22ca530ca5d137a157c508821d157e024c16e80c7256a20ac8b292cb05220dd45384a5d8abe008400980d908ca222a362d4db14821b1252dd2391349296691c8a6c94af) (q (ReplayFast.packedGroup 6 0x25d462d430d9bde106c6f7840f0fba1f3435a8def061a10742078710861b37bc201857f081e12e47428e811cca39ec2e3862f09320c3473b457f9bde15d42bc84bf0a49126625c8def081e3a14360841d1a96080ca258e5109ae12644228e0719aa13346bd812d006a15fc23b484589fe37bc20784b91d0a1f342bc87d90c061cd43b08c96861b103c101944b1ca20ea4a3a943d28d212cc6bd830d1c3239ec66a82451c0e08448a893928f1b130c07445518aea15e41918b64899f16a42d086228973133c2ba85790972390c5b284cf060a35c43aa85508d07440c45a4551899e381c10880bf0e5e0d346ca44cf902e080a1ccc54b2c3d080e6c882031a0e51ac018872f0ebe22421bed1e11cee5204a1e8e85111e386219ac42708a9080e6ff8203066a348c1be85750af2154467e872f0eaa381c1cc8211258e00fc3418d0c866b0df419a8cf9094e236a19ac6e306fa51d468c86c109320cd4267868399fa107420d8cf705723482267ccfd1a1a00fc44543358e5e0cd21beccfd092a133c371837d1a1a00fc34194751a321b04445872f12091a0e67e84950dc60df4686803f17e6233449988c7024a234466f8cf909a611bc42286c3111e222c02b93b286fb33f42e78495099a12cc67c8d1900761b04096857f08ee135c68894910d06381c108873506fa4b1a2bfc12d0d82125447f88f71082255c2bf8156899f125469184cf099633e4686878d19fa348ca408d19025a2fcc46388d1024a21040ac94811a320c0c17d8d0b1a12267e1af899b8d9a0b9a4cbc5790aee35b24cacda328ea35824c7ce2d287a384a4c4ccef131239246c2849728ea3a4a4c4ccef094612646b894751c7d21d601892c684071f343ec887511b6080c9d7890490eb15d42bc8501ac6a14042878b7a84070854101890510ea02f44c4811b0aea263c595832d16fe01f4600498f8af225d4195898d98b614245b74989817a08542ba85790406111c082811d16562c9c2848b0090eb038c3028875131a109c4c48d41080635224c6c98d083a105c71d498d9a82103c6a54989883a102c71b40e38aea15e42bd80e290eb00cc1db89050eaa0b2639785790aee384443a86c30d820b22482c5750af22d9246dc5750af222866448c850a122de244ec105124d224e0188b5a9123381c108827f258d223e2e693c4911b195c35a488b9a1a454c69148759bde454c70848718ebe579242fd43d1ba521162bc85771a12509c68c42938526203a416c8db0dfd205e26590de8de3176437847c380c61ef6143940c8f53368c26b890485c3130417044718b8a11c23c6c78d007a00cc67c478d9ae200bc686476da882055a3b5d4271ca91d3674e80288e7717d4311471b807a0012384c03d102d1bfe26b913a8de318f43d486628cdb1d7c19846138aea15e43af852a8c0b1a0c6f845b38b9e516a2a5c6c10d86152c6d145ad8af215dc70b94271cd115fe59c86f68ab315e42bb8e21284e3a3a2a5d43d1b2511c613d929485930b246f2423d847a2f321d2c27b1b210e6670380bf06fb094ca45827d19f90dde70b8e19084e38521a7cde91a9d0d3601d8eee86771734a4a43358aea15e42a8430d8d761b0436191bb1c350b863a991be8593509c6fd4295845a496212bc50d23a9093e112889f297205b4129860329fa533211ed5b5176d082e32b865d0b7507ce32c86611451068638486ff0b7505c6792913681cf32042898b7681c731f4047cc790a122dda03cc5ef0bae564c1ee90d10c090086096849f08ed006e39a83b9119a232449988130de1002e0f980930416038c005836d1395002e00580e700f209dc1a6801b0b4a16cc1248013004202f4155940f0cc6116c44581050341008604782dd052a07cc03c8171049e08f4010408f801609dc125801b048e004c7f68fb3011e28b2010c20b03e6024c010801304ae03641b989ca84af0c04781424f841607cc04980210026272c1b980d906063cfa11ec12b00160b740498021047a091c00986c305ce227412781e101b1093e7888f1d049e095c42f41718126263c4ca817106e62632105c1f300160b7407382770126092c00d82470492004c03e808f1d923b3c75d8ec3052a093c15682ab04ae1e341808ee11d563b8c759840d13220eac76b41f3801607cc16e8249041609e4901420b85ba091c12482911fd507ce00582dd04ee006c1248013011e0a4476441bb8ed24a92073c0e300f226fc049835705ba00841248013052226940b8837306da26dc4cd80d913521d9c4e2866c81c7002c13b801b048e0924009871a80f301e4005827701260b7400d82470492004c2bf837f037627da03cc09306ae06cc1bd857f00f2038c0cd834f134a039c418847081c7002c13b82dd0036091c12480130afe038c4d281bb85221c6a071c09306f615fc0718833004206cc00980d905ba09241d280e68343023c75d40e785ba037c01081b30026036400582470e764cec4b982791e39038e049835705ba230407180df06ee0e5453140e3918222cc049835705ba26a407189a48017024c1ab82dd041606844df837b0afe0dfc4d489a51336087c0cd800b11662304071d2412539002e42b81a10126082c4df837b06fe266c2bf89a5033626a410f83570382068410589bf0afe2694049835706fe266c0cd82dd06f626a410f8395117222ac94e876b269a) (ReplayFast.packedGroup 6 0x49405182030fba085425c82d90406149c1858063048e01040578029024e04e41728de4814700046b44057861a015c2e484211b59015e2058001000a0c3402b8e071ad20844a3a8d9d0772231c466881111a624cc05183e1017e109c6d783cd000e1bdc3d4872f28b2369a051c30d000a0ee446388110816367410188b528f5015e2bd820328be102c0208001000a0c343ee80570a4e12e41858d991b3a35844ca83b9084e231c09288d311be47dc6c98d89027202bc51a40578af6080ca2f8d871b32102c002830d1b3a0ee489588b480030004a2284090816015c6f088a71ab5015e000840b081251141cc400184b204b4186849f00ae15ec101800128be00f400283a70aea15e42bb81531ce633cc730842705d60eec38488c718f631e463b8c7d151613742b180a313de320a0a9c2c9061a096424f857b04060004a2f803d0776231c40888f705c239b472686ff02a637043e18e1685c30c3401e8259025a127c1dd88c7024a1c242bd82030002517c17082eb06060bec713899f1c290bae1868259093e00f41dd88c711ee234c408800509ae109c003802085c337fc164c2e10001096602b8e11290237ea003c5990b2e001a02bc057061a173401e84a9077e233449988d110821b8c2ba8579069e1b04a2b961e80af096418685cd007a12a41df88c70592379418685cd007a12a41df88cd1266234442088c7024a0004301820300e615d42bc85770d86223c09583e512360b9cb0f86f9070e4e6410d87e500ae26049d98971198d0b2646988110af6080c000945f000a15e42bb824b05be509c2ac8e550812174c2d682c9116a0df46e2863d0a4e17d417585ba84b30c342e6803d09520efc46388d30af6080c000945f0af215dc1d283e9066a090c31882590592102ca1442c9800a111c2bc85770b5a47dc1bb84270ed5096618685cd007a12a41df88cd1266231c09288d10002180c16483a70d86223c09583e52c3e1be443083870fca096402b93b312c10cd61d2830d0b9a00f425483bf119a24cc4688841118e049419a86c3111e04ac48d82e70df2086c4a5433587d20c342e6803d09520efc465894500020b2413b837d288a16b431783350ca63abc34494d6800f0fac00383d0866b0fa41d2830d0b9a00f425483bf0f12263c19a81b303c250c4384433586fa192446488ed0c9e15ec101800128be0014223830d076e511421185ad008202646f8810106690fa618685cd007a12a41df88cd1266234442088c711ee0004301820300e61b048908ebd23c20084b0f821b0f0e26021d2c2b9056602f43248005088e0c341db8d89288a108a1bec85f1bb100061648e0700025114204840b06fa09ec1cccd891a560acc6d6437d8002102c20483e3017e0df47508d5d056613421bece07104202fc000840b081251141cc837d07d21cd474c8ddb0566354a1ccc4ff0002102c204944507320e941f4c00108120014186803d1c0e4c3c46488130b86084430586110d221b0c2ac43a58e5e46fc2558d4f1bb20acc747439980020f8c186803d1c0e4c3c466893311a2210446388f70b86080c039812d0d82448423c8ebd23c2008410d894902de1a7a02dc59907d500066fa80011c0e0b241d28ce1000a0c3401e8e07261e232447688cd1266231c46988110b86084416483e1017e20842138daf07a2152c003800900b601649c9961f0df20fa4384860913de1142000c005061a00f4703930f11a2210446388d310220844164827b07c202fc410842707a2001c004805b00b200042a283e90e12166410d819d061a00f4703930f119a24cc10180730ad638446729393106d0b261648d9086fb0c3424e85c323fe2344466884112660d3a164cfd106190016164800528d637fa1a7c30d095200f40a483b70aea15dc23791211d7a134ca3c42c985921cbc002830d040601cc2ba85790a4a1d7c24a84c31c0e35a410885c3007a0efc46488130c160cac191834f16fe317cadd87f5073a2304649816f10950d3e002820300e651bc3f98b6f24b63092164cdff000b0c341db857f0932135c002834f1bf652044c4837d007a0b2418683b72902262410185750af215dc8d0828b0c4e2dac3548493024e47442e485cd1d410df618683b71bf652044c49475082e080c3ee82150aea15e46938d85132e00e436191530e5e141c2a8828b0a4e30b4b178d6504aa0b6c60c434f8afe126426b8e7709320c34a409475287a3a1470c8d7b0d86223c285961e800b001420b834f28ea35a427f87cd0fb252043b0830d1c0e170c24c857506f90d3e002857f0932135c20b8e76800b15fc24c84d7000a35a46f494751a9d0016186857f0932135c1a788451c0e47fc46689330e220014a1e85191b5e1cd41cc451985723844186857f23fe2334499849909ae4eb470c84150ab100161868e070afe47fc466890f007a052427f87cd0fb2126426b88450ec2170c1db84d31d26368c48a87352c3e3abc15a86bf057214646dc8004908b381ca4080bf08e2368a388cd4f290250f46ae93ad1a750df68d0837c8aff15fc3888e51082e3512388d44b040515fe2bf82032896381c1f080bd069e3664238c471061915fe101857b28be394420b8d45082a3974101857b28be0ae46cc44998af215d424c8b648973018c144926c869f0c341db8989092e33bca40834e893315d42bc832b1926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c4eb929315270bdc1aa49d78f8e275a547c5570f012a362ca826c951714ac6744a89a9a24354b014a878fa20d0c18e4a598f362962541d3cd03fe2a0a542c117021e054a541d51b0b4e1142540c5c502a129fe392820294fb019c1394a7b85ee0c7253cc1a1076529de129889e94eb19ec16182dd07222004514820294e713fcace4a718c7629be3bc85ba94db2e4439385ba94d74a5c1dd8957118e3f9c7ad94151f9129a6296962694cb2ea49968c38949708ac52587b92235298e6128c6325ae2dba530cb650a564e1a52fc8072be51df63be85ba94bb127c2548f4c94b73c14786849d1e0d29663d28202943336042114a1788f2051a394c53707b91c9639487250b7509863fc82c305ba1d1413086fc942b332416b417f803e05fa4b8c65912e1284616182dd07220a944f58a08941b0d1405a947694130d140a9498d931a317a4ffc7990f46080a4fec74b0eba080a4fdcc61185e32a444f8b8093ef024c3b789aa84030804109812293eb02cc07f49f38172108a275c3db283213ac89c815293df00bca7d4159a87605624f6c0330b8646ba4f4c0d512c10d6eaed835a9397031c5db49bf82ba280a4ded42d284526ee3ba89aa89c302bc270829e936f0c2c9e049af81261fec50b86b092e325c433149ab8e0e26a63fc87ae934b17246f9895092c326844b08bb693430d9c1b28bcc83af075c0e68152933f267c1b3836517b5267e635836b1771074605781d1261123160c488c522da021a4cbcbc906ca31824cac0652c96387a4c7cba306ca0d9c5d5498988e20e9418448ef91de1152010d21d0041260e3e980930082044c0458a0f14360d42186c49f252d0746057830d03a201ac1be49818ba618f435482890aa24dbc1524971945209624b3c5e712ad243e049890e92c30dac63249578b864c024a5c5e90b8a18349f3893e923708d409049158f261e74101491380a617a4687469f8d3e592a153c03301060a9c40f490f93ea0d4a482c69f28bd09d6175827491bf02bc14f80930082022c50784e105da00a209cc13900510056234865d0cae287c00a4133833a1d9c09948db80be53e2465c38d05da02ac01448a7ac1e41da448c9eb09f922367de8f35056a4102429c2010426048205dc0bb00511f6630b820a8df31f243eb86b48db3175c429828b0db2017c207841d0fb2005c3ee86f891175814832485f8a3a13f43e487d10fae1f6c35a849290bb173c9bc485380c60a2436c484b93d613da422c0cf005120de390952e8fbb0a8c3ee9644904302b41c047e18cea22323eed345054656342d387390c451f668858b5f05b51f365fe8c010a122d3a3e1c12528f91ea658d8c3d0896310a3d0d0db07391e3e58a844b17f11e3658c844b184d1daeaea8b1c8e9b2cc4641844b194d1d0e3b981b086bb0e341ae82028e230adc384c2b51ea11bfe1c5880907c11be620d940e835706b40d580288db3011404a46d18cf2558a35cc4b92b5e477234fc40d08c5184e1ac92c089b7136ca554611a83a0512302cc03162a300446b8dd48bef472431e84228b670a640d692af05b116b62eb86248b33174ca01459580d6019c0a9457f88922c12172c4a9007645f44668933118e049409586c30af216cc9bb82e4836b09fc94b40598b9a00e436183a9025612a4892888f0aea231c466821b22a606d4092893327820b9c37c816d0ed21f943c790ef126a1b4402c885c8af71b0401045798ba247d22bbc4a9252d15d6254891b233245f22b5c5f91c5e3c922acc67908b621dc220951a8aa317d429386a713ea16ec39282028a97144494443f7816a054a1b1c76906c60fda2a2cfc7211609fc771406d822e0df2000c00100d914de00085f68a3300046cd450b80023692283c0011bbd137600087a089af000435c44d18002244a130c00104c1126600095fe892f0004b0e4493800254a2055c001015511e6000962488e30004af54451800243721f4c00127bd0f960008dbe87c3000489643d1800244ba1e6c00127f90e9600086d8873300049af437d800227fa0a1c00102850dde00089f2869f000496843358002467a186c00121d50bfe000896685d700048dc42e18002260a164c00122f1096600089ec842f00043a142158002448a108c001228d04d60008134840700043f041538002085a094c7e52a4103a622092f081c7109c02a966108a9028e000806d07b9015e00082470f261e7432c91b90b75001e401851f10a5001609481b502b100062bd8203061a001400080071bd2517c07180571b3214dca128d9c80af038c6d680a30f1a038c2bd82030002001c6f4945f061a001401c840900ae36646d389951b3a0eec26b809f084e231c40888d3079a16541f540e3800235a43c68dff000e0aac6e880e3288a15ec1018001000e37a4a2f8005290e37c2003c001061a15d42bc8007092a03a469394330a4a354a074c0a30aee15d424a81dd0ad203a46ff830d076e15d42bc937d0e0e262202bc001061a265424b8da6800f34e40038e0700ae0c34238929704ee0bfc10180bf808250d2003c60500ae0c3401f8bf3118e0494408840b014651d40038e69017e370437f86131cd902fea3a840b1cd2080c02087dd048e018c29384b90616237c70b81390e99001e02b830d007e2fcc4638811000a22d46db8005061a015c01f8bf3118e234c4088427000e) (ReplayFast.packedGroup 6 0x382415c8d8c93cb02549b78335068a0a7a4b1c963195d252e5b28a732c9632ba49dcef921a63f8449390bc921f581c82c49059f6a411c13f8ed089e73f0476e9083124e4182276c4ed09e6134a355cdcf1c120ab46c6469f93ca134a1afd62d05410d4e1b2836b06be30ea179c2a1053e169cabb42a7840231941b08c3685131fec3d7420186ce0d6462440d1854e0804a8c8289051a094c3ea86ab05e60694080868904ee107c23492f72aa6275c068835317661a7c11785ff2c7903464eb81a5012632d49a3835119da034234fd641120a0aa4b208ecd20263b242e291ae854f09dc17982890d56080414695190d12040434f82a6920b3aec7dc89ed1f6d0a9e7da90471da240f42e28031235d0806355828905e60694080868904ee185c14391e912961aa420f934725ee0804487893b120a2ecc117963d081a27a47cd8ebb1f523ee47dd8fb700a6109c15349e9855240548098ec91d9a038a49dcfb51fde3b4449d903a92970a1c8f486ab05120bcc0d2809304ee2eeca9f932508d24bdcaa986b509c21fec4a580d192c20bb411780d114060e624a5c1011fde4124768805328ba107481d48dfa10a0adc7e046abaa9e0a261968288869b3ed47f790471ed60b1e2f4834c85130bcc13b8469058e0a24142813723d24d1cb20841f034a1a2435589e91f6a3fbc4a5903a8e533ed47e8903a85131ca4163828923d24d1c23482f304ee237c55a8dcf0552363255ac6a10d4e044c04980cf0fb22b344c449059f7a0aa480b48df883e41047da8fef2076284c433881111be517c206903d116a40fa46fc90518691ca614491e9058e0bcc46f8bba858f0bcc1578469011609dc14582850e510abe9a782c7056a0abc7d44729834a47a435589d72aa247e4429846b0c7a02e4954951b08c60d44696812105f60be411787290f96106c4eb8eb7079a258454acfb5252a40ea394c9d70e5122269b38888950b2d94afe4a7f8caa196c3b78a7e88d732c47da8f2d05724122179c32d05e50d566528c2d20422f1a179ca8505e611ac926835501aa2a521aac2f308422a1423492f70c360bcc235943901a6035475f929315260d5411a894f04962ad40914a8585e604541458421026d1eb67e08fd120a90bce179954e8d571fec05686b685e70234355846b051611a48fc89d7150a201c69686b70f5a19dc31c855f25260d54125865d05e52a16194846b141a0a2c23489d70d5629ae8fc865f0aca2a4a506cb630a5a57f2444cdcf26a234d2443c5c30b7e4162355c46b281d1a0e2f085e90bce0f747f9446b86ae1a24147846b0c924d9c5068683017a4d1c33e82bf23d214cc13188851112221c4518925117e29ac8f4825301e20d5c355915d024608641ca8a628d5719ec29980f1088e1aac542820302d2593c5b08c2d295630c2535d34704ce03c4057863d26ce092413b808d0512044c566841f14224e745b2852b20c2420c7e08f8712ce4152341d54f08d618f414291e92a36022c14584692aa234b405c846325520ccca848a9d26ce1a2413b830106061ca43e487cb0d06507c1ee85e115f2106c53548fd9efa3da447e8f7494d71a2475b83cd16324a545358b1b807a3d521e6c495079a3e4258cc4d520aa416c81584e315f723f48294af996c6125420d8af91e223d547db8fc3006a255a57cd2971fe2415c7b6905b0e6a0d32394c6890d6e1ca43eb8683a9a213ec5b290831f8241848348ff920e6171434193dc95972dccaf78c708f33534427d8b6520c241a4abf907288d711ac8f482872a3111ae2358acb2a7e1e62565cacb2a312ade79582b9207111aea8c8249020209dc143828b159654fc057932508d60ccc1a2833f156e14ac29684d5092a0c0418184692aa62afc0698029009e56b42718af315ea44d457bc5cb214d2bd67d98fbf11fa3f1a579cecf1dc623f476d4aeba0f240c447e9070956f2b2ca9f846b26d602f414582870c2e02e4231828f06ae09dc23486b50fc61fec575963d214a0864117804f06020c0c20e81011f223adc5fb8b630a9e2bc455b839b1176220c15e9295226a3b4a578cb8516de2cfc3728b7c95db044c5664aeb974e040434487c90d5a554c27d8b6520d241cc76e90611f8200c407140bb840a08340bb817b078a02ea574d52f041a21da573cb1d165e227c58c4ae587c2478a50bc3a5142d2b8e10686b305b52b8605a949695bf4cc48854add8a9249da56dc72b16c9191e32385ba95272a4c1c042f38b760bcc5014ad78ba62aba56ac3e122ad2b4e30a835d04b20e02568d4890b3e1f7239fc7ed0e7d2b3e3f787e519b12b36086813513cd2b2e145954e8ba317342e890e91fd11df61aa87790ef91e8e3bd94888f3311a44a744938ba655b4a5987a30f32124a563c6d90845051e17b8301028d2b16689814294df153c296438d8be65922108c38d04060844537420f8fb6083c27d4ac38c8e11ca560c12511ee2b0436088fd08ee04b47bf4ac19f2a501c849415f82be00a247ed47d11fa490a55fd5db028d282650484d0957b4d14506936701da054a55dc50b03412ae63fd9436956f57bc6314ab5ab0e280a559c46702b52abe2858662953b190c54e4aad819e27aa3bfc77f29812aa64e8941895431fec35846598cc21964392417f802e05fa54ec34705412a6623c91b0952f0fd443b4a9588d204dc08f92f7268e)) (q (ReplayFast.packedGroup 6 0x3449b786a3182e28a4105821104062b4c23886db28ee1d8c11795430abe159405183770db2125c773852518b257f46e395bb254923567fa8ff3079a3faa25cc4b910ff10840354551a2e63b4a25cc55100d61aa4aa884b9241e08d455e87dd14a621fc8cb85490a9e283243fc06b01a2478a25cc7dd00d6034425c85510c762dac2ab83730f01154603586a901a21a9c4298ae4897301ac06886a9023e1f742a8924d09721a9c429955107022b94543833090fb3cbc7db82ab202121e67b88f6f079a3d8a2a8c06b0d5255442a8806b045e2d5455e455180d6174c31e824901a21aa408f88530d420e042a891e9164d1f7632f806b88d201ac09b46fd81261bf43d7473986061d8203fc03100fd1c763e494088dab00fc36a4711a4de3e6a14bc2971a3d1bfe01f85e90dab09ec4ab41e98b8a07a235cc0270a5518de4b081a7054d07a601881e882f305e4198427d84fa244a2d1cf170e223d0a293d43510fd14560d5838088c716742d4871283d309fc8d740b7897e43f2035c4690a4e01ac39786150c3256bc05b84630c6e1f7c33a86792a7e3734ac9923b29863f145dd800d003258f497b81e9046a08bc35d871d104243f4a9986d52c0e3d54b0f8fc688c7149c20580b708d201acad785270d12040431b953f1f723eec7d483cd21b102de234806b2b5e149c0688101016e168c7928463080e18dc95f851488c7168c234806b0c3218544008463214a0f64a61800d0d7243f438e87e1143d1ae62d1846328be11a403595af01a23c9405b81010a2918de03584690e71168e05b85a30c6e149c344810120ca40741e6840b20d918de234806b2b5e18640688527015e1f722d1c0b708d241da05bc46900d656bc29380d1020202dc400910d214a005c027800d298618541ec945f1e4a0ab430c88010d6a2b44764867503d23fac38e827921fa517480840b78a4e102c15686370b9601ac30a880101a2149c2348689020250e497b86b52b5e54fc44590d917764054317842701aa02fc05b8feb0f06168c549463780d6186440080d10a4e11a434481010d721ad4ad7953f11163fac86c80bf0816405228ad059136e3b821e6c42708aa14548fb40bf916a109c477406b8a4e10740358fc501a211a405f924d0c6e17d42d183cd121d168e11a9208879b0f3405f924d01a218dc936804f23ba16f4129806b0c061a2408085a3134a51744a88281119221e443e88ed22ca22fc22b9229229630422d1d24d09723aea075c0eb0ce2168a31bc06b0dfe3f12053c637014d02de05b8454910b0e043bfc2f70efd1bfe293806b1b1a0f3405f846928723ea47cd8631110a253c11a86ff0cf2102c7dd80a71116517cb1e40a7814e109c46a88b4910b034405f84690df22eec44295530a6729ec198406b8a6602fc92680d124da01ac00b800d1e4a17d4520846924121be411b8a888a6723f429980bf0202243c4dbc5391ff923f605f924d11fa12e466148fd817e330c2348885129e36a429384690df202fc06886ab02260104520936f0d46549419a806114a64b3c0d885491511221623485270df202fc0688bbb008229043f1887fa6de05e453d47e381a20cc2299c3cd017e4934068964508d21a2415685330fc621fc2fa91051e4a49b461a80171e4a0404487888b2412269411b8a8b084e44dc80a8a6f07f921fe34480bf249a0f3429987e302020ab47f5890f00a609e4a2e47e3817e330a299c2ad020212e47f5890f007e460c46388c9102223b422b84550afa1094a2f888b2276135454543cd817e11a486c40bf81a259142938689020252246ba91e923ba02fc2de85d50bae21fc1e687e31d763edc4d28033084a563c47e43cd88d244c43fd89c101a2149c33d91e9017e51344b08253287214cc9b5828f017a412482c8ee1211a0afc19f888520720c0445186c3079a3dec6718ee88fc703442939645291235d48f491dd0baa175c43f846922621fec4e0867b017e51344b09439066614cc9b5868902021f8c01888fd2b1e4c1421289a520b640ec19f902b06020f347b68b190312460247ec0d11482149cb22948923d211a405780bf2262554c3e4853301a64354a6880d10a4e5914a448d7523d247742ea85d708d244c43fd89c1017e51344b09055210e41148c1833f118e40d41808331024a26dc7bb47e381a2149cb2294891aea47a48ee85d50bae11a405f89c11da63b8c3f1803f23060cfc4638ecf06020cc409289b71d6521fe23491310ff6270406885270cf647a405f944d12c2094ca1c853326d6180c7de904120a241e476c833f20620c043618f73079a3ba4447818905c91f8e75d8ee1056e3b421a9c643054108f61a9823c8e13190c10145ada1361c247f0452788d2034408f940f0a4e1864ad7936f0fb9149e293830b08d2047c2358cb1281e01cc30180d12c8a2c9c9078533226203c48f4826b04d229843f187fb0242094c8ee85ad012a4dbc53484d5043208bc2de85d50056010c152849521ca0ccc19f8ac708c630d41f1854f10fe4e1c58c8517077e23f457a88c7024a23dc5608cf10af60ae47a0487fac520a0c43f887d116e22fc1cd8acb29d22dd459e894916e12b1ea2f80268a4f11a408f940f0a4e47a405c8ac6964f047cb228b21a6de0a8a57ccbf5085e3002566cbf513b22d3a55acbf51802184c5f749ed853e05fc26849e99a6a) (q (ReplayFast.packedGroup 6 0x2aec6c58f111f8e3ee402c8fb282f30c0417b830313ba2a0a02bc05702fa025c9b78179015a32ec9a282ae82f31a8c9b7817d06622b3c1c780930c7a4ab459094770bb20ba40bc438f82fa0aba02bc331062e018c0be838f141a46b489f95cf00ad2836198806302fa025c56794b324e235f433185d9235a44fa0bec2f7141a05f41988caf13492836198838f012e05f418d8b271419162e2a4858b232e0692506cacf296649c450680f1295e0cc418c831b29a128362fc8aa8922b3fc413d8fb691df15d47d94659a06e415c7bc8e011e76418c02c908a863b117434d417d959e189c198817d0cb2157c20d855b05d6380c185830305ee08f20bcc3090086518c0bc831c8cb305f41988097295e03c42ad85492b42447c0a280d08b7b418c7fd90752036029c835431d946a1f5c18e423d9d6e08f219cc70d14e505f60be8e0302fa0cc41858acf06060bdc1808097086a0c6c19c80ad15a110d66208fc1210e40d44778f76867320341c7830b0a16198c2de85db047b3f0484390351eee41547c8803b1c6905f6198838f0672025c506823d0cb202b448a8b65066205f41578331086a518c89f44359bba332211eca0d159e2b941988adb16ca0cc45068097226e01948d6913702fa2b3c1c7880d0a16198c2ed85bd296644fc7c88ddd167210d4513822f047a0d2454a4b3999920aba506c09706620ce41c782f7141a1964593c0ad13fd28361988adb159e2034198838f0a16198c5b285a106620e3c89b8fa101a22c9c91e8203068e2832593d255245648ea572c5d9255a0aba541ca831f8e2b4e3618fb295a30e3c1ba89ff06363324afe4acf802a025a534c5970bd229a2563c5c3198a0efa561cd8b1f663ee47aa80591f8d278e43e82af13ba587c4f14a8390fa0abc55d89dd060612947e3947f1f8507469e681d08cc300c49d4435d90020d72036c10f00d9015e330805690eb09fc43a4a5586ca295212ec21f04b91f661668a828f671ecc3ec4575807a15d2002c0350009079e3f881e694772f8c51d49858cb62612560c7ed159d2726110913c8b6703d42d942578fde095a105c7b3041505de0bb89c88f670054005465b8f66002a32ac65b0caa005400585ba834b094c0d240b1843a02c255ec2231741299e10e8a6684bb15bc12e4a27802a520a31cc365144d0fa631c83e895773d547b182ab1e05277643e8fd128ca0aac4ee48df91be4112547cfb720b20ae47974a8b9eaa3dec15c8f028edb00f43b64a899f723eec7cd8fbd014e3ea2323c0150016191a2fbc5af0bed2a1e211854f07f92a16a9286a303620cd253fc80f118e0efa37fd36f0dfd24b6295892d0a5929be23c84f894db13fcafc4a6b8282054a519c09314050d561aa8c5e94534cb462747038e0627c2286cc630a1a31622a1c9eb09f1082685280a309d200642a182088c8f27c432349bf811a279c4f5814309f926065fa8c1104aa3092144ca2b0511244e3f48e950b0923b6852945f2501235608c811102a52266536820290ff28ac164487984a61f5403192f70b291f761c787fb14fe1ad21e5cfb507963fba3a2c67b26251ce636983088dff1a8c1bb454b8436152a28ac15d02c200a2234c7d115851156519851485d7010c3518166854f094c13781a58faa0baa0b8ce331e4a2d241ec40d182e232ba035cddd0661005643f954f0fba11a40358015034a55448fc82a680d701ac00a82af0c7a222404980d108d2197422a86a70d4226048f48cc912262c9a22ac01500d611a4820868902021bfc81e87391f6a4f9446488ed08aa109c204903e8dff005403584690d12040482390411f6a1bfc39cc41b20751bfe9f286ff11923fbc47693ff2c950a9e0498961054e08bca11839902c226fa36ac34b255114ce01c8899139912e6603836717e90f963a28aba802b14cc1958015097214cc4008469241a0f92341c7e9242d0f96035865f08d2275c514401580d6108425c8533100211a4906806b0cba034400a83c726de4d144eb8a6a802b14cc39c875709722004234920d00d6197c39780d10d1204044eb86b7111247e4aa88679239a305c9b786a31b520054ac686bb0b6a21f4549822f07ca0ddc204887911aa587c8458fc70d061b52534cf611fe2587c7ff4a6182da276239cc533097220042348ccd0e71294e09a8166948331946568b85191e55ec5e64a29823e4bdc06a934715252836547838093a311c4389453380d611a4299952a892f125cb2485ba936f00f477f470d808a1c324d2c52b0ab614a24a7c7270c0123f65a78acd02de2ff2477c03b27d914ce03584210a651e66295847f09f914ce3cc804508d2554425c8ccd01a21a8c60b94351406246c29947e39e7e3f1c155901e8f3311a4aa884b9199a03443f187990cf6473453d479980d6274425c80d1182e1f8c2348ccd2546149c021955114f6297c1ab806b0c92592c5398317060610244d6879929a20e0c79c906120aa3ddc81a8059210d1f8e0688c170d464dbc23484b92a3e1a2408088ef0cf627c4ac687e30b6a21f448d83e714060bdc01583bd119223b422b857d141a1c0c2958a8491df034423484b925460cc225cc06b0d5254ac25c806b0d421a9c2e980d111de1f7406a865711fa305c489ca2906b923f6195838091df12e4195806b0cae1f7435488532aa247e425c86150d421a9c2e983570c92) (ReplayFast.packedGroup 6 0x1ac18884210816015c0209435012e005408a952500ca01840898627020202fc5b18a6d092a09ee3e4827b13ca0e8a035c06b05d20cc404b80572a4a01840868041286a4dbc60b87050e1a149c6ee916f17751c3639589a48e0b025c02b810d29e50ba604b805700d6035429580572a4a019404b8113008250d49b783312a1e32bc1748a8480d7015c20e806a817f41cc7fc908320c242148348691017d01ae04b805700824dbca1a81150226549403080d50e0a1d1c3e4854900d62a12382c0572a4a019404b80150c4e0104a1a833114e61a7a2dec40b087d16d62bf844f171515ae3888ffc83ab16d4b0441cb83aa072c0a9413d827a29aa13dca890b7a243c94b856b04f61c4234fcc410f5905f63aa869f2b8605f41644701a2763e6a34dc5e91fe51a3e5eb8b0f089e2f5232cca83007a00e4781457f960e15fc5814497909a125a311c4b309ed00de01f80368c171eec95245f7841e226226eccdb227510d671e9352876748ac8d48e4486c700fc50642c78b4e167c2fb4259980e2fbc6008363174908662d3859f0c4505f62d0956281a300e44db4037806e00ec7824095815a180412c405780ae11ac567805701a20c8c195809726de05f438686d9008a0254a1a8c170d46280c181830106ae01843978073281e27a484f932f22de0d1419a88d5043208dc45383b309fe27f4ac6931d26460b1ca50869114c230ba1d9c8a7281e0a3c84f872f076632ec46b9323058e0e5434888b91836569463f417d81a21cbc02b817d0ebe1d5423582f706023e4475b8a8b21ca2a3c89288cd12663b1c55b8fb282fb10d49b78c1701a21cbc02b830305ee0c0438285df02fa1cbca078a8b21ca27a4547932f095244944fe88cd2b1a24cc6da89f882fb3e440be8f9115164394547961f0b2e1372163d0891ef63f141638ffc8c0b1f443e387608b6b1a442b5c7011f89142e9c38a8b094e439226eca8b151e00f454590e5151e2b1c8a98eaf0d86193c81c40d181a210d602b846a87f3280c48d43e5950e286211ed04505763ce20fac5890d71034604b8c170d4607d40228a0301a252bc25f852c83eb03449b781f505ee015c11e831f07ca503a11ec331047a162419cc9f3281d08f69b7852b0e5632bca569401281d03460688045012e305c3518a03286a2b3c31381f506020bdc1818057047a046419c838b13ca503a19cc097159e189c0229435182e1a8c5018331061610d4a578338847b354448d833106160ce421a40d1a6de07d418082f70606015ca0783e50616034411e8b650ab656821f2c33106da0a7a1d8c0b9281d07d618082f70606025c1888331076201140fa43b18d464dbc32d8a350fae149a0fac05703ea025c1d88467012e14ac6578dfd0d710ec604b8467061608f422e894a83eb2b3c31385df012e03c49b795511aa207d4295872b195e09ac35c856b09c6290c9978d7283eb0c2c078823d16ca2d8c4a590d10d0a0fe40fa869a86ef176c1e34349a7122f1a170c8030a42567a126cec70dee1b04819409d911227fc1574057882a015c04e8acf0ba6025cab1862310a61c7c26e94b2813b025c8fc885302021a8c9b78c1700ae1cbc191832b049a200c11b959f1aa20ddc3ab80f1083631549a2887d0fc602744ee86bf2c3e3d52126c0570646025c429936f182e2b3c1a480ad05c232ec9a2824d0bb61c341d88970849b02b465d870706560c8c42981010e5e182c3838eb70f061cbcb0b8dab0b6a181448a824c8693015c195809723f2214c60b8acf29660e3c1a485db078e52a495685650ec50e3e3a883e48693015c1918acf296646f4195809710a64dbc3248073071e13fc3a5875d0a161a3c9a28cbb263a289ca0c822f12c20d245668b4f02da2faa1a4c9ad0cb20d22347cacf2966025c4298057071e1d2c3ae850b065647e434787d3144e08bc3b1ca93055d1a3e02b8323237a025ca28832b10a60404397860b93fa1d8c04ec87d1d6e26b43f185b5155227747888d8b1f523e6c01c9391013a26042f488d1119220a440980cb0c16278c976868f0d2a1af45f8438f80ae0c8c56794b3237a025c9b783b319764d141c746f38b42198a1c7c3b31d6e025caa8810126de305c3978acf0b6a57f41c787cd169e3004302872109f20abc2878065146e0bdc534438f9d6e2454157424d9d6e09341a4838f1e223f1c9c88eaf119a3d5449982f915a61bca170c7f90f2e0b82534c17d14d2183c49f88cf07723cbcaf68fb68cb309341ab82f7060219645688ac31e212b46a32827b1fe63d847ff8db300b23fb248acc41049a0bdc1808f9102fa0ee44668933122a09ec7e38ec71f6524567b08fff275a3fb2126c91520ad05f67e19057211640dc0bcc6c30675015e567862700ae025c188831f18aa4da43248acf296605e48c995bd08ce52bc1ab830306da0bdc180841b135a03b4a3b941902f905e620a817900ae025c9b48acf29660c4418f8c55046a0e2c32491f92aa204844d6833515fa03b49a2852d235a506404a804509820abc1ab82f702f905e602b809706220c7c62a8ad108224dbc9a295fd155258a4157824d02f12b4602b809706220c7c62a8235071647e4090833501da4d1404a802b008a57f40bc82ae95533cec8ed8fc2952b2f4c589844b17bd2a0e79780351ed9093648a824d141b00e4788438f856a51920bec9dd10fa)))) (q (q (ReplayFast.packedGroup 6 0x2bbc59e4b05894a3dca581d0831ff217a45c74ad58ed255d2083c229169a041a4fac2cd13e92a9626593c8810b208c00480848d03391456a46618b9e19821eac68107a928762be8a1c86e30dc46a349e9911227a23ecc2070fb10b4632082d0952b0c840204139849604e2517c00b002a2a92275c00b002a28ba104c20907b10e1603284ea861f0e14187405980060162508ca110545216e1d4885a81630e2405844698fae11a2465c24b1195260e08689828dfb1fe437e49cb86b22ed24a7ca951396113c54a894f13952b9e7de89b79fa2414200dc5c10946006a31ec63d2aaa4aa20bcc9b702f209fc75a42d185a2546a3eac7c90fa9084e10987df10ed2b9646d809095b72f1c5e18509167d03ee2208f2501f52b5621e843f00ce562244ed08b1f8e419c771889d1e7d2b4e7598f031ef23dbc44e8f5491273dcc83c8ed91f7a3fdc2e7818911252b4680f8fff20ce029c8374acf89ea13dc3e494e0959b3b247908105202d2b2e240814693fb0044a71480593fa20147ec85c11fa92b2619680408907120c0a34ac79eaa3f447b64ac386523162560c00f2b6e150a54bc02914322a5a55bc2870e7505c66578170930b48ac4c24a87a9d603e407e83da930b2614b25859d29a92a1625a938e95073f1c7ff82791dc51e768fb8ec88f271e4c3ce8ad488a311441464a6f8aca14b2535cae7160129a66468bfb0c12322a52ec8990a510f4e26a83d294b73edc82b827f1da529465288f2481f710fc21e80fb04e12616915964b130a52fc16a4a5186424e9a51dceb31da63b3c2ba8ee2946f4b0462c4a359f7a41d413f8ed8899b301c5988b85190613346554a2998c232ac1b48bc8944f32ac65384491905289658a8c03089e30022bfc57f171211345cb4a1d95821fa43f98cdc943303dc528494f88922c321eac3d5129d28363ea84f883a7074c0e4815294130c9c29647178e2e0cc24ffcac9133127f640285cf0b8a42ca4f9cb311956113464149e596de2edc631957318491c165f58c07174a1c145a749e396f22fec03e8b2493bb1f244ee46998c121a62325c00d0c9527763e887d71131272e54a8b11089a2f423eac7d10fae1f6c44c46118c224dc239cc1450e7212423a1c26f034a1dd412987d504de09b454681a5002e00643a149b79f3242b47c9849d1f1126063888a5b14ba3d1c7a54971802e51da4b4cbc708962efa3c5c22b0f1518de4268ef30c6d246ea448bba8edf1dbc3d749158b96224a000c00102a6028c07b802887ef02cc1fb48fd9bd63f446c648f58022519a46bd51b141102ae0559308914b27c435a48a187aa1492426c9cb163921161b3874c80e305ec03847cd9d763b241558eaa8e0700540058702836b3b647de9075036a4142038c0fb00e11c269b587091ae91e3e3b58c5e8edb0874582476397fe2e945fa86e5180d11ce1c685bb08e629ba3b0c47909151d762eb91dc8ea319ec51d4725964a32242258c768a031404450471f8bae44ca034c06903d5165600c8594869f47241a791a88e232c540638ba48e1b300c3278c068e0b55cc60246fb882a57a237ac78f1801184e6238c630c263292379c44301f649b2355c0d310891a8e1f085ba8d3f175c8e946379656031c5e34621a52e3aea300c5f517b917f69b586aa8b2b005c0d885948b7b035c01445ad86da0c4499245a380121db22c9cee10a7f3aec15c8eaa810300cc04045278baa1882290c13d05e9133603e822314390f963278ca682cb1bec2c986f482bf05940af43a38b2a49b21b0d14b117624d41b38790869b447c87984f509ee17f4a6543358cd257c2175c0f12a350ba67188aca85c3282c21e427babf60e747e78cd6839b073464441d98b5e1bca0eacc630c1231820e7cbc71936291465341cda8de316204ac5ad012a168a0e3c8f507c906be33d80150016195c105872504d618020bec3610d0505e67ac88a4817f22ec49a88b9115602fc0bc8c5124e633420bcc64f035e28a205fcc5324e6334a04ac2bb144901ae2248e7080c304f4184405783b2073c0a940418082552402b404180ae0184a9280970082044c19a81c7099a0baa030c04100ae025c0899525066a071c175811500d60b8402b9525012e0104035806502260cd40e382eb06561cbc18282f9021a045400a8495038e065c2de827b20a241e47de81792061010602b841d017e015c04b811500c2056c3af80bf0656015ca928097022a02fc030815b0eae044c19a81cd0a4213fc28f872f002a0104a1a86a300e61574210854912c212341a688fd1dce52644f2923f03aa322a030c0bf065602fc0be875f02fa015c0208097182e50d408a810d2a4a01940308113066a02fc00a84ff01aa02542928073032e102c2b1843f0c6e23f491f827b84f64c8a04ac74b09fa14743a584210a7e25a404a856882fb015ca92806500c202fc04480970d4601cc17480150eaa3e4406a817d191231646428bc116f214240b7836513b10ba602b8041286a1a7c05f80570082025c00a8115021a54940328113066a065ca1a8061011203544c687cd247e09ee05e840b087e0d241b28db11aae1fd465140bf80d6107402b406b80ae025c035811326de035405f91930a920db454240bf80d602fc04b831100ae10842968495012e015c0209435002a0454089952500ca018431394d1081609ea05fc057012e) (ReplayFast.packedGroup 6 0x74a027c32d009e01c621093b4809f0d54235814706aa0ca41c6828704ee00543bd804f083a105c0388cbb123501c6056807103e5013e00a877b0612034c067809309fe14b42958563082e27ac228891b01aa034c067809304ee005408080f129fe4c741768029009e18848f7946f26464b72310d0492076517476844518bae12b430f85f310bd0e360698467046e456c09192f716e50d56194832d028e00542498355071a19f49c38451071b051c1aa811f08ce523c13b80150202216427f8b6316ca12541c68a8b0c3e175c54788c50c4121661aa811f08ce103c9c382770a5a14ac24a84d50aca12ac1c087c785ee1e8e199860595ea4a5c8158afb20b50d561aa86050cfb1574a534605828e0d541438277083a114408085d110b111462ae959686ab051c143841708a20d54038c4ff2aa6035406980cf002a21945b18b6505d20e342a7861f0bae134c6a6846f0052224c0e78071124d0d5606a838106660bdc1908357050e180c13b80150202219420e85d110b2554c97b80d501a6033c00a852d0a562afc24a84ab09aa00a40388aeb2646472c1aa4451828e105c97b80d5002a45ec22884ff2b3e1f1c3d18a9288a3105c0a3832122f608dcaa980d506ae00543bd88d7110a156c09441f39f823e4494b905483c7024c699860503e626a20d2c0af25e1051e0d2811f03c6051c194832d08a113ceb2584f28bff12543e144518aba158c2aa841d028a14b49128b6303990b3e62f8365178d078e0a382f7034a0b3c06a81e2859f069408f832912c20694190832d0652051c17b845110f20b3c210834f96c6237a167c42106520694190832d028e0bdc22888790cfa2d9406784d5002a2034a63832104ee040414692f7177627bcb258a510bfe1f64167834f01d119f624a827702023f2c84e8ee521324a5c2e78fcd212a19f420f90e090f3092cacf855b0a921f240a2811f019e034c2a195a112c204a22c5c4bf084511460d2814708a2047c06980cf051a0bdc194832d04ee21e4528852b09aa04042c548798a561354146824b04ee0404132802905da4c64b25858b92c227ba228c1a5023e034c1469553028e0c8411b917b08a221e4465858a83c708bc0f149e5969a31d41b58bbc83c749940f14927802a4d5c28994a090b321647e890071f9a3baa42ccfd31f4a52dc76045f78a26073a094ca410bee2794a918395117a22ec4b2893510b204a43dc953890b32e0caad8bca8bef00545bc8c8b17823164643821b10b113be5e58c63193e1b94656448198c22f2464e86e51955051e0a3830906ae0ca41968321034a09dc080828d023e094c52884210cfa09d424086910bed09d64939074828f0c24194832d0642069413b81010cb60a3408f92f72aa645ec1338265083a033c06988050052051c13a80ad14b2158c277852d1f221f0a2fbc5f71f89249e7de8ed9124e4172240cedf20c601545a54275823e09d48bd944d25ee00540808a93101a0b3c10184790e5a13bc24084e516c613ca0d2c415034924ee8698b871e9d22664ba81ce834b0ca420b81a48f872ce45878f57252e249c826467d802a27ea2fbcee1124e4192222c7211a6509d63e9867d24a90696235828d065a069493e826504ce08dc13a940f270e4d845b28b63059e03c49fa948f048e29b43e487d10ac6531c1c0829b0bed09d6146832d034a49f411b9615281e0b3c29580f127ea091c00a94c70ac60e04406829b068e22620d2c467051a294417b832d06420d5c0168447002a040451b833306e60dd45a1880d281e427c87283b116420a3c54e8275034a005c15196230b5e1114101872d0f8624ec1748735072a22e47799165197a4b2c61047c389aa09dcb0a84e5092a2bd45798251124e219c82f87c3205928de9d2940e927724ec9f48f389467103c26949ef9da2411c7b589ef20791b5e2808a3689df13bc2fd86d70e59114697b845083a7077c51981d297171f2c3e987ae9713546c69f84d0970f0ae47ef4b7b991225d462c476f8126177c3b7473fa3ae1cfa5bacba5179618245e44a37946e32225b9c0931776280c27082ed26492dc68448fc3056e411a2e8c5d122e9154e62c8c89191a322c2a98c7696db329c9608c6489fb1f5427e4b5fa252080a405c80b16be42cc2e390b096bf16fc2e090b492a73b447f7805320763b444a9904696b73ed481d83cb252d2d5e5d991b312c102060198b5701012d56040803327a10bc61788c0096a3173489341d583aa2be25a6c36706ca2f925a5cedf211258847e14b2195ee3f142df8fc287170e2ca16914115190756178842f03a92c1620e846a85e30bc4651476d84361db255ec07d15792c0e7e0905516064b1450948d9a0a22c1483943e787ce3edc2e290568d3723645908a1310ce21a440888130d36418c89d8ffa96432c847e148d9a09a3fc489d88d9127e4f7482b4b4989ba284a5a2cb390e6a2c9a59eccf51f352cee00f84810a852c867dc8b211f352ce67e1929720ad2c9e82d92971f8d2c86a4293dc92cf3cc479d89671e5d18f631e82ae8d3718349ee869a8c1f0ee47e888cd119224cc409860f1fce3b1c7e4460f8c1e165c2f486f71f4d2c4e1b392a49623415494b8fc0961f18847694b0da08612748254a7da45a29f416b4b079da60414797417d8ed205f2341c36b0d0527462ec89d091df4a5c4778f5495df)) (q (ReplayFast.packedGroup 6 0x11c42a789d088e3153c33e922506a70c0415740378722195c31e86a116d61de401b8473142900de1c886570c7a1de41a98b6b0e5e1a84353847108f21aec20d8421055e1f8c43e83011f0a00dc8a9467d987e2c9460a8291159918f635385d3002a002c10a83e114721892300c89b162911ce191960b12e218021c8d3671b9e36341558d1280d317cc0348ae908e50d361a685f304150d362f985d30c4a1a8400a800b0e920d7435385af069a0a841c8863d138e2fbc5f382911b9d18f62d786a1002a002c3a486a90d4e174c23c84732a5e083470243918d4217cc354840900d10d361c88451150e11e41a64151801201d40a846218bba131468a460f850a0102306c5d527a510c69f893dd27f24a0c21893c28c0b2a54a4645ff820a14e22f0c0431d71168e3af91e28103168c04045df8312129438d451b925a58ea283c5d50ea6130424c83ce89e72e2c55044e18f92278224cc79f0f2a11c43514493a65e0b44101445f901247ea228d31d2b1d10ee7d98419945a3fb20f9c45f2219073e0ce923482b31b0c095815882530ca4094855b0aca2d0c2b1854f092a106c0fd8277002a07cc4b08b3916221ca4174830106060e542698b27117611bc39a8935039e32a46569359193d07ce24a82770956130429584d512c21ca43e39292839b328ca378c6082530ca4210841b039a08dc2af8d510a92463c07693450aba0c8414281fb12c204a427f81f2839b0ca4210841b002a2d8c29681cd083257f470186f11f2110665b1852d08420c0470144118082047a1f4c04102450e361f48a5681a33c0478582ad1dfd00de01b80d086ab0054630431b892a0b367de929720a10a5e390889082b7147c0ad41fb851601020eac75b0d5a189a0e8c61d2b4103fe16681d080bf2cbc0638bca805700ac07f805f082a09dc324828d15ce2fb414b8321274e075405c868080bf197c344841506420a3402f831b0812396202fc27715ce0ca402f88450f1d03fe015855d051a105419080ff03f60c6e9d38297881211020fdc4090d0103fe07f841504ee2b9c146832d2c964d744f9855b1f3a22743758355191503fe19484150d12197c52f855f0cf2258402fc329065a0c8413b828d15ce1ca4129964b06020bdc1818a6b15a622740168b0709520c6c477402b84ee1054324942f050a017c01580ff263a4d141f381d500ca356432c887d055e2aec1d38fd1077a0bdc1818fc71f523f0c7cd8fb3118e090c2f4812b0d86049414b886083ab0ca4190827703aa2b9c43e82af1fa20d5c18082f706063f1c7888f551f7201647d940ff84ee10545f68ae68057017c142942f065a09dc34480ff00ca024401581fb263a4d1443e8fd1167a3f0a0fdc32d01fe0194048802b0d1209dca0c85e107ce07ec7e18fd120ad07ee306895712824ef47db40ff850a09dc34483e70d3613545b2852b1605017e02f80ff0aba0a140fd931d285e4d142a481d913fa01cc19681f3071a12547ce852909222b646ac8ee6871b13fc19483210ab6323c5bc8c2918b205b41b389d883e70f9c19482770abe2584394830105ee0c0c0f98f910fc621f459c87350c1d07eea598285065a09dc20a941903f62b9c1f389f326ba156c7ce852909aa1a6c1aa86eb1f8e3f4482d435598ee1134592431b818e259a0fdc329065a09dc2af896115ce1ca49ae8301060607cc7c88b4481ff15743eb87c9082a0c84196805f03b252cc39680ff09d250643a38409173d03fe02f94b3065a0c840ec872d09aa1054194855f13fa09dc07f84e50a363e744b0872906020bdc1c08ee70f4503fe3eb87c9159e156c2a4850680bf0a14a17832904ee1054005868913ae3334403877704064d1433c8da907ce017c34d84d50aba19742af89610e520bdc1818a93110a281c0fd855b0931017e02f80fe84d740dc767827f1f6507561c383831849074e7888eab04fe3cea08dd48f023603c42684171abba2f2a08bc41708d6007417b8355063e105c22e84671296111c00a8171022e075435c908282e3523ca16845d05ee119c4a5831f003a0054078865b071a4fd418d964b04d605c42ef81d3015a29620e9c381101a1df41a381d282e30054233844703aa05c4a4e893a871b32ec3eb8a7a86ab0074198823506220db420b948f09a2503a151cfdd20b1074e18d8b5e82e300542958b6503aa24ea08bcf2502e1013e63e92cb18310076196801d2a56045c00e804f023e4bdc143830105f2074c15142ed8f921b82151c11f002a1dec48d41d381e232ec3ac94fe803b045c143804f002a1dec00e84190926565452b8cbb05f218f200ec117002a1dec0278301003a01b648d846a803b013c08b830106520be422e8467088e0a1c13b801501e232eca2894550fa602b4acc846b29fe01b4199843b06a2192c1028495003a07ac26a860508de12c446f889905d104d648c8c78822f074c08f845d022e0a34b25841108ce09dc09a8805020217fa0e9c421022f045c0278161860211aa08bc329022e4bdc0b080d5019e013c13b830105f2024c1468bbb09c209940af81d316ae1ca20e9d2f7177613842038441026b04042968b6309e5045e06a804f04ee040422e810f022e104c09a9533051a201424a964b0f8505860278047019e119c11b812301de04e4aa992f722f60c045c48bba82bb190c151409596c602520a3c15d02c2) (q (ReplayFast.packedGroup 6 0x25940fc893119c6518407285e30d1618b416286728c4741e40828f3e8c032a444b5946082ab05542fec75f006d17ee5b489528b632d448be45a5ac622c2a2d1c0370c4d1646213862f10b514c618c8a8c8a3f35fc32787e7129901ae5fc8b4f2c5201ac60044fd8d3225f45f342cb82da095406f807d12e620bc41588a322ca0c543df82ca8507095414144bb89fa3acc36c84ba89fb13f42eb84ba89fb13f425dcf7909763d5227ec27709fa1cec8b044fd883609dc8b085f523ba200420791311b7912f63278590897709dc13f80411d65125ea23859d273d115613b8040810b00ec42e9257010a21b21fbd54915d90eb61a6920886fb004459d435baa920df20f9c80703e50cde02292bc861f08843b6429d80ce27d20e3cadd038d0a5e19b830e84f7452c13d424f904a2b020d7c65d035d083e1078496813b0274a0740abaa9202aa10fc3f10639084e1f1894883571adc02c86b4833f1adc20a86b0832f089c287913c83270a841528ae307ed057e3f392fd03ca30042a48bfe826b1fb43f38cac80e3086c10e821f15fd007e0388041082a007a094c4c3001d013e2f980590425007e56481288007000c020808d011602dc09a80152942111c4c9804f02be0ce405e8113021a03541a480cf00522b1428f84ff003e289c1b585fd00820a140fd807302a604f40cb8a0f108e4a4c26883ac803f04d4020808b088e0054046899302be02dc001804f067202f4067811300520434562851f01aa0d2413b83f926460d9400f8dcd09d223f452c8728803f005422380b70082000c0278339021a044c09a808d1326057c00f81930fb60d6a0c9c01f011a022c0a1851f052e565a001c04106522a54027801529424c8c25e88bf126e22f44518849117208941c1864900820234045807315920e94001819302da13f2027c13509aa111c0788995033d000e8b28015271652840018aab124e52ec60c804f0cd230b4148828f0e324424621892b05be06ac36240b7816e0f1c2d28045026a111c0af8135016e0f1c2ce824f27f61c845b1872b291a1f5c2cf8045283632ec9c394892c05093e05b83c70b3a506409a8ac90a6102de56480b7002a264a05bc041065201040458135016e01141278029097e2cea127c015026a02dc0208447011601140af853107ba37341428cbb019e214c1278563296611aa127c563296620341018a9d281d057e5569550816f00541e18045026a528439587210e4e4e2c1fc93230082022c05b835705ee057c2b287d50ac64a4c22a877d053a00a44f58aca82bf2934555824e816f010409a8727011650643ed8045088e024c0af80b70226043406780290b46018205bc0452aa20f0c05b862282bf131c25d815f197213da2d1c045098a4ae44254531916213ea28fc4f909ee17ec1ee44fd985a30bc2d88c2688e325843944135802a52841fc932309fa0fe400a94a12646089409a8073159211c227ec849117a12f64cc914b19450fe61948040833f00549a981350082067c32d82c3011a09dc1428cbb28a21f5c1ad801f019e0a641fc882117663fbca69903c86b7010404689e70e8227ac564835a88e3468493443a5874a1fbc3f88c5e874b32943fb8c628637156c1e342138b4600da108c4011c89022628f80888413005402c841500561f3c3ef86b680b310843d9861d006e0164261852904121a8435385af006e016426186170ba6005400587230422084c00782a5055d084e01b861d00b2157caef42098602016620d801500b2378c02640598f66102435086a90d4e0054005805910ee084c103820d142e286202cc05911121a843d986a70abe156c32f8657006e187430b85d3002a002c4c48329070229c452e40599112005401b86a70d521a8430b861d0f66016400b86570ba6002c23c852b0a5a1c8c2388565042208240dbc3290475016613b84090836192429690a509fe1254260854f09560c6c74489e90cb23adc1d280591f6e3db4827904d1e5e416c829908f084e12f42988cff018e06dc3418b3280b34a5c6c58f111f723d547e38fb30aea06e402c4473a52e3ef2238c9eb09f90eb6824900f208640ec8148fef208e090c31883ad0d9a17248db83b8887f105c35a4419898e010ca0d8b0487d3157c2638ac90a590eee262953c875f566c2ea86d313e10e463ef87cb0fae1a8456b4353937a523c0a3434d81e20fa2168cad5075d02ce05982d102ba0b221a3c43d05a210fa1a1c6c30e6a128c19d42958cce112414a406b844e01aa0bfc17f07ed0a263fa83830e322fc44dc41cf81261c1c144406982de086c0e7814f0f6900de20d803700d209dc1a3855b06850d1e01b80690c3a09dc5b287ac80d300dc1c886a90d4e1a842e9801500161ecc32b840908f21c8c03484f4868707443d6420b93ba13d201bc015012e108401b820b0bea00540058657143e106c354834d072218f43e886a70d4211c48a1834706a619f41a14353a9ea56821a3cdc30c010d0e3e886a10d4e11c48a18333041617d400a800b0cae287c35484950ab60d1c1a9802d08120abc43e8abb15121f8c1a183bb1fa2231c092940708310d1e3e8834b068e0c246b384728cfb0e4432b863d0fa21a84353834d006e00540058a1f0cbe2744181855b096a11ce27a8b651c0511c610585f5002a002c32b8a1f0d52197c1c886a70d421e04664961b0a7a) (ReplayFast.packedGroup 6 0xe9c29b43ad874e14621d1c3a709ad0e661d384d086df0e9c23c42ff874e0f820a1c3a702850bc61d382fe842f0e9c10b4215874e0852101c3a70405054e1d3815285bf06746d8425987462c92118c3a70ff61dcc1f0417d96d60f3a035c2f1143a301c6018c0507ee01ac58a8a25045605f4118825917de0dbcb2889211246228c49b870d1afe559c27e87bf0f762fe4489831f01fa1b8c3758beb07322fec0b4816306260b7c184425982fa0bc40358b15045628941fb8c07143a161460282f1123a1da458a822b144a300c2b6825912261a2c6118719063e2faa12cc6eb07d905f60358b151806301c17892fd16e901ae1fb8c051806301c1788a1d0ada58a45a7806b16ea2724490891d109225941888be70cd205f41b6831f17d6390438c91010a820eb20becc0717de09643988c2280d70bc40358bef180e2d3c11396290e1a05f2035c3a705e22d3c113962907ee08d46028c03180e288450e81a706de1c3403580f307fa111ca2486ff148d0ff62c38923126e0c4427e43f785e22fd4b14946e87db15945fd43cd898a4a9a1dcc0c7179101b62cf85d300d90b261d382c8875b086ca77415582aa477207ac3a7101219ec8858d2501ea124a1a3c51d0e424cd2030c3a701260fdc086811300c2279a0e0c3471dc2070429f4347875a005459283471db2195c210841b08123aac7698ed7018e27345e088c70abe234c6448725089615643ce43ad868e3b646458421023e2c942278c891d56157c1d1c0c7178107061a383ad191e3b841e68ee10746070464443a39dc23aec1a381372a7a0ab476480af002a0eb46478ed90afa1fa4392910d1012200462c8b25068e0eb464780bd161e0d9c3e082771da23eb44608b6b0bca07bc42b83cf05ee1b2451d41c18a7e157c5e08549190e06741a38b79043615746478649017a10743728ed321ee31641dc91930b1e231c466835706020c0c47b893303823acc771884f122203bc9834347868e0e8c20a81b31dc20ff42078417080215a47698eab1dae14bc4e6809f0c5e0fb21fec4151dc20d1c6478465079b193c64543478aba32241a384171d550d1e20a8ee10746111c1a38b2505763bcc9b48c58875b3b641e68bc10ac203541d643cd9db215741d380bd19120eb400a92f72aa6402c2aa8afd190e08d40ce8db118b10eb66448b250e4a113c645865f0ff644321d1c4151782157c7708bc1088e322420784170802159c76990f71d563b5c64783b9013e231c29988d304564fdc92492b2868f105c0638eaa85fb115476242bd8f4e130438580370baa1dec3314293a6a602e41a3427d8cf24d4c3794243884e2c8c0638bbe83d3067431c41398ab6322a077c6c1094204b49f140b3a0ea179c82e4083874e0054077808305d603c4059877a81df020c078810d021e03b410380bd03d23ef47e28fc30d2216fc1218d4301de0c5c3ec40ef821a3aec7e180ef01da04047cd827d01a600bc09c8f54848703b407880ef04860a3c079801506ae0bf415e828d11022fa4ad28c0a83d3090411f80ed01e20434077808304860bac31580b9053e0a3c08789ad01e6005408081e91a063b8476f8ed91dae0adc34883ab1da20cfc17e8ecf051a3b0c5f48c0b0bd220f49658429127224fc49e889510c223cc4a286cb0d8e115c32987e90f8909062e585c5211107a604182eb0b4e043c0ff8241074607a402982931ff907a60f4824087470434087810107460bf47e68ff687471a4407680f101de090c00a82fd051a300a17ec2eb0b4e07fc149424181da03c408680ef0106090c17585a7021e07fc12080531ff60a4e1d683210fb1090e13b94011d890906080913483d30404b214083821a03c40878101017a436466185c7074658241208f2511160154121803104fe17140f480830d2a1a4440f92df1022345c83693e5080e243a121c10d1986171c07882411e4a222c02a83a9021e091c86c83a32c1200540808fc51f521a442df8243079a3eec20380d3121e280c01989511836049c14988c684830434661810f21b20e8cb0485c7177600540808ec50ad609042f4805307fa3f147d4945d0d2216fc6808631121e28c4275827d127201244308a03005e3d5417e813b1f661b347df43fd820217147e643a3874e171c0868cc3021e436407980f103fe081c08083a30ad6014c1fe88ed1116101c544803104f2020c40f8811116a4054156906c87fb0e9c0868cc30b8e03c40ff8207074615ac0878bbb01de03cc076820d002a0404487803301a6178c29c96031f8a1d7c85291830ffa1edc4458a89118e280c2f583fd102249d426a84830a51178e1d380f103fe081c1d181010c020c042f146018312129404045e39eaa14e47b045c7874e04345dd8303003916c689985a1236915d647589da89e70eac04f881480e301c45848aee874f344c05e89e8867b138c9ec42c58cbe13ca122cf3d020a41da0cdc3870e322f8208bc3a700aa29fa028c4a9074e1b0c017812b048a15d444791252c3e16c40c38189118e1f9409280512782501c0cd86008143171c361802f0b624494b0f87870f0a231c46888c910820282072c0150c4e045a050c575111e086c092940703364f04361812b048a12a401e83a7112e039419e863110c2014430085e312ed014602880a1101d039638c838702da04ac122803d074e22bc45988ad1146))))) (q (q (q (ReplayFast.packedGroup 6 0x583a250d0ff0516186c02c82770d12128420e84bf081e100c87e802d001a42947709065094a41da250c41d09411296071906c8943103c1228ee0890f01640f984bf2c2911d683b8fbd08c30adc18090408803130c1ddc8f52a650ede30e861b2bc90d8622d88f083b7076c986960283a32a3c94b8f10804318741e786bb0baa4e3c02c827703a20c0c182852909aa0d841868261076e3f147df8f551f6e00848c143b79fa20adc82c430d9f6a40ec7b5830d20850d861dd846a83a319e430e83cf0d9e17549c780590c2e54bc0e8830311bd0d663a9895f0ef6313426b434d815e4cda19ec96916150c7606f815a85bb0b0c16e89f8860f4c645ca40a99eaa3dec15b8f6a80a302a4028419b8152066a16ac0a917c1028605480a0851302a4144429781520a5a169c0a90c5102c605480b0858302a442141f9815207e215ec0a9104d0a66054883884c702a449741db91be076c9c3426184c22c6c7db4261807e00ec7b641c193c6070210fc11f024203cc001421781aa550c001811e83bf077c094418d831a18dc5278c65163a466c3c5891f03de4bba0fbcca716562f1c62f87eb14aa07bc31c40a9815226b20d3c4af067904fe50285d52ada085c2dd40c18baa1d4caf240a9882e03042a480c105a602a2060c56f0ada326c2f682990a9e15b464480a9082a10042b680c1029e2dfa060c0c103ee34dc6bb8d830b922432060c305018102a669b80c1015226c41838835056a2672054c1f704c6262c2e480c1015225fc69b856f096a04fc4bc84a5043e09844c3413f84c6262c09f89a3034e25ec06080a912fe12d40fb86d3076e138c9e38422834f34dc0fb8039034d04fe06080a912fe12d469b81f704c6262c2ea813f094a25e43a9938f0f560aec41a413f81821754054897f096a34dc0fb82631316172436985730ade087c4c38baf278e009409f848707e6282c3ea85bb09ae17cc27d4263818202a44bf86d304c6268c25a87552791098e0fb85c31a6e10244868986815334dc0fb849f08ea23e447d88e1119a3724054898a845b1e9c15e80370d4e1a843a984a0815302a4204898683ef08b42b9856f03ee11642a48c7a83ef17b42b680c10582098c6b78d37178e06e471287ab194e15cc63e822d082a116c22e81f71c8d0b4e2b9856f08b231ea160c40f045b34dc11689a6853315bc2b68bc70a922f12116c41b045a262a131cded22d6030210bc63b042d03064d680c1082e34da130c53b190d08b615c899c8183030415c8d8e83ef193c0638b348183030470541a7834e460a060c41b018210544d340c18182383c2e6890d03ed087e05488dd26e9080602c84d0834f44ac9d041a38ed257320adc229223103362379306804703340118bfa823b020c0914023802a322c290811d004608b41128b8c80472de400a85212bf622fc49b811d07263054644815b2016154c63b842f0cce008c27f85011afe180c3909617191d056e64495fb117624d4460868502b6323c34287f5063a48ac6448925003e46a43ba85671782475499483751355056e1b39359043e321a08ec521019a305407881a3034e04741128b78823b0054afd88bf126e2de408e8c770cce119c2ae815b191e29a432795e6823b57ec45d8883117a212411b8393190a31dc333820124d201cc233811d017a1574a248c8f133e193c160827f12a9080627f8ab32b41069e00a8c8a8347118411b834c819b148460a81a3019a1b8c00a8c8b16f21fd44cc88bd11462594190832d18522de464692d72ad24e32066c3210c1e32ec00f81a706ae0d941ac8cb1178230fc0668982834f183c65d867f0fa61f2c03986e3002a322c6148b7914c213fc90f8b63191209841b08c8e8347305429082dd0346069c100811f04c64c74001801f114d098e307811e8403007416e8521182a069c0d180f104ee022c04681130c1e4c7465d8e1f29fe524c0018a1b0666279c7fb9079206241740938d1f10e6504a0d3c1a322f6183c8bd808b01e2354411b8cbb1c3e524c3eb87cb07fa1d1c19685288347119c0d181a7088e03c41c9801d011a183c08a811919760b5433f801f08d6208414c8a110dad069e0d3822f034603c410094ff231e119c2238ef319110806078860f28a9069e07881a7040209941b985b30a6508061b980f105aa0a6465d87d3034e08bc1a8813d13ce00720d1c0f107260d5c1318531133e08042d981a301160072131c35701e2094c133826304ca0b4c0d180cd0c1e4fd20d1c53303460072299c22f0a2a2924184813d00510b4e1b28393133e14cc3ba8357002a2f5c5a08bb10fea08941ce82d3117a007c14d88a30dfa4b5c5ec453386ca272a298ccbb003e2e2a297c01503f60074313452198b20c4460a42b381a20acc15c8f528a334ee40188bce8a0f294414643a7874e14c20c9c3a7032503961d380e489fb0e9c29044eb874e294a0bfc3a702fd0d4e1d3835289330e9c24c438d874e0e3226bc3a70a0d13461d3863c84170e9c105401d874e0072015c3a70055051e1d3814682370e9c08d44a1874e2742249c3a713d9120e1d3879288f30e9c3b041d7874e075a000c3a70001115e1d38a9888970e9c2ca413d874e04f202bc3a700ad10a61d38aae83970e9c0e54407874e21fa1fec3a7137d0fde1d388d4871f0e9c1c743ed874e29621c2c3a70709028e1d380a287c3) (ReplayFast.packedGroup 6 0x9dc4db4345892a131c18ed051008209dc239430d928e21ac4998ec705ff0bdc81842a59e6a06e41819040825b07ec08b87530baa414417f9070822f4144838849f025a07ec76c84ff0c0600f483c85cd0d823ef411f830d0b3e174c18e905d252e3ba496e8117091209e4172904101360a9419f9030863b41e47de86c120a2127c0fd8ed909fe180c18e827704f245648b48ee905ca40c218ed051093e0b32186d07103f641443af82ff9f7a127c94b827723ba4562179c5f3049d0bbe83a88cf20a2461476c42e7a24a41e216ec42110f90b66b1c832d2ad90ace2e9824e8507279c086813c84e716d42bf40ed85ba0b62068c5a70b3e093a05bc2ff049d019615980d11eba0aac7b2405b80ba20b451e4035866e007c01a8041066e09cc7998f1101da52bc04d82771e7a18bc02d92631e6a02dc5c984251e060fac01d8cb711c5016e02080351e7a271405a846b066e09cc799862f0db23cec78885c5050a3c742f4806501da387c22e83f707b60bcc2788333067e3cdcaa38f2a806b103c19b801f066e03b40209263295e0a140328e1f01361b6484f940f114e0ec423580b7084a0fec5ca8b932a120ccc545803500b60ae42df8f9b1f763ecc2f483ab0c5e264440b8fc680b7010413b8fc520da40e4095894710ce0494469805b05cd09ce07694af07fe0fd405b8f3484c73a8c13f8f0884ab2424131424f8c4a000430f42338da210f2108c44b04e501de108867b002a002c164861500020c8c53e86430e920d7403b421780820702108c67b1002067a107d56f23e60a0a105c60d00021cda0f9c447042d076e06a89bc838f4c9408d41b786ea26ea0d8c25512b21efc18a40f581ea44520d5c001026d058e51583a282bf300c6038b1502be2e92042c5c104fe02120a0c73500762174963886b0b2e24cc9c940e38c12010476f40ab80020a3203cc21108d901de1af82a480b31d14198802d9012067a010cc19063a2caa000c07700b2058401680770042016430e8047000211942ad855f0df2093cad04001800201de30e802d00ee02ac5b195a101460084403874703fa157430d861700b2005400581f30fc206ac2dd8a0d041e373403c8017038d02ae30e802d004201dc30b8059050e0a2c055846b060628cc30e802d0042156c02c861700ee0a1c14580ab0a9e1594223846f0ac608ca055c55b16ca005400586f906fa02ac0268751067102ae2ad8b650df20f142598015001654bc2a183f501c501de01680590c3a01dc0558b630146201c898953f035502ae30e80590042185c30d802d017a156c5b284170df2158c205854f01c6159405540e3aa5e13e410688f081572d9400a800b08de11fc2dd87e110120ba427785f715e101de20b8076814711945b140778c3a016401086170c3600b420e80bd002a002c13b86f901462d8cad081f30b1e201cae287472a5e06ac0fe83af13e213ec7c8807728322c3c2ae8ac703122bc2051c0590c3a008430b861b005a50e400a800b0ab62d9420586470b5e11fc86880a3041500b6016802100b242147e0841d270900b601082770f590006000861d16ca008402c8015005900060108059002a0004016c1db270d000601680ab0002005c85280f706c1000630e80e30c3a2d8c055861700b2008401680a309f21f2488783dd0032003430d8015001611a42a78163002a06dc00a800b000206c41a2930d08d5028e10281fd041a0d8405140ab804205040bd80150c3a08340fe80ab005a186c02c86170016038ca97846906b60582119c89906520ba20a0c61d004213dc071c4b716c502ae016845b1cb100b620583b700b200b422883b0805b008430d861d0c2e0054005802d23921914105847f16c500b602c940e804f4234156901e804300b402c80270042105c5474021804e008426180590156105c54540ab8156009c01084c1092a00b402c8277007e1744948885d082e4392055c0270b1201640168021098212ac26184950c3a09847db8fc51eaa3f1c7df83c1118e23dc2bd84d50a55009e02c802d0df20084255861d0156009c071867903e608cc29540e38a9e102ca21940e804f156c00a8e5904ee13042618495059a158c27f854f0aca162c74480bd004e20243c7946f194e1b945e3402784c21be42e89131035654fc487888b077e231c4d2802729a2204426a95a9227615aa055c0210ac6185c02c802d004202ac145861b0c3a038c295856502810bb682992971f7d050600a84ab287252d40558679221a20244e184d50982130c24a84ff04ee002c11d814108720bb41c0833305de2bd494b8b1885df0cfc177864685db09dc4b0830c828321dc0a9840b07e601342dd8a9702820bb2071c059005a008400a90a52b1e1594a1f8338815707cca51402180b200b4b0a8589100e44c42a4855d067202f42af80211782323c64386e515850086b0a85890c3a201c016827700b2163489881ab0aba008419c855f002a038c102953f0156243c7e88ac709523f1a071c589100e07cc2c691310672157c00a943f11ea0eb44d2953309ce3b9a016c487094243fc145861b0c3a016420e84bf081e100c87e800d214a00b429f88a708d604147998f111e62109c11f85cb00aa31dc640828706063c7431185eb0dce1642016c28b00b2164c145802d04ee1a240718fb905723cc2071c0e31f760ae479940e381c6)) (q (ReplayFast.packedGroup 6 0x173c00c90510086012c76c81b522b206242ef888f23a206cc81880090f7a0bdc5aa800d002e223408080d880971154021c01900263dcc0029073094e0b3200cc0131ee63ef40029073008609dc42e886d107e012c76c8019112e410409582fe80973ef42e7800520e6004c7b9804304ee217443589330076129c36c90750e6a0c340b280c12081010e021903105ee0172021cfbd0b9e004c7b9800520e6129c0958043222e20fc435895b10ba3b1c9d6872f20ea1b6420e85d722b2229c01b91d28087004c7b9800520e6225c0208ed8806306e408b4013854a004c02180310599010e13b8041146900c600282a5060a330200cc41b25b9004e1828475000a00dc20d85d3000a33048288fbd03f62adc8ac9296800b00c400c800500620c1417c804a800b004c01884ab000a09dc2d88ae680633dcc00984ab1f7a015401890790da61d5c9e4841d2c1a41da018cfbd00863b64017800504ee004c2378df70b9e217443388691022204c0429075051a145c82e803101221462042c0130956021202acf731f7a001413b905100aa284c43688cf05ce0014050c0010606027e049835880ab3dcc02180a120f206d404f80548143414425481b4812353b494193f927ba1afc35e8733166e199c12a404ba0f240c4361803080333ef487f80130962001413b875f050e14a47fb84d509c60282002c005092a012c00c8085aa7a106c453401980961d7c0029051002612540258019010a41e42548f7316d6189c06891c50a7a13447c688a6810b1d4c105817d1ac608c4313401980260214002849500960064008802502761b747b9809101a24d8c82884a920f20ebc26b40a1a0ba2d2482840858026001424a804b010a122c04885490a4502463af804a810b1d7c5b540198be6138c92583d9003246c42d086db16d61b441d1404b800a012c7b98085013e41e425490510836024204fc0431db241d47de8013277221b40d38011079a0bba042c04b000a3dcc02ad0751f7a171411f8043146a3b6482e8055075200bc009846f1bee4ee413a851910ce21b44348223029a060440888231026203c21880dd014a027c160404b8096011c180888c80970c1483c80130276001424a82f902ce40c4361803109c6155ca15403180863b6483a8fbd277221a4409886d1046219c40885c5006208fc51a801308de37dc82e80b304ea0ea49f893f927ba218421887310e6619ac317863305a500160428043146a00147b980850142012c00984b102760c14180907902ce41042b38c0d01831e2496d40a1808606d2042c043000a3dcc87f90511f7a02141809041056a0aa494b8f35202e45649a3801f01fd02162309076800b010c76c80050ebe004c7de808520a24a5c8ac80c120f2051c0218ed920ee4b7482080a105fd03062fa8247095e1b4c1e785270baa121432a88a4810b12b4a9e811f13c500160218ed9010a061c0c0801308de37dc83a8fbd0182049c88b905d01664ee413a887510ce204494193f9166e0384483890b10620a640028108824f049c818801309c641d40218fbd0182171449981b5095a14a439787571d8e41e2093c01309c6010c24784ad036902160218ed91f7a0d1483c8127010a41d2093c2b70026010c76c802f0182445c0ab812b2062049c1ad8b530dbe092c8ac85f5062e0bdc2dd82f5220a0a6c308435b8956004a15bc0431db200bc0609117068a055c095903120f23ef40218ed9010a41d42e99077056e0bdc82043458182445c0218ed9005e055c095812d85f640c208bc41d1e690306466886b0026010c76c8fbd018241e425786d3022e17749dc90750ea64f5c31387130022082c1188d62822f34bc82840c19f7a233443580431db200bc42e8a3522b21d7c3ae917d20a1004e0218013018241e42628495036a004c0609079099213140968f728183004c02180c11f7a045c2638f7310ba09dc51a915906771d7c3ae41178dc6004c24a804309863dcc08b81b48183004c25f886d119e004c24a80431db24144019917c802741c400990791f7a173c0608f730676219c43588f7126603ba19dc0c11ee63ef400990790086217413b8a3522b21d7c3ae81168183010c76c8fbd018241d49dc80c120ea004c83c907100863b6443688cf054a25b482842a5883611d2060c0431db23ef4009907920e243fc828849d05f240c40608ff70cc2219c47b92430ebe4fba060c01320e241e487f9051093a1b042fa80c0828f174c43840c1a0a23ef419d872f056611d2009c01320e20c147b9849f20a20c0c02ec41d1119004e021801322b2030451a401380263dcc8b582cc802741c43ab847320a2017483a93d70416034400985a90bde135a02ec47320a23ef42e29513083a0a92021c45500ba0b3402e905100863dcc24a84a920f21d5c29484551f7a010c7b9803b03f641d402e9051128e219c408849f20e2183c7fb84d509c644ec82e405d80ba12541bb8091883a229a02ec45500863dcc7de91c120f22174433881103f641d42e2803b0c1e3fdc2f48091288e12b424b85db20ba41dc02e82b720820c3439783d30a51024622a80431ee63ef48e0907910ba21ac499886711ee07ec83a85c520e212fc0774043808602440ee9551028d0246020830520f2024482882770bc241c424e82cc81230c0420c4043808602440218019068a059c1f480411f7a) (q (ReplayFast.packedGroup 6 0x54a09fc0f7088e013c00f80f50dea0bf452180bb13ae197c20d842105ba0f9c157836307022a4c1808303077a0ccc1a08abb0fc6231c0929407205a40bc1218f2a81ef03d42b2804f003e1bd417e80bb088e0754191813e81eb111c02780bb0cae197c00f867901f623c42ac81a925460bf410380f7180a03d42b28bfb0972301c6008a4b162903d64eb801f15260abcac881f88177013c2238214809f111c00f85d3009e2fb40e2815d080a029a027c01f0016195c027803702aa17f4100809f037214ac2968fa101ea2a74028841f080a02ec458413f812e14b45b1963a814f111c053813f042b08545128bed05fa102407d4215888e085209fc447027e08562108410827f1574a59855f014e19240af82fd084218142af806b0aba25840e98a5b2c76241418183011e4e156c12c40a7888e0e3402885990aba007c1498bec80a318fc02882190c4e295c3cb82c880a31aa4020804f000a05542e980a700a210347d48ec91fd608cc13c821e814f0104354800502aa01447908fa91d9240442ff8fea80a30104301809f042a027c02086a9009e00140aa8603027e174c206830104662a24568821f0aa201447618ed5014e3b5a028c2f722c2014421d421f9fa23eac5fc4215827e1f3443e87e305ee0c0455d80511f660aac795420f8bae0bca0fbc44d228907564a1880100b1010e21a8042831b25840fb818d12ea2eda0dec7110ec5010e1368067008505762cc8232812331340de82e0808b0114572406b82ba158c20a84090092083c2c7832903aa0244035420f806e295c1c8863b059203420eac58f06520c7c19585a300d6021402c82fc82bb057402483f9065207020aec4150b1e125402483f906520cac2d18b632c7601ae035800482a3067406e414788ca0012094c5110ab6323a02ec12916620124653851300b904a6653851300ba0ca46538513180e01f408080971db903fe653851328dd035e0008f250275027e04f80d681f30054005874906b9027e004875f01f2027c301813f0372085407f815d0daa04a418440ff88420aba07cc0d70ebe157c537409f813e035e01b8008813f01dc33d8001013e034407f80f901ae0b5c0aa800881ff19ec00088091382055469240f980ee034404f867b000211ac157820102aa06e450a834b15be19b206bc0150016180c6ba8009027e00dc10080d70696442c0a8830881af051c01b4009800200542358bbb01f2522403b81571382002417d80d701fe4a6a06bcbbb08d603e46ba81570012522437c867b07a2000402080d680132eec23580f91aea522433d8077002a50e435a835121c6081c986910b0bea002418440f99776020c06840d788d62eeca44910b03fe03e498e867b15c635d421f92cd0002005440381d5000a1bd43c788cb0796035c4d0420b8ff617543aa8795016d0766181846a827f17643d38421041652cc95685b903b204fc554420b884208b479d8303208e0ad47e1420587660a7a0fcc98f0e5106f62f982b2837317c415941b5802a52f20d3d31b26d905562e986a102a9063e0ec9232830f1d9c0344183a56e537c4a4417d87ee139c9cd41679e063cfc2548f2e81b701f4107403f81b64a62019c033007e3aea013c0271f8d027e04f86a902af105c235409f882a1d7c0688bbb013e5224235409f8ebe027c29793b7263a51ca0a8ca2308010536223821e8277000413e412d840a0e9a00cc01900810096012837c82570b94a104127872609ea091c5d5093101a62828068823b0fc407d411b8c16496208bc921123e2124428818f03da06f2087d19307420124a6c837b1806301c327815e81bb4adc1b492e512dd036649289c9233622dc42b821b139e06744a48183085607e2060c36b0442193c1f787bb1b7102ce08e811e814b1ffc1b887710f5d024607d82fc810b11b45f680048107190432182c880d7289496c86f480bb329ca378c6480b7323c62c8bc10dca321a02ad26d04e21aba025c30300390126025801f002a0ca402a832b0c4e016c18f919323162dc418894890b4e09bc024405b809616b402ac3290082012c00f823508d60db408d404b846a0fe4025940f0106048c20b940e80970ca41fc82350df654ac233810f06560fe411a80150c4e2aa418f93690716012617e806a8033092c00c40439e4a4c4c22140319f6a411c13f94631da1006608980cf0505004e4a7814f04e500262ea824e800b010c7de804920ea00640098f73000a41cc818812b00123b6451a818927722a044368823083a021c0638f348013002483c80190bba40c41e38031092a01047de804920ea004c7b9800520e63b6451a85aa806309dc02490750032004c7b9800520e63ef401d85c500963b6402a81892082251c4368823147a021c01881508097012c004907921be006202ac009060641e2025c00920f2132c00c40498032002483c80050eaa012c91380550d3e1acc00a803704fa006496e90d9114e410414e80490396026202ac0190db23b6400490790096001483980131ee606247de8ff7122a41dc01b84830719012e002907300263dcc00c86d91db2062400490791f7a1d542ee8277050e3fdc48a907705e6417402d90710da62a9200cc0050032004c46c831c8087002417d90788033001483980131ee63b640c488d920a2002483c8fbd0af204b2004c0131ee6001483984a71f7a) (ReplayFast.packedGroup 6 0xcc233801b16c61c3c00e4029865a00cc05692550046119c1948b4304ee103c00d8447020200a405a94f1085e2474491916511ca24dc01b8c63176e2dbc19a804f0c06117462b95a308664b2c9148c3704be0ac412983750b0217ea05ac033015a4954194846718be119c1948447006e0054233802306522d0c09388bf126e22e48b288c111d222f442482770066103c00d84470202274c3018ca516fe2f1c167845d013a31f414884332452310c12f825306ea152c2fd402988ce00546518329088e00a2032c45d18ad00ce2338033002a328c01980230092119c1f2845d08ce47bc0324033809200ca032cb4318be119c22392590cce31f2019c0330046119c5a1844700ca02d422e80bf01760d9c14a8bbe817f258414a8c8281770da408d40b5888e2edc0608c6480cb00541aa8cab088e0192019c467002a00cc3278ca3088e0054630806586ce3bca019cb470046111c5e68a4f18c9008e2b28007045e006c05d837301aa00cc01182c3038e503a019c007016a02ec2ab845d01aa0de41b9837f06ae103c2338447002a01945d68033173501962338447002a01944ba89b30a1e15c448f893516da29943278c6080cb103c2338447002a00cc6e38b6c806701940d18c67006631ba032c7eb0a9a0b4405f828f00ca12a43a740bb816a006c0ed40b5803607741808352814f328c28781cc814302b4003874b07da055a01cc015007216da04ec01516fe317c60c8ca318fa4d0c4cc409b9f8a423484481411ef5025e098899a8123156c9b1408d8bae5792045c811293d00e602d801c8063001c40080f9229900a600a8ca918c2136c5c0401b822a001c00d940e803f001ca07401b881e007c08a8a8f012e07ec00f801b16ce422200dc01f012e02740148031007202440fd880b077e232440988d110de04540208277003642147e2834310ba40e417c8a8a80370ae47e0801b0e6a12f2018c091011500a604b8091003e04640888041011a117401880290117423415c8fc6806326541c2402983f60104048809b0956025c01c801f101602741df88c9102623344998277005207d43978e0d006241f2014c1fb0082024400f80970072202c04e83bf118e204413b80290e5e269426a92970c1e1c047dc402983f604640888041011a022c048809b0956159400f8563012e00e4405809d077e233449980290092279412686f70d761b0427e833f208500a6124851d02fe00a409e824c8137025c01c8091003e07ec405809d077e232440988cd12662344414811902220104046845d08ce092413b8447002a04040118c8b0a5a14949fd82c30cd21cbc197838507fa026c06581b3168602840b283ef0c9e0dac08d8c688143419c8d3908a813b025c08c8111008202340458091003e092424a809d01423b9c275851503be029c15d8b0c814f423424e907e8143092402081110232050c0be80b513cd027624a8097007207ec08c8111008202340458091003e202c12481011f2213ac28a81b3013622a204bc115012e3cbc24a80910082023408a81110232059c79f84eb0392128c24e8f3902fa3cda04bc01f008209dc08a81d081230454035c00703b1017e1438007063e2704882405b8606024c3aa80510baa034412785f10be617bc0918a8508c613d402d855b16c9016e1818051000e237a028c0a10ea6189c00383030011013e33487ed0d39011600a800b080d00ce333851e805708ac3434007800e00ac20d8421041100ae20a8005008a007c0198bed082a001c190802b00a10116019801f17da007c20a84050882001c190804f008a0a3428386808057001c145802b081a236cae34051809e00ac146840d08824e9c340404f800e0cb400f841500160a1c2e982d9012206e4a9d931d2966103405c809c806f30442178c188067007c20d855d29660b640038421005500c68d3905e800f013c2ae8031003e002c01994b3071e00c4027803310060e34028874b0852176c0038037003e19240c784210abe0cac04b821702be25840358301120901460188415000a106c0534033806600c4027855b1f3900ce20d801f00a200c420a83310616189c04b804f0c92201402d854505fa296c18b8033077a09ac46386c3084210242af812503a603ec038896105c6017c42681bb0999016e2af815e80a300c4027810f0062013c2af8549063e52cc313823923260bf41b68210806f156c0274031809e007c32f855f0a9200c40288041006e027c4b08b69037900de02780310842106c2ad855f003e0c0418182f70176013c02880310ab600dc2fe871680a300c4210841b009e156c2af8657003e549c02d8301060602ec1008a9d00a102ee17e871102ce2fea02dc05b009d00c602780312a4e11940aa831f03a9016e11c92cc8063013c23281550a9210842ad855f0cbe007c324804112c201c402d81bd01ea02ec180803081eb2edc5e692a1178902ee03880bb018e213459892a1165102ee578814f04c63bfa035c1791301016e12c805a809f013c20a8004809f102402740598f1a30b2027c0bb009e111c00f80f50dea0bf4521806b0cba195c4eb8a7505fa007c04b805914e606bc134851a80d7111c027801f01ea1bd417e8a430176333432e800b01ee202403581d503e20c641938799141103de027801f01ea1bd417e80bb0cae03dc09f951b05424d140d6823b025a)))) (q (q (ReplayFast.packedGroup 6 0x53c063842c807f111c0108c0708b6320c0709561170900de114839d1182249401b8557179a32b42a48ca704ae153c6474037994201842af81e9179900aeae98c18804302d4002845b000a0cb4015801508ca00845978b2b09b62c02010c00500560e4c010878300d60d9c13b8037000e0dcc23584130e5100de01b802b00421fac00a809500e650bc142803f2ab9025600380cb0f920c84002802b07260cb4010878300d611941b380010d1228bc05582532c96099c132809509fe2d8c5b28a6d2a5e531c04b8025041a11fc07680af0b79025e235909f0b260c0c18090e527562a2a04ac393085e184c616889f16fd00de0158229000a0e4c19680210f0601ac23287eb000e00dc0ad80bd012a0dcc04b40958aca14b404a409780560e4c00280210f0601ac23285570fd60d9c1cb88b91156230449292b32bc100860608001000e025c3e4871d088e00842b380a08043001c065832d00560e4c1d2801512ea2f1c59580c70041028619680610055025e04b8001013b105c05d4097800202ec003802b07260cb403080ad135e159c1ba856301e2585405195fc80c332b407f8b8480570184194802b000202ec035c015088e11940c6402b813a00540308329163a315c070855f0f1e317c027832d18c63194015856518b100ae3f2911b0dd6292c3dc8913057600aa027c22b009e157c62f4061865215740568c11002a2c7406f832d18c61fec0008c5f014208ac2b1850d11ce248c41881090ace213201ac035195615745c08061191601ac19580a680d72e040308c8b014e01842968c8b1702328c28783f90652300c313963a806b2e040308c8b006a328c2878227227a24840e6884900920cac194831f165a32a46018c2f00fa368201acb810a9232742af803518c20cac03540618a9e32742b18cab17020184630856500690186024854f193a15945e4819d00c2156c6518b2d0456158c65587e9092a2a8c553800517da0ee41b595d903ca04cc4ea884f10aa215c328864d09fe24444188949260e0f8c23786c10882306c06f80b112e605a409784d9012e061423b8c9511fe23ec67d8d3d09f205cc2cd83c919521c5412d866f0e6a218a04bc16b170101862ad8ca3165a08ac2a78c9d0ac632ac22392b30aca247c5008bc8806b018401a8c7e80d732a409c8bc906d6086c3f286eb029e545440d40619792086c0ce87eb00c20da495b802311822cb441980e114ce45140c0825c806b01840118b2d044a1fac3c1839314520e6c4608833179222dc492919b194601ac0858075006a031442b8aa3084a152464e8949254206fc0a584f280d7038406f8c7f183611642a4844104263272030c2250fd61e0c1c98a290736230442b89251792111c03084812a1a322c0358ca3122e27243648ca909fe14240e18b9d03de32540a48189188a1c2c1a3847d09a6041c6738b2d000611ea035c06107261e0c2a3848080c32f24030806b193a067406e813880d71524030cca3044a1fac3c1839314520e6c4608925179227242848c95122e32a49ad8c8b017a111c1c180c7165a000c03095e318fe0d1c06c8c9c80c3111c11287eb0f060e4c514839b118222dc4928bc9006a02f40638b2d0006578c8bb8ca326b6245c4e48c8b195213fc2848c95068e34f40668c9c806b1e0c1c98a2909021524651935b0a9e322a00ec01b00064d5200cc01d0007018400d8005006a000c0208285263a03cc0d28019000e05d201ac03500c301ac00c40358032035401a855b21bd00d60208277006a0064024830308e100d62ae80350032010413b8ac90e1e53245b187ac806b006438790de8033006420e8019003600140038035029a0484a0782eb0b3e0c6a01ac007281e0104142801b000a08dc001931d03fe006497880350525006600c800700c202e4a0740618082033c0304019800e07ec590801b000a010413b828504c203dc0878113021a006406782510202219c124916f024a279c19981431dce0bb494b80972055043e0fd800700820a1413b801b000a098407b81010173001c00d8423000a010414282c701720bac98e8d51000504061308b2104a2040482c82a3252d040643688cf2306586207bcfc31f363f147db869119e90186180806081eb1cbc77b40f185420bc41c04083802a002c0418a1e81d7001c35a40e5a63a0212065c00123f5030600080bf800e540a05dc007026d02d62238007035502b6003800109bd0276003809c8143001c223914d0ed5027622d81aa80cb2cac59180eb162d013e10e8229176d00de06f80e1182500ce207800480531f2427284568047006c002401d823e006e003801b060600cc383870f08ce53241a7401b800e00cc011801d015a006c07280290e920fb2014c0230036007418080e500661fe4050837b015a103c2338447088a158c2aa8479244a2dea011c00702ad00761968467005206d419482e9004605c41b2925d118224945a184472ca20cb4233802906520ba4011817106ca00741478033015a00dc65240298652008c2338447002a00a44cb964680530cb400e828f0046119c1948033015a00a465282cf18be00de01b845d013900de5bf80f106420b6c53b8c2c80530cb400e828f0046119c1948b43006602b422394f1085e24844518029006e03c419082db04a6298a014c44729e224748b2842f2596019200ec32d0052) (q (ReplayFast.packedGroup 6 0x3dc27f800500b6180c0008009066220241bc836d01d600fc05c86650046156c2a484910109008e02c80f101da03a41c387190ed21f9416a4009813a000c3af80210012008c2058a430d71008e010810d0212001c403855f0eee02c402a4009821a0274001875f063e00847d089a48007000c33d802300120084015840b148500ae001810b022a027400480050276094c04e8603004202cc06a83570002045c3f58397117a21ec140805b00ee02341988a7305ee0c048439055206a04ac7bb400380120274001805f0055000e0048021013a49b4006811500b602442ad8002805704540048021013a49b435980670396035c1ab8253000a180c00080b301da03545a187eb072a1e8445c916500ca00ac03e922916ed008e40380ea8013027400380090046163c4048005007e107401080b3000203b404e805b1506226c1ab80bd0aa2128c0f080b501e6032c18084d308de153c04c819d24f64c1a011c09d00b6008408a80230ab61074001c3010005008e08a8357000a027400080bd0042045c01880b317ea3004011803f0eb630145258bfb03c2153c5d286e517fd00c608a809d00b6008420e8301006215940014031813a016c08a841d05ee0c047c88001022e001405e80070702030401880d101fe4c74a448cc28183035405a854f018203ca07fca830aa210ec8b080ff111d045e6328ca70fee00da08ac09f01390446010880106460a9a060c6e50131021677380dc80f3240ca7887bf0e7d002e196800a80973d7c072895c80171fe4005856700da0dec025837509fe1fe43af832300f21d0c17e80c1156901e604280e521e60eca005c00b0ebe000403683751572257400f400b8cf6002c088401b9772494400d406d865a157408b811506461c1c162806d0ace1fe400380850ac627dc1958525009622841ea804300f21d0a08bc1150e0e1fe42ce8007160a1dba08ac75f00db001c08b832b022a159c38387f9147e06dc19181190aba1674025821101ca01b208cc70709c21fe451f8117022a133c2b189f70be653d42ae850111bd045e38381e2811f157404740dd80820372018c6790061045600381ce80531f5c0144113850e0cea088c00723f5043e003910e821b001c37c410b800e2702084c0072871041e00d844f18d10406003845e81ff458c44d40a181420bdc04f40f78602027a030cb85180e01f401240038006018201bc003006d03ce001833c81e3000c3d4406580060192076c0030e99004e001801281cb000c072405980060162042c003010903a6001933e80f3000c03c40e780060d32070c0030775002e005816281bb000c0e040d98006278a038c00300e10356001878e81a7000c2d240cf80065312066c003066d032e001830e8193002c54b40c580061332061c00313e503060018a248173000c47a40b580061c92059c0030de902c6001943e815b000c34740ab80161f72053c00b14f1028e00581a08143002c503409980063a2204bc00317d9024e0018098811f000c236404b800608ea024c003164900e60018b1c804b000c598402380062c5200ec0031601006e0018b1e802b000c597400b8016000e00a8003006900661908c328007006411b80070006006c05940198092008c00a802529424c8c11295fb1182249400c84490046005400e8a2700924c8ca50856325fe31da00ec0150046012499194a11326000c00d8197201615945df94f709fe039c0478177003a578c0bd86aa803b34f41a3846f148a31ea00cc0390ac601240118025003a0b3c00a83492646528411295fb1182215c6448019017a543201cc02303e6009400a802300924c8c3fa94a1044a57ec46088bb11060f9445f893718fa199c34b80391912289c1b38a9f153624d442b88bd114621241a4814f2ab6543406e879116262d8c06480c303da066437786e90f721d940c5881906460c546164039802a008c0249323144e0d9ca508225000e15949508c9b003202f415f828f014d009600d8003023e000c01280930072277c0258a20804b03cc001801b2892025c3f980a3004a01245b78bb7168602f42c1891f022e21440a78c59017a01245db854f0ac631744b08cea804b012406780d316de13fc718898d0a1e1c843a08c59004a0282051c0cf01e60124003801b01460fc40748555014f22145dd40a3812e452c4608925014e2cfc97f8bc128de033c06984ff02e2028c56d40a7819e034c8a588c110ae02f41b282df16fa5434a378c8709fe144c2848c9f1922028e39080250e8202861eb86aa812f02f4024800316fe317c68d80cf044a26645e382cf1182215c04b924f1935025e02480031a36317c079801b07e203a429a877f283901ce6ba86410e1101ae0ce8c4a8003105c05d855d0ac600043af852c800300542b38001008210741058563077601867c881c0809f111c002846500c20084011831f17ea2c7462f804f16de01f4039806a812b03440c9405d995a01745c24073a956248c41881a680d70c8c63140618042008c1c9897500d601c40a38c0116562dfc03e8061106222fc1ce8323074901ae4ba8021000a008c0a38c0116562dfc03e845b18fa03847438567194d01868a2800508b631f201bc037166100fe003910c806f00fc00280371002001c00a8061221e1d32030c2290042301c1ce88c1106622f44248b8500fa157c2ad8bcd191e) (ReplayFast.packedGroup 6 0x2594451933d0fea037c030822315620c8461981e702da442412d82890dda15d414b8635132100460308025183e00b46328031088e0044081844107e232840128023137222e41c182230042329c00c82bd033a00ca018c06100620cb46564035991e053c0194031804600b46328021194e27fc01880338abe2f32018c0230c0e00940168c65137222f44b288a3109201d4030807d0032152c1908c330e32079c18992d728b62074682401982da0062016c32900c10086010832b005900be1968060805b31940128023089e25d2010c57d004200c40164021986632b40118025089e15f40178c1f0042094c5ac8b84805f15f4017803189fe0172017c02310760092016c0250046113c65688e71252230c115914b00f231943048325180d007600e8cac801b1c1c3cf8795005a1eac3d38b71000a0034011402d8baa02da000c001009500ae000808e8047000401a40138002004a010c00101c9007e0008c8a803b00040624017800202b200ac001012d004600080c2801b1a4400140098002189a001c00302c20774023830101262eea001c00d21123f14004805b0546423482c80031dc23dec2bb827900223cf42358015031204ac00e4015a24a23444208081018e357a008c00d21123f140018ee11ef6002482c805b211a15dc13c8ffd0ba200440c485df111e06cc81c80b10f7900460018ee100120034844805b211a41647bd8fc50aee09e47fe86b3025640e43de806703ae02c2006c00920b23f1400195111fa1002600680031f8a0024ab890891ef63b84017894710da208c043841d081e0912006c0031f8a0024ab8824121123dec770802f031242144a3840f10ce21b44358869000a204447b882311e624cc4098d1d20ca003484684bf001209048448f7b00063b8401780ef20fe145c2718ffd01ea14a2006c4c50eae0f343108fdb001a09142be855d08a6118c21283dc801300047bd80031dc2016c8468009031242140e2827710ba219c40880330ebe083c08980148013000402d8af70bae000c770840f156e10747fe824500a609e403f40039ef6010400190850012422400880cd20ca09dc3078fc51ffa00ec00f8017128e53b428184dc803f3dec0208003210a002413b82fb0135005e7bd8fc50076183c7fe80410006421400490890022033483282772072251ca7683b50116219a008c04104ee0042004c2770db23f146b590588007000c36c80088007010413b8f7b21123f1401d93bf002e103c001401d85ee40e200bcf7b1f8a010413b80050006033406791c1211a2174433881100c600568328ffd116a100c83640119f8a3f4482c400980062344437905903f63f147bd803d211211544a34003a0b23dec01e9125211a0144844888707790006010800900220cc41fc80150012000c0008021000e007c235859306060db417b8301073e46a400b850b270e03645b283c30e06025401640178012000c00080070a5a103c2c54015802a0fe44048011001200040108007003e11ac547859306060db4180839f21ca2a2c25480d9002e19ec04a8100802f2a74249839912ba13b41014015804200241988011809e004454a831f0012000c01080bb021a027c1ab8fa116ca14ac44d91ea80232a5400480030002008418b83190022034404f85f5011a016c180804d002a3c942fc964b00de4c1421b898508b604740648057015615a46a68ae1157d005600080090006001c53986b9270d004602780ba80130cac4008011033e00440048021000619dc33a80a709fe00540598af8802b00443e9867b02220bf2008c009002219d430a80a30042000c35280050166186433d87d303f61d7c08880a11136027c5418301002a12ec25384b30169005600080070671004604f8003001200443af8615106e011407c8001000e0e042b28501270d0046400836f0002001c041940e801320040874003900e043c05f8603000600242af855d0042004400a855b002e2e0c6318bcb2ab6323200bc7e5002e31645b78039176e2fd4375807d0329005e038873d0dd6037200accad18ca1fc401b4011817e180c001855f08ca1574010810b002a0c7c3828011170a00946418c1f01b630ca00ac55b00420372008c55f0012000c05f860308ca042c2a4801100b6017c18f80170dd62f2c00a8c1d059630c200bc02100822a0a008cb8316ee2df45ae87e50ce21d9c18f819b16c1000e001875f017d000e23285492c7e0084020855b001200142af855d002e02fc00181eb0022008c59f801d16ee2dbc5c28b7d15e2060c08284271de1008e2a4963f0abe1574011803918ca316c5db8c5d00fa061a011c549004201042af855d000e016c01180d3179a2f0c77c8efb0fd61e2494640238042556c0308037193232843d880688013157c2ae802109fe58fc2ad85490012005e5fa8b4f174a2fec603815117fd002601084ff0ab658fc00495a1002e13fc004855b2b420084b1f8549028a258c1984017a23e0cc2004c465100e00240754011933e32145bc8c591782012463b816f25ea0e0c55e400989fe02fc00186150a9200842ad867501ba00249b1871f002212ec24684a70936028c840400988ca156c2af8001000e2b74007805b1f21000e23288070e8e07f42a4855b0002001c04489b5214a54dc006801701222b72000c0210082105c20e811500420274001875f16d6))) (q (ReplayFast.packedGroup 4 0x3e440148072801b0044205841d0ace158c07080b9017a15542ae8005000e000c220801504a603ec194800d002e007c60a81070d261a341b292ed1aae22e40f795f4802b004420e80bd0aaa158c2ae8005000e000c2b38015002e007c349801906ae0dec1ba810728da01ac6ab4019800a000c00f86910ace005c5dd8b7101ce02bc02d8b5b014a0d940834015802210742b3856301c202e42aa8007001b005439c800d1dcd005600a80030f560dd418396070952009a00ac0031eaa02a41568375060e3d8a008c55d000e503c235800506ea0c1c00a4009970a002419680110042007465340098046301c030800906460094011801918ca26e44608833044601840fb8c83180e22e48b288bd114630cc0b681b1183e1a1407e802d00860b6a016c02108b2329a004ccad0012038a00cc01109fe0084653858f00320cbc00ec129195900660108ca70656116400e401180220064011832b026a0094111802306520cac18f8c07195a30cc3049112803300440108ca7004631943fa81910ab600d2008c06100220ca463240118032323c0178cad0046004401289b9117222f44b288a30fea037c1c4807b00c2088c0108ca70a8e0c846508c3303ce05b488489010aea0af42e0819d02b100660178cad004600443348025137222e48b28959117a) (q (ReplayFast.packedGroup 2 0x2e0038005082e1eac2354001800e001420b846b000a103c2b3800b001e192c20b80070f4a1e6c1ba940f151e4394102800109460f841ef83ed09d24e1a006c37b08d5002e002840f1f22002c2964005802210742b3856301c202e42ae8005000e000c00680b500263d5405482ad0f561e941ba8f631dce) (ReplayFast.packedGroup 1 0x1c00180010012193c01140018ac61574002802b000e159c0028417001a111c0058001003e003c1ab8c891de6006a007c007000601b42968b630479)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35622 : (runProg 6 (evenMask 217) (s35622,get4 s35622 0) p35622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h92 h100 h102 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),Z7350,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4158,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z5273 u36 36) u100 100),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2645,(R (R Z6389 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z163 u36 36),Z3527,(R (R Z7556 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R (R Z992 u24 24) u28 28),Z4534,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2113,(R (R Z5766 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u127 Z2849 127),Z6648,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3716,Z353,Z353⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2243,Z5970,Z2243,Z2243⟩,⟨(R u90 Z2998 90),Z6886,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z567,Z3882,Z567,Z567⟩,⟨(R Z1550 u86 86),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2476 u46 46),Z6159,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3175,Z7128,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z7442,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R (R Z4214 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5504,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2695,Z6444,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z206 1),Z3574,Z7736,(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R (R Z4576 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,(R (R Z5782 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2886,Z6712,Z2886,Z2886⟩⟩,⟨⟨(R Z403 u88 88),Z3760,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4855,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2280,Z6024,Z2280,Z2280⟩,⟨(R u127 Z3050 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3998,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u92 Z1645 92),(R Z5056 u76 76),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2527 113),(R Z6211 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u110 Z3217 110),(R Z7181 u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R (R Z7515 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4348,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R (R Z5667 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u113 Z2739 113),Z6551,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3618,Z7796,(R u22 Z250 22)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4640,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u110 Z2174 110),Z5839,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u49 Z2920 49),(R Z6759 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3800,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R Z4914 u76 76),Z1479,Z1479⟩,⟨(R u110 Z2329 110),Z6064,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3097 u28 28),Z6965,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4050 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u38 38),(R (R Z5150 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6264,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R (R Z7534 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z943,Z4468,Z943,Z943⟩,⟨Z2065,(R (R Z5714 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u102 Z2796 102),Z6600,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,Z4698,Z1247,Z1247⟩,⟨Z2214,(R Z5886 u82 82),Z2214,Z2214⟩,⟨Z2961,(R (R Z6804 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z502 90),Z3858,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1509 22),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u110 Z2390 110),(R Z6104 u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3118,(R (R Z7054 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u110 Z717 110),(R Z4108 u76 76),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1817,Z5188,Z1817,Z1817⟩,⟨Z2594,Z6344,Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z7285 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3299 127),Z7374,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4170,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5288,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2665,(R (R Z6394 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R Z167 u36 36),Z3533,(R (R Z7564 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1006,Z4550,Z1006,Z1006⟩,⟨Z2125,(R (R Z5770 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2859,Z6656,Z2859,Z2859⟩⟩,⟨⟨(R Z377 u24 24),Z3722,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4757,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2249,Z5980,Z2249,Z2249⟩,⟨(R u90 Z3006 90),Z6898,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z580,Z3895,Z580,Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5032 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u110 Z2491 110),(R Z6176 u82 82),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3195,Z7134,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R (R Z7490 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4236,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1980,(R (R Z5610 u36 36) u100 100),Z1980,Z1980⟩,⟨(R Z2699 u100 100),Z6507,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z218,Z3579,Z7753,Z218⟩,⟨(R u22 Z1081 22),(R (R Z4580 u36 36) u100 100),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2156,(R (R Z5786 u36 36) u100 100),Z2156,Z2156⟩,⟨Z2897,Z6716,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z411 1),Z3764,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z4863 u36 36) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6035 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3062 127),Z6944,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4006,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5071,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6223 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3221,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R (R Z7520 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4424,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2038,(R (R Z5671 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2753,Z6568,Z2753,Z2753⟩⟩,⟨⟨(R u22 Z264 22),Z3633,Z7817,(R u22 Z264 22)⟩,⟨(R Z1153 u24 24),Z4654,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2178,Z5857,Z2178,Z2178⟩,⟨(R u49 Z2929 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1490,(R Z4920 u76 76),Z1490,Z1490⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6072,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u92 Z3106 92),Z6999,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4072 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1765,(R (R Z5154 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6284,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),(R Z7224 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R (R Z7541 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z960,Z4482,Z960,Z960⟩,⟨(R u102 Z2072 102),Z5734,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3686,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1262 90),Z4708,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2223,Z5918,Z2223,Z2223⟩,⟨Z2971,Z6842,Z2971,Z2971⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨Z1516,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1516,Z1516⟩,⟨(R u110 Z2397 110),(R (R Z6116 u24 24) u88 88),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u63 Z3128 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4118 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),Z5219,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2598 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),(R Z7292 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R (R Z7401 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4178,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1962 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2672 u36 36),(R (R Z6400 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3540,Z7617,(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1025 22),(R (R Z4562 u36 36) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2134,(R (R Z5774 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2871,Z6669,Z2871,Z2871⟩⟩,⟨⟨Z386,Z3733,Z386,Z386⟩,⟨(R Z1362 u28 28),Z4764,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2258,Z5996,Z2258,Z2258⟩,⟨(R u90 Z3011 90),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z589 u28 28),Z3931,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5043 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3203 u46 46),Z7158,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R (R Z7494 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4243,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,(R (R Z5615 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u49 Z2707 49),Z6527,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,Z7766,(R u65 Z227 65)⟩,⟨(R u22 Z1085 22),(R (R Z4587 u36 36) u100 100),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2166,Z5819,Z2166,Z2166⟩,⟨(R Z2907 u88 88),(R Z6731 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3774,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R Z4867 u36 36) u100 100),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2312,Z6043,Z2312,Z2312⟩,⟨Z3073,(R (R Z6950 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z669,Z4020,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6236,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3232 63),(R Z7200 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R (R Z7524 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z888 u26 26),Z4440,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5702,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u22 Z2771 22),Z6576,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z284,Z3641,Z7841,Z284⟩,⟨Z1171,Z4676,Z1171,Z1171⟩,⟨Z2182,Z5863,Z2182,Z2182⟩,⟨(R u113 Z2943 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3830,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1496,(R Z4929 u76 76),Z1496,Z1496⟩,⟨(R u110 Z2380 110),Z6083,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u92 Z3110 92),Z7029,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z708,(R (R (R Z4082 u36 36) u76 76) u100 100),Z708,Z708⟩,⟨(R Z1788 u36 36),Z5168,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2551 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),(R Z7251 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7546 u24 24) u88 88),Z139⟩,⟨Z966,Z4502,Z966,Z966⟩,⟨Z2084,Z5748,Z2084,Z2084⟩,⟨(R u63 Z2826 63),Z6623,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3692,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1271 90),Z4716,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2230,Z5943,Z2230,Z2230⟩,⟨Z2986,Z6851,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z3873,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,(R Z5007 u76 76),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4132,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),Z5254,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2622 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3271 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7406 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z758,Z4186,Z758,Z758⟩,⟨(R u102 Z1966 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2684,Z6424,Z2684,Z2684⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3555,Z7713,(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R (R Z4572 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2139,(R (R Z5778 u36 36) u100 100),Z2139,Z2139⟩,⟨(R Z2882 u24 24),Z6684,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z397,Z3741,Z397,Z397⟩,⟨(R u92 Z1375 92),(R (R Z4828 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2268 u36 36),Z6008,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u63 Z3025 63),(R Z6914 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z3976 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1629 u28 28),(R Z5052 u76 76),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2518 49),(R Z6200 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3212,Z7171,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3408,(R (R Z7499 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R Z4330 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,Z5658,Z2016,Z2016⟩,⟨(R u113 Z2727 113),Z6543,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7782,(R u65 Z239 65)⟩,⟨(R u22 Z1095 22),Z4632,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2170,Z5830,Z2170,Z2170⟩,⟨(R Z2911 u88 88),Z6747,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R Z4908 u76 76),Z1465,Z1465⟩,⟨(R Z2319 u46 46),(R (R Z6048 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3093 u28 28),(R (R Z6954 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z688,Z4032,Z688,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),Z5141,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2539 113),Z6244,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,(R (R Z7529 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z926,Z4456,Z926,Z926⟩,⟨(R u102 Z2058 102),(R (R Z5710 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u102 Z2787 102),Z6591,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3649,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),Z4686,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2193,Z5870,Z2193,Z2193⟩,⟨(R u113 Z2953 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3847,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u22 Z1502 22),(R Z4935 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u110 Z2384 110),Z6095,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3114,(R Z7047 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u110 Z713 110),(R Z4098 u76 76),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1812 u100 100),Z5176,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),Z6328,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),(R Z7256 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z149,Z3508,(R (R Z7551 u24 24) u88 88),Z149⟩,⟨Z973,(R (R Z4514 u36 36) u100 100),Z973,Z973⟩,⟨Z2108,(R (R Z5762 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6635,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4726,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨(R Z2990 u26 26),Z6876,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3878,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1538 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6143,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R (R Z5269 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2633 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),Z7354,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4160,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5274 u36 36) u100 100),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2647,(R (R Z6390 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z164 u36 36),Z3528,(R (R Z7558 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R (R Z995 u24 24) u28 28),Z4538,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2116,(R (R Z5767 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6649,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z360,Z3718,Z360,Z360⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4743 u76 76),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2245,(R (R Z5973 u24 24) u88 88),Z2245,Z2245⟩,⟨(R u90 Z3001 90),(R (R Z6887 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z569,Z3883,Z569,Z569⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2477 u46 46),Z6163,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3177,Z7130,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z7451,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R Z4216 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1973 102),(R (R Z5588 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2696 u100 100),Z6448,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3575,Z7740,(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),(R (R Z4577 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2150,(R (R Z5783 u36 36) u100 100),Z2150,Z2150⟩,⟨Z2888,Z6713,Z2888,Z2888⟩⟩,⟨⟨(R Z404 u88 88),Z3761,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z4860 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2289 u100 100),Z6028,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3056 127),Z6933,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4000,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5062,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),(R Z6212 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3218,(R Z7182 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R (R Z7516 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4352,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R (R Z5668 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u113 Z2744 113),Z6552,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3619,Z7802,(R u22 Z255 22)⟩,⟨Z1129,Z4646,Z1129,Z1129⟩,⟨(R u110 Z2175 110),Z5841,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u49 Z2921 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R Z4917 u76 76),Z1480,Z1480⟩,⟨(R u110 Z2331 110),Z6067,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3099,Z6987,Z3099,Z3099⟩⟩,⟨⟨(R Z696 u46 46),(R Z4052 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u102 Z1755 102),(R (R Z5151 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2544 49),Z6268,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R (R Z7536 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z948,Z4470,Z948,Z948⟩,⟨Z2066,(R (R Z5715 u36 36) u100 100),Z2066,Z2066⟩,⟨(R Z2801 u86 86),Z6603,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3670,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1257 u26 26),Z4700,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2217,Z5890,Z2217,Z2217⟩,⟨Z2965,(R (R Z6805 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z504 90),Z3859,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1510,(R Z4986 u76 76),Z1510,Z1510⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6107,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3124,(R (R Z7068 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z718,(R Z4112 u76 76),Z718,Z718⟩,⟨Z1871,Z5190,Z1871,Z1871⟩,⟨(R u49 Z2595 49),Z6348,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3264,(R Z7286 u82 82),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3300 127),Z7380,(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4172,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5289,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2668 u36 36),(R (R Z6395 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z173,Z3536,(R (R Z7565 u24 24) u88 88),Z173⟩,⟨(R u92 Z1016 92),(R (R Z4557 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2130,(R (R Z5771 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2860,Z6663,Z2860,Z2860⟩⟩,⟨⟨(R Z378 u24 24),Z3724,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1341,(R (R Z4758 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2252,Z5988,Z2252,Z2252⟩,⟨(R u90 Z3007 90),Z6899,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z586 u28 28),Z3902,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5033 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u110 Z2492 110),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R Z3198 u46 46),Z7144,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R (R Z7491 u24 24) u88 88),Z35⟩,⟨(R u15 Z767 15),Z4238,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1981,(R (R Z5611 u36 36) u100 100),Z1981,Z1981⟩,⟨Z2700,Z6511,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7754,(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),(R (R Z4582 u36 36) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u110 Z2163 110),(R (R Z5787 u36 36) u100 100),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z2899,(R (R Z6717 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z4864 u36 36) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6036 u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3063 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4010 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5072,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6227 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u110 Z3222 110),(R Z7191 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R (R Z7521 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4426,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,Z5688,Z2039,Z2039⟩,⟨(R u22 Z2757 22),Z6571,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z269 u38 38),Z3635,Z7822,(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),Z4656,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2179 110),Z5858,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u49 Z2930 49),Z6782,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,⟨Z1491,(R Z4924 u76 76),Z1491,Z1491⟩,⟨(R u110 Z2377 110),Z6076,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u92 Z3107 92),Z7000,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z705,(R Z4074 u76 76),Z705,Z705⟩,⟨Z1783,(R (R Z5155 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2548 49),Z6288,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),(R Z7243 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R (R Z7543 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z961,Z4494,Z961,Z961⟩,⟨Z2076,Z5737,Z2076,Z2076⟩,⟨(R u63 Z2820 63),Z6611,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3689,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),Z4710,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2224,Z5930,Z2224,Z2224⟩,⟨Z2977,Z6843,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),Z3864,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u22 Z1520 22),(R Z4998 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2401,Z6119,Z2401,Z2401⟩,⟨(R u63 Z3139 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4120 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R (R Z5237 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2610 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3268 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R (R Z7402 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4180,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1963 102),(R (R Z5465 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2673 u36 36),Z6408,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z190 u100 100),Z3542,Z7621,(R Z190 u100 100)⟩,⟨(R u22 Z1026 22),(R (R Z4564 u36 36) u100 100),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2135,(R (R Z5775 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2873,Z6672,Z2873,Z2873⟩⟩,⟨⟨Z390,Z3735,Z390,Z390⟩,⟨(R Z1364 u28 28),Z4765,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z5998,Z2261,Z2261⟩,⟨Z3012,(R Z6906 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R Z590 u28 28),Z3955,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1606,(R Z5045 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R Z6184 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3208,Z7160,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,(R (R Z7495 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4244,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,(R (R Z5616 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u49 Z2717 49),Z6536,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7767,(R u65 Z232 65)⟩,⟨(R u22 Z1086 22),(R (R Z4588 u36 36) u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u110 Z2167 110),Z5820,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z2908 u88 88),(R (R Z6734 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z429,Z3787,Z429,Z429⟩,⟨Z1447,Z4879,Z1447,Z1447⟩,⟨Z2313,Z6044,Z2313,Z2313⟩,⟨Z3082,(R (R Z6951 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z671,Z4024,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5128 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6237 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3233 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R (R Z7525 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z917,Z4444,Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),Z5704,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),Z6579,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3642,Z7846,(R u102 Z286 102)⟩,⟨Z1174,Z4678,Z1174,Z1174⟩,⟨Z2186,Z5865,Z2186,Z2186⟩,⟨(R u113 Z2946 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z481,Z3831,Z481,Z481⟩,⟨Z1497,(R Z4930 u76 76),Z1497,Z1497⟩,⟨(R u110 Z2381 110),Z6084,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3111,(R Z7038 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1789 u36 36),Z5169,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2568 113),Z6300,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7252 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R (R Z7547 u24 24) u88 88),Z141⟩,⟨Z967,Z4504,Z967,Z967⟩,⟨Z2104,Z5751,Z2104,Z2104⟩,⟨Z2829,Z6628,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z335 79),Z3694,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,Z4718,Z1280,Z1280⟩,⟨Z2231,Z5950,Z2231,Z2231⟩,⟨(R Z2987 u26 26),Z6866,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z536,Z3874,Z536,Z536⟩,⟨(R u90 Z1532 90),(R Z5008 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4138,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),Z5256,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2623 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R (R Z7408 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4188,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5470 u36 36) u100 100),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2686,Z6428,Z2686,Z2686⟩⟩,⟨⟨Z194,Z3560,Z7725,Z194⟩,⟨Z1064,(R (R Z4573 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2140,(R (R Z5779 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2883 u24 24),Z6685,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z400 u88 88),Z3756,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1376 92),(R (R Z4839 u36 36) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2269,Z6012,Z2269,Z2269⟩,⟨(R u63 Z3037 63),Z6917,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3978,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5053 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),(R Z6203 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u110 Z3213 110),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R (R Z7512 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z810 u76 76),(R (R Z4332 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2022,Z5662,Z2022,Z2022⟩,⟨(R u113 Z2731 113),Z6544,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3615,Z7786,Z244⟩,⟨(R u22 Z1096 22),Z4634,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2171,Z5831,Z2171,Z2171⟩,⟨Z2912,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z4909 u76 76),Z1470,Z1470⟩,⟨(R u110 Z2326 110),Z6052,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3094 u28 28),(R (R Z6956 u24 24) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z692,Z4034,Z692,Z692⟩,⟨(R (R Z1734 u36 36) u38 38),Z5144,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),Z6252,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3460,(R (R Z7530 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z935,Z4460,Z935,Z935⟩,⟨(R u102 Z2059 102),(R (R Z5711 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2790,Z6595,Z2790,Z2790⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨(R Z1180 u88 88),Z4692,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,Z5871,Z2198,Z2198⟩,⟨(R u113 Z2955 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3848,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1503,(R Z4936 u76 76),Z1503,Z1503⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6096,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u92 Z3115 92),(R Z7050 u82 82),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z714,(R Z4100 u76 76),Z714,Z714⟩,⟨(R Z1813 u100 100),Z5177,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),Z6332,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),(R Z7275 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z152,Z3510,(R (R Z7552 u24 24) u88 88),Z152⟩,⟨Z974,(R (R Z4516 u36 36) u100 100),Z974,Z974⟩,⟨Z2109,(R (R Z5763 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u127 Z2841 127),Z6636,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3703,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4728,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2240,(R Z5963 u82 82),Z2240,Z2240⟩,⟨(R Z2991 u26 26),Z6877,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1539 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6144,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,(R (R Z5270 u36 36) u100 100),Z1913,Z1913⟩,⟨(R u113 Z2634 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),Z7355,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4164,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1956 102),(R (R Z5275 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2656,(R (R Z6391 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R Z165 u36 36),Z3530,(R (R Z7559 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R u92 Z1004 92),Z4542,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2121,(R (R Z5768 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u127 Z2852 127),Z6652,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,Z3719,Z366,Z366⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4747 u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2246,(R (R Z5974 u24 24) u88 88),Z2246,Z2246⟩,⟨Z3002,Z6891,Z3002,Z3002⟩⟩,⟨⟨Z574,Z3885,Z574,Z574⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u46 46),Z6168,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3182,Z7131,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z7452,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4224,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R (R Z5598 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2697 u100 100),Z6495,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3577,Z7747,(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),(R (R Z4578 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2151,(R (R Z5784 u36 36) u100 100),Z2151,Z2151⟩,⟨Z2891,(R Z6714 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R Z405 u88 88),Z3762,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u92 Z1425 92),(R (R Z4861 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6031,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3057 127),Z6935,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4002,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,(R (R Z5063 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R Z6215 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u110 Z3219 110),(R Z7183 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,(R (R Z7517 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4356,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R Z5669 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u113 Z2745 113),Z6559,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3620,Z7807,Z258⟩,⟨Z1148,Z4648,Z1148,Z1148⟩,⟨Z2176,Z5848,Z2176,Z2176⟩,⟨(R u49 Z2926 49),Z6768,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R Z4918 u76 76),Z1481,Z1481⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨(R u92 Z3101 92),Z6990,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4056 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u102 Z1756 102),(R (R Z5152 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2545 49),Z6272,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R (R Z7537 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z949,(R (R Z4474 u36 36) u100 100),Z949,Z949⟩,⟨(R u102 Z2070 102),(R (R Z5716 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2806,Z6604,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3680,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),Z4704,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,(R (R Z5898 u24 24) u88 88),Z2218,Z2218⟩,⟨Z2966,Z6834,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z505 90),Z3860,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u22 Z1514 22),(R Z4988 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6108,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u63 Z3126 63),Z7080,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4114 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,Z5192,Z1886,Z1886⟩,⟨(R u49 Z2596 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),(R Z7290 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3316,Z7382,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4174,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1960 102),Z5297,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2670 u36 36),(R (R Z6396 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z179,Z3538,(R (R Z7566 u24 24) u88 88),Z179⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4558 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2131,(R (R Z5772 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2862,Z6667,Z2862,Z2862⟩⟩,⟨⟨Z380,Z3726,Z380,Z380⟩,⟨Z1355,Z4760,Z1355,Z1355⟩,⟨Z2254,Z5992,Z2254,Z2254⟩,⟨(R u90 Z3009 90),Z6900,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z587,Z3903,Z587,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5038 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u110 Z2493 110),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R Z3200 u46 46),Z7152,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R (R Z7492 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4240,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1983,(R (R Z5613 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u49 Z2701 49),Z6512,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,Z7756,(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),(R (R Z4584 u36 36) u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2164,(R (R Z5788 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2902,Z6720,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),Z3771,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z4865 u36 36) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6040,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3068,(R (R Z6948 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4012 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5092 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6228 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u110 Z3223 110),(R Z7192 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3439,(R (R Z7522 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R u22 Z876 22),(R (R Z4430 u36 36) u100 100),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2040,Z5694,Z2040,Z2040⟩,⟨(R u22 Z2762 22),Z6572,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z275,Z3637,Z7832,Z275⟩,⟨Z1167,Z4660,Z1167,Z1167⟩,⟨(R u110 Z2180 110),Z5859,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u49 Z2932 49),Z6783,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,Z3827,Z463,Z463⟩,⟨Z1494,(R Z4925 u76 76),Z1494,Z1494⟩,⟨(R u110 Z2378 110),Z6079,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3108,Z7026,Z3108,Z3108⟩⟩,⟨⟨(R u110 Z706 110),(R Z4076 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1786 u36 36),(R (R Z5156 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R Z7245 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R (R Z7544 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z964,Z4498,Z964,Z964⟩,⟨(R Z2081 u100 100),Z5739,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2821 63),Z6612,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),Z4712,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2225,Z5931,Z2225,Z2225⟩,⟨Z2979,Z6845,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z518 15),Z3866,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),(R Z4999 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6120,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4122,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),Z5243,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2619,(R (R Z6363 u24 24) u88 88),Z2619,Z2619⟩,⟨(R u63 Z3269 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R (R Z7403 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4182,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z5466 u36 36) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2678,Z6416,Z2678,Z2678⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3543,Z7692,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1027 22),(R (R Z4568 u36 36) u100 100),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2136,(R (R Z5776 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2876,Z6679,Z2876,Z2876⟩⟩,⟨⟨Z392,Z3737,Z392,Z392⟩,⟨(R Z1366 u28 28),(R (R Z4774 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2263 u36 36),Z5999,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3018,(R Z6907 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z591 u28 28),Z3971,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5047 u76 76),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2514 49),(R Z6196 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3209 110),Z7161,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R (R Z7496 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4248,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2009,Z5647,Z2009,Z2009⟩,⟨(R u49 Z2718 49),Z6539,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z7768,(R u65 Z237 65)⟩,⟨(R u22 Z1093 22),Z4624,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u110 Z2168 110),Z5824,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z2909 u88 88),Z6738,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3791,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z4898,Z1452,Z1452⟩,⟨(R Z2317 u46 46),(R (R Z6046 u24 24) u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3085,(R (R Z6952 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z676,Z4028,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R (R Z7526 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z922,Z4452,Z922,Z922⟩,⟨(R (R Z2053 u36 36) u38 38),Z5705,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2781,Z6580,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z288 102),Z3644,Z7848,(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),Z4680,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,⟨(R u113 Z2947 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3832,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1499,(R Z4933 u76 76),Z1499,Z1499⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6091,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u92 Z3112 92),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z711,(R Z4092 u76 76),Z711,Z711⟩,⟨Z1808,Z5174,Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6319,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),(R Z7254 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z146,Z3505,(R (R Z7549 u24 24) u88 88),Z146⟩,⟨Z969,Z4510,Z969,Z969⟩,⟨Z2105,Z5752,Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6631,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,Z4720,Z1287,Z1287⟩,⟨Z2236,Z5955,Z2236,Z2236⟩,⟨(R Z2988 u26 26),Z6871,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z3875,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1533 90),(R Z5011 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4140,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1901 102),(R (R Z5258 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2624 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3273 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R (R Z7409 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4204,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z5471 u36 36) u100 100),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2691,Z6439,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z200 1),Z3561,Z7726,(R u1 Z200 1)⟩,⟨Z1069,(R (R Z4574 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2144,(R (R Z5780 u36 36) u100 100),Z2144,Z2144⟩,⟨(R Z2884 u24 24),Z6688,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z401,Z3758,Z401,Z401⟩,⟨Z1393,(R (R Z4849 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2271,Z6022,Z2271,Z2271⟩,⟨(R u127 Z3045 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3982,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5054 u76 76),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2525 113),(R Z6204 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3214,(R Z7177 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R (R Z7513 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z811,Z4340,Z811,Z811⟩,⟨Z2024,(R (R Z5664 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u113 Z2733 113),Z6547,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3616,Z7789,Z247⟩,⟨(R (R u22 Z1097 22) u24 24),Z4636,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2172,Z5833,Z2172,Z2172⟩,⟨(R u49 Z2914 49),(R Z6753 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z4910 u76 76),Z1471,Z1471⟩,⟨(R u110 Z2327 110),Z6058,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R Z3095 u28 28),(R (R Z6957 u24 24) u88 88),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R Z693 u46 46),Z4038,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5146,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2541,Z6256,Z2541,Z2541⟩,⟨(R u63 Z3239 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,(R (R Z7532 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z940,Z4464,Z940,Z940⟩,⟨(R u102 Z2060 102),(R (R Z5712 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 Z2791 102),Z6596,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3661,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨Z2204,Z5872,Z2204,Z2204⟩,⟨(R u113 Z2956 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3849,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1504,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1504,Z1504⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6100,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u92 Z3116 92),(R Z7051 u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4104 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1814 u100 100),Z5179,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2575 113),Z6339,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),(R Z7282 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z158,Z3512,(R (R Z7554 u24 24) u88 88),Z158⟩,⟨Z980,Z4522,Z980,Z980⟩,⟨Z2110,(R (R Z5764 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6643,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1320 90),(R Z4733 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,(R Z5964 u82 82),Z2241,Z2241⟩,⟨Z2992,Z6882,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z3880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1542,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1542,Z1542⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨(R u127 Z3165 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4150 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R (R Z5271 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2635 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3293 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3298 127),Z7357,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),(R (R Z5276 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2658,(R (R Z6392 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R Z166 u36 36),Z3531,(R (R Z7560 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R u92 Z1005 92),Z4546,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2122,(R (R Z5769 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2855,Z6655,Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),Z3721,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1333 90),(R Z4748 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2248,(R (R Z5976 u24 24) u88 88),Z2248,Z2248⟩,⟨(R u90 Z3004 90),Z6895,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5031 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,(R Z6172 u82 82),Z2479,Z2479⟩,⟨Z3188,Z7132,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3365,Z7478,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4232,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,(R (R Z5609 u36 36) u100 100),Z1978,Z1978⟩,⟨(R Z2698 u100 100),Z6500,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,Z7752,(R u1 Z213 1)⟩,⟨Z1075,(R (R Z4579 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2152,(R (R Z5785 u36 36) u100 100),Z2152,Z2152⟩,⟨Z2896,Z6715,Z2896,Z2896⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R u92 Z1427 92),(R (R Z4862 u36 36) u100 100),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2291 u76 76),Z6032,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3061 127),Z6936,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4004,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5069,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6216 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u110 Z3220 110),(R Z7187 u82 82),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,(R (R Z7519 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4360,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2030,(R (R Z5670 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2750,Z6563,Z2750,Z2750⟩⟩,⟨⟨(R u22 Z261 22),Z3632,Z7811,(R u22 Z261 22)⟩,⟨(R Z1151 u24 24),Z4652,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2177,Z5853,Z2177,Z2177⟩,⟨(R u49 Z2927 49),Z6772,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨Z1482,(R Z4919 u76 76),Z1482,Z1482⟩,⟨(R u110 Z2375 110),Z6071,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3105,Z6995,Z3105,Z3105⟩⟩,⟨⟨Z702,(R Z4064 u76 76),Z702,Z702⟩,⟨(R Z1762 u100 100),(R (R Z5153 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2546 49),Z6276,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R (R Z7538 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z950,(R (R Z4476 u36 36) u100 100),Z950,Z950⟩,⟨(R u102 Z2071 102),Z5728,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2814 63),Z6607,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3684,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1260 u26 26),Z4706,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,Z5915,Z2219,Z2219⟩,⟨Z2968,Z6836,Z2968,Z2968⟩⟩,⟨⟨(R Z507 u76 76),Z3861,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u22 Z1515 22),(R Z4990 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z6115 u24 24) u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u63 Z3127 63),Z7081,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4116 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R (R Z5212 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2597 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),(R Z7291 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R (R Z7400 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4176,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5310,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2671 u36 36),(R (R Z6399 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3539,Z7591,(R Z188 u76 76)⟩,⟨Z1023,(R (R Z4560 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2133,(R (R Z5773 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2865,Z6668,Z2865,Z2865⟩⟩,⟨⟨Z383,Z3729,Z383,Z383⟩,⟨Z1356,Z4761,Z1356,Z1356⟩,⟨Z2255,Z5994,Z2255,Z2255⟩,⟨(R u90 Z3010 90),(R Z6901 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z588 u28 28),Z3927,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5040 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2505,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2505,Z2505⟩,⟨(R Z3201 u46 46),Z7157,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,(R (R Z7493 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4242,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1989,(R (R Z5614 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u49 Z2706 49),Z6523,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z7758,(R u65 Z226 65)⟩,⟨(R u22 Z1084 22),(R (R Z4586 u36 36) u100 100),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2165,Z5818,Z2165,Z2165⟩,⟨Z2906,Z6728,Z2906,Z2906⟩⟩,⟨⟨(R u1 Z421 1),Z3773,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 Z1438 92),(R (R Z4866 u36 36) u100 100),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨Z3071,(R (R Z6949 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4018,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5117 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3225,(R Z7195 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R (R Z7523 u24 24) u88 88),Z88⟩,⟨(R u22 Z877 22),(R (R Z4432 u36 36) u100 100),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2050,Z5698,Z2050,Z2050⟩,⟨(R u22 Z2768 22),Z6575,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u102 Z277 102),Z3639,Z7836,(R u102 Z277 102)⟩,⟨Z1168,Z4664,Z1168,Z1168⟩,⟨(R u110 Z2181 110),Z5860,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u113 Z2940 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨Z1495,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6080,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3109,Z7028,Z3109,Z3109⟩⟩,⟨⟨(R u110 Z707 110),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1787 u36 36),Z5167,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2550 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),(R Z7246 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R (R Z7545 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z965,Z4500,Z965,Z965⟩,⟨Z2083,Z5747,Z2083,Z2083⟩,⟨(R u63 Z2824 63),Z6619,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3691,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),Z4714,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2229,Z5934,Z2229,Z2229⟩,⟨Z2982,Z6847,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z519 15),Z3868,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1529,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4124,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R (R Z5248 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2621 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R (R Z7404 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4184,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z5468 u36 36) u100 100),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2680,Z6420,Z2680,Z2680⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3553,Z7704,(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1032 22),(R (R Z4570 u36 36) u100 100),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2138,(R (R Z5777 u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2881 u24 24),Z6683,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z394,Z3739,Z394,Z394⟩,⟨(R u92 Z1369 92),(R (R Z4803 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2264 u36 36),Z6002,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3024 63),(R Z6912 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z3974 u76 76),Z618,Z618⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5051 u76 76),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2515 49),(R Z6199 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u110 Z3211 110),Z7162,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3405,(R (R Z7498 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z4320,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,(R (R Z5653 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3613,Z7781,(R u65 Z238 65)⟩,⟨(R u22 Z1094 22),Z4628,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u110 Z2169 110),Z5828,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z2910 u88 88),Z6742,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3792,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R Z4904 u76 76),Z1464,Z1464⟩,⟨(R Z2318 u46 46),(R (R Z6047 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3092,(R (R Z6953 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z682,Z4030,Z682,Z682⟩,⟨Z1712,(R (R Z5138 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R (R Z7528 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z924,Z4454,Z924,Z924⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5709 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z6584,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3645,Z7852,(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),Z4684,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,Z5869,Z2191,Z2191⟩,⟨(R u113 Z2952 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3842,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R Z4934 u76 76),Z1500,Z1500⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6094,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u92 Z3113 92),(R Z7043 u82 82),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4096 u76 76),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1809,Z5175,Z1809,Z1809⟩,⟨(R u113 Z2570 113),Z6323,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),(R Z7255 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z147,Z3506,(R (R Z7550 u24 24) u88 88),Z147⟩,⟨Z970,Z4512,Z970,Z970⟩,⟨Z2107,(R (R Z5761 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6632,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4724,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2237,Z5956,Z2237,Z2237⟩,⟨(R Z2989 u26 26),Z6873,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z3876,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4142,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1905 102),Z5267,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2632 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3274 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R (R Z7410 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4210,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1969 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2694 u100 100),Z6443,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3572,Z7730,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R (R Z4575 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,(R (R Z5781 u36 36) u100 100),Z2145,Z2145⟩,⟨(R Z2885 u24 24),Z6703,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),Z3759,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4852,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2274,Z6023,Z2274,Z2274⟩,⟨(R u127 Z3049 127),Z6929,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z3992,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u92 Z1644 92),(R Z5055 u76 76),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2526 113),(R Z6207 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 Z3215 110),(R Z7178 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R (R Z7514 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4344,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,(R (R Z5665 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u113 Z2738 113),Z6548,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3617,Z7790,Z249⟩,⟨(R (R u22 Z1100 22) u24 24),Z4638,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u110 Z2173 110),Z5834,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u49 Z2917 49),(R Z6757 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1478,Z1478⟩,⟨(R u110 Z2328 110),Z6063,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3096 u28 28),(R (R Z6958 u24 24) u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z694 u46 46),Z4046,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1736 u36 36),(R (R Z5149 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2542 49),Z6260,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R (R Z7533 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z941,Z4466,Z941,Z941⟩,⟨Z2064,(R (R Z5713 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u102 Z2793 102),Z6597,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3663,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z4696,Z1235,Z1235⟩,⟨Z2212,Z5874,Z2212,Z2212⟩,⟨(R u113 Z2958 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3854,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u22 Z1508 22),(R Z4962 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6103 u82 82),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u92 Z3117 92),(R Z7052 u82 82),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4106 u76 76),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1815 u100 100),Z5187,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2593 u82 82),Z6343,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3261 127),(R Z7284 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z162,Z3514,(R (R Z7555 u24 24) u88 88),Z162⟩,⟨Z986,Z4526,Z986,Z986⟩,⟨Z2112,(R (R Z5765 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6647,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3706,Z349,Z349⟩,⟨(R u90 Z1324 90),(R Z4740 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨(R u90 Z2995 90),(R Z6884 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z562 u76 76),Z3881,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1545 90),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2475 u46 46),Z6148,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3166 127),Z7105,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4152 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1951 102),(R (R Z5272 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2636 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3294 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35622 ok35622)
