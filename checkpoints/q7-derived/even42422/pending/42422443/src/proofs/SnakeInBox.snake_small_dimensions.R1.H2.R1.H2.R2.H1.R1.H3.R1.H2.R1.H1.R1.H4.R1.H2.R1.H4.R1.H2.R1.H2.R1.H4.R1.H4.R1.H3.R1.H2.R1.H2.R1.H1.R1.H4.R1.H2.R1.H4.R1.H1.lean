import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s33189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 111063828348996) (lf 57349)) (node (lf 1564827) (lf 131951059927056) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 1135007169977581622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989885118226436) (lf 3457393) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1515657) (lf 138548935098396) (lf 1515657) (lf 1515657)) (node (lf 131405666967751) (lf 9298140915524447191126) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731785) (lf 963877534184423468) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862459154448) (lf 8043645201829859950636) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14564237461) (lf 1004421475165995044) (lf 14564237461) (lf 14564237461)) (node (lf 2072701) (lf 7453376408669798318116) (lf 2072701) (lf 2072701))) (node (node (lf 12416458901) (lf 136350381572168) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 9150548926545760272430) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 14496235583) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248821441) (lf 7969822200036403380274) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3293511) (lf 114362497499206) (lf 1204363)) (node (lf 10805813393) (lf 927820693310603280) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 1116998268757803072) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 1134992876326420508) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412305) (lf 860277697908342792) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549861) (lf 7674728321559367811092) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 1204243) (lf 1204243)) (node (lf 65424767508531) (lf 8043744281021662281772) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 1004417078058942514) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345000124) (lf 7969939285930133831716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 1080983768276009050) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472877) (lf 12482838586) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218653) (lf 6051198663690790535176) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260685) (lf 9002857885863061717048) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 9003002010946742485066) (lf 4630814725)) (node (lf 1466531) (lf 9150548910053085855760) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 8855446067257749012544) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 9002812825677532119052) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988683) (lf 864780748316999696) (lf 11610988683) (lf 11610988683)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1099000913752653832) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 6936723459416915230756) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 16643981347) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 119858445107246) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769417) (lf 1004418178778546244) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105567) (lf 103365233573926) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 15033172040) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095537232) (lf 93467615510536) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3440927) (lf 7969930289725995352120) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 120960775323736) (lf 9597689991)) (node (lf 11745419399) (lf 6715398554930970476572) (lf 11745419399) (lf 11745419399)) (node (lf 14832771213) (lf 1117015860944044104) (lf 14832771213) (lf 14832771213)) (node (lf 8855513644349823500462) (lf 108861046964236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 1004411578487455764) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018041) (lf 7305739405685070168100) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237139) (lf 105564055601216) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 7896071250339426730030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 1098987173548294214) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067521) (lf 101166478721066) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 95667175669776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 131956428636256) (lf 680003) (lf 680003)) (node (lf 942187) (lf 7305793433487435923464) (lf 942187) (lf 942187)) (node (lf 3326257) (lf 108864268189756) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 90119) (lf 3522881) (lf 9002947964452679057476) (lf 90119)) (node (lf 1826967) (lf 819734301850910736) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 8855446061760190873654) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 120955406614536) (lf 1876165) (lf 1876165))) (node (node (lf 9731907717) (lf 3309941) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 8264979100320919928860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 8855446081551400173658) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 97866467393556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1080958479508570156) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 9298023798844391161900) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482261) (lf 1098983323445657636) (lf 16443482261) (lf 16443482261)) (node (lf 68727329235005) (lf 108862657576996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14564139157) (lf 1008919579315667022) (lf 14564139157) (lf 14564139157)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305051) (lf 1099000919121363032) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 8117477217419641045042) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3457353) (lf 8117540278809540624454) (lf 1597587)) (node (lf 1581217) (lf 1080943082922901520) (lf 1581217) (lf 1581217)) (node (lf 48933703852041) (lf 8265069192104676802624) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974503) (lf 7969732107153134878732) (lf 1974503) (lf 1974503))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 860290892048072712) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 8117459186528457113620) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 13087719478) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 9298122878036193493036) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 972882535221231672) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056891) (lf 8117540260117842952228) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1117015863829921888) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730668) (lf 138550948364346) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16980353181) (lf 6936714436824497684488) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 107764488110136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 115462680232016) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 8855446040869469945872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246155) (lf 9298276011418640646208) (lf 15772246155) (lf 15772246155)) (node (lf 7584211023) (lf 7969822179145682452492) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293082253) (lf 927848735286345744) (lf 95118293082253) (lf 95118293082253)) (node (lf 103365704237220) (lf 783720897994670124) (lf 103365704237220) (lf 103365704237220)) (node (lf 1728595) (lf 1004417075508805644) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466033208) (lf 8117315080136474017828) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1243008891726479364) (lf 16912769148) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 138550143057966) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 13154115652) (lf 15101272279) (lf 15101272279)) (node (lf 2056415) (lf 7969885243834116915238) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 94567664025616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8657575993) (lf 117661569302606) (lf 8657575993) (lf 8657575993)) (node (lf 123709890961617) (lf 6936804508817045258248) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 115461069619256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 8855220867485170778140) (lf 15503515783) (lf 15503515783)) (node (lf 120960239353996) (lf 1135043453861691464) (lf 120960239353996) (lf 120960239353996)) (node (lf 17248952529) (lf 7748569336651822268428) (lf 17248952529) (lf 17248952529))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 136350985551916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443449555) (lf 9932890132) (lf 16443449555) (lf 16443449555)) (node (lf 8389615675) (lf 8117396144929766834212) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 963875884313002048) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 9298023799943902789678) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 945870277333106768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969249) (lf 103365502009386) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 7895990169053459496976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 138554572243056) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 114361826410556) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 120959433146436) (lf 1106053)) (node (lf 1318945) (lf 864770298124697616) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369543845) (lf 6789068428839538032652) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 7896071240443822080028) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 9298276025712291807322) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675407238955417700) (lf 7748461254658811691028) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 114909770817677) (lf 1135014320024813612) (lf 114909770817677) (lf 114909770817677)) (node (lf 837769598262853778) (lf 1008900880974020652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269854691476) (lf 909818390569893926) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139105067245757) (lf 7969903257133114802212) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828750302433935496) (lf 1008923975214694486) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570745373) (lf 9298276001523035996206) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853149) (lf 16376389748) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 118759201898546) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 9003002008747719229510) (lf 1409359877)) (node (lf 15101075617) (lf 8043708236831480463376) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 8043744292016778559552) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 7674593209172499939340) (lf 2040037) (lf 2040037))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 9150566931048665137180) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716465226540187664) (lf 1004411577682149384) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130775) (lf 8117504222524730900500) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1597512) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9150666019036560490540) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 12819333180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007727) (lf 9003001990056021557284) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 6346382602065745772560) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898615964) (lf 119859653066816) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 778327) (lf 7969732104954111623176) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 7969885253729721565240) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 9002983999846767853648) (lf 11074183301)) (node (lf 15369347237) (lf 9298275985030361579536) (lf 15369347237) (lf 15369347237)) (node (lf 14027415749) (lf 1080977167783411784) (lf 14027415749) (lf 14027415749)) (node (lf 16175194343) (lf 7969840193544191967244) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 1080953530431176720) (lf 10537246853) (lf 10537246853)) (node (lf 103365704188044) (lf 8855220876281263800364) (lf 103365704188044) (lf 103365704188044)) (node (lf 12470512453668770955282) (lf 1004392886789505044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554777) (lf 7674611236765148987428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312403) (lf 1080963977066709046) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 8855256906177794457646) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1004417079401119814) (lf 16711885015) (lf 16711885015)) (node (lf 2023615) (lf 114360350015526) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 774698305577123856) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 136353267253326) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8302034753247350751392) (lf 7969822176946659196936) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326245) (lf 120958627840056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 105563585773596) (lf 11208532105) (lf 11208532105)) (node (lf 44535523139655) (lf 8265123242996786741326) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 9002947933666353479692) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 837764099630121004) (lf 13892968591) (lf 13892968591)) (node (lf 7583686701) (lf 7600878308063751618604) (lf 7583686701) (lf 7583686701)) (node (lf 14832787605) (lf 1004400584444756004) (lf 14832787605) (lf 14832787605)) (node (lf 16980599003) (lf 7453331372673524531236) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 1080969474624847936) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1080959575597318190) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 990906273606893648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 7969930282029413957674) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 100065222246416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 7600923349557583544374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990887) (lf 8117459179931387346952) (lf 1990887) (lf 1990887)) (node (lf 3211577) (lf 118759872987196) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 111063962566726) (lf 1597573)) (node (lf 4362346513) (lf 8265006115321614434320) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 963875879145504832) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892551) (lf 7969660049559096819724) (lf 1892551) (lf 1892551))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 9298023790048298139676) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412361) (lf 9298276037806919712880) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549875) (lf 7674692292762348781588) (lf 16980549875) (lf 16980549875))) (node (node (lf 936828446616682632) (lf 878304193596047406) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061901273685835922) (lf 7896134299634698403884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1004410480452206634) (lf 1761367) (lf 1761367)) (node (lf 141304224522429) (lf 7969930278730879074340) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 972878685320429704) (lf 1117010366271782998) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399599773) (lf 123157516910646) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980386013) (lf 6936606350433440595976) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 7305757431078695960632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 115462277578826) (lf 2483134469)) (node (lf 417827) (lf 9298086833846011674640) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 9298122889031309770816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 7969759128750899150860) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743115) (lf 10939924496) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020201997) (lf 9298167905236374257692) (lf 3020201997) (lf 3020201997)) (node (lf 14027448465) (lf 972852292678778888) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 8117540251321749930004) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 105564793733166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 909834883244310596) (lf 1777753) (lf 1777753)) (node (lf 115457138689183988937637950) (lf 7453313359374526644262) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 702640711539064848) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 138551351017536) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 6936723444023752441864) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 8117477220718175928376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3211609) (lf 118761349382226) (lf 1105927)) (node (lf 10847144912193109418018) (lf 774704902646890524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13624713357) (lf 1135024762163740744) (lf 13624713357) (lf 13624713357)) (node (lf 16040943791) (lf 7969876222341210996748) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 774708756574732316) (lf 1171471) (lf 1171471)) (node (lf 7449468967) (lf 102266124582956) (lf 7449468967) (lf 7449468967)) (node (lf 16309248211) (lf 1004403881905946644) (lf 16309248211) (lf 16309248211)) (node (lf 141303956283609) (lf 7674647265562168016932) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312389) (lf 981891933633462330) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 7896044228741662457902) (lf 2039993) (lf 2039993)) (node (lf 16711950553) (lf 1004421477447696454) (lf 16711950553) (lf 16711950553)) (node (lf 2105473) (lf 118758396592166) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638221) (lf 8264916043329066860560) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231119008) (lf 138552827412566) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 7674692286165279014920) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 7969876248729490063420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 119857237147676) (lf 1368201) (lf 1368201)) (node (lf 100949364644900102929432590) (lf 9298167932724164952142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 120955675049996) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973577) (lf 94568939323436) (lf 1140973577) (lf 1140973577)) (node (lf 4362444817) (lf 9150404810258172526636) (lf 4362444817) (lf 4362444817)) (node (lf 14832836805) (lf 936838888822538276) (lf 14832836805) (lf 14832836805)) (node (lf 16846250203) (lf 7305793448880598712356) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376969) (lf 117660831105096) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150619963546) (lf 9150512897748741242926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 14093533247) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 134151828045866) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 113259361976336) (lf 1564833) (lf 1564833)) (node (lf 1613957) (lf 9150449851752004452406) (lf 1613957) (lf 1613957)) (node (lf 1925315) (lf 7748569334452799012872) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 7748524331441874059332) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 7748569367438147846212) (lf 90117)) (node (lf 1826971) (lf 136349106503696) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 8265069186607118663734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 115457848393736) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 101166211170440) (lf 7084369465202851627036) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912858267791) (lf 8855446079352376918102) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 8117315071340380995604) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957257) (lf 981891932693938220) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 12819136548) (lf 16443449493) (lf 16443449493)) (node (lf 68727732084829) (lf 7674737337554715590692) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14563942549) (lf 136352529055816) (lf 14563942549) (lf 14563942549)) (node (lf 68723839311931) (lf 9150566940944269787182) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 14497079384) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 7674692309255023198258) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3342663) (lf 9002947965552190685254) (lf 1335435)) (node (lf 12953329821) (lf 963849490866438160) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852101) (lf 1135012667535720512) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 8265069172313467502620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434513) (lf 738665112055087112) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 107762072190996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675923) (lf 1080971124630487086) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8265105209906579554348) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 14966734898) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606779068) (lf 8117513238520078680100) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 123157785346106) (lf 139101174472861) (lf 139101174472861)) (node (lf 2072797) (lf 7231790284410349322248) (lf 2072797) (lf 2072797)) (node (lf 3293453) (lf 7305793459875714990136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 134153975529546) (lf 9463472261)) (node (lf 1351717) (lf 8265123208911926280208) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 9150593972437638709312) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 6936804511016068513804) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 878307490117713936) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059277) (lf 6715398563727063498796) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948497) (lf 1004410478438940684) (lf 16174948497) (lf 16174948497)) (node (lf 66528305946681) (lf 7453232293481722200100) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243008891726479364) (lf 16644333688) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 171528109367350) (lf 123156980039726) (lf 171528109367350) (lf 171528109367350)) (node (lf 12691900407449987498056) (lf 972885278027612228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105535) (lf 7969876236634862157862) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 9150287701274697891856) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 16107044936) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 7231925392399170682888) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490079) (lf 114361557975096) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 9003002018643323879512) (lf 10134560903)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 14832672909) (lf 1135030259721961544) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 9002902897670079692812) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 981891931620196380) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 119858310889516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 936830092729516052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16711884985) (lf 7453313358275015016484) (lf 16711884985) (lf 16711884985))) (node (node (lf 1237127) (lf 107215269199936) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 8265006131814288850990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072629275) (lf 1099000917913403462) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658034801) (lf 7231970447087142141994) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 6715398548333900709904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 136354475212896) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 111063291478076) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 7969939303522319876164) (lf 155655)) (node (lf 1564815) (lf 7896026197850478526480) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 7600923351756606799930) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876133) (lf 9003001974662858768392) (lf 1876133) (lf 1876133))) (node (node (lf 9731907717) (lf 3342709) (lf 9731907717) (lf 9731907717)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717199) (lf 9150593986731289870426) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 6936804515414115024916) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 1080971124496269356) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 927836086473392172) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 1099000915631702052) (lf 16443285653) (lf 16443285653)) (node (lf 114852675792889672658288700) (lf 9002902910864219226148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563942537) (lf 1080977171206242382) (lf 14563942537) (lf 14563942537)) (node (lf 35738221912093) (lf 9298167915131978907694) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218715) (lf 14764728412) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 7748569357542543196210) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 118760544075846) (lf 7158066364012550996100)) (node (lf 1843361) (lf 1116971880478736400) (lf 1843361) (lf 1843361)) (node (lf 12101460473106039095364) (lf 8855365002464456196160) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040039) (lf 8117306059743079727116) (lf 2040039) (lf 2040039))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 9298122869240100470812) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 882810539452432392) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 108861583835156) (lf 7986667575) (lf 7986667575))) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 8855419034664868462636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1004421476508172344) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 118758262374436) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 1117015865977405536) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 12885491776) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 3391763) (lf 7453376419664914595896) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 9002956978249003581520) (lf 10000375941)) (node (lf 1315106069256880132) (lf 9150593946049359642640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206509461643) (lf 963883575726948424) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 101164465455116) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 963877532305375248) (lf 10537279629) (lf 10537279629)) (node (lf 95119165653132) (lf 7895990184446622285868) (lf 95119165653132) (lf 95119165653132)) (node (lf 12470512453668972421186) (lf 9396019212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710259286072) (lf 91270471270436) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 151734483853316) (lf 16913031292) (lf 151734483853316) (lf 151734483853316)) (node (lf 12953526455) (lf 6863008546213539004462) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 14966882372) (lf 16711885015) (lf 16711885015)) (node (lf 2056383) (lf 111061815083046) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 6715389541134645952528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 119860592590926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890961569) (lf 7231952413996934955016) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227941) (lf 8117540271112959230008) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 9150368772665060474908) (lf 100617059360903) (lf 100617059360903)) (node (lf 120959836651660) (lf 8043744299713359953998) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541456) (lf 7969930265536739541004) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706443) (lf 13087637548) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 138550008840236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 14966489108) (lf 14564352149) (lf 14564352149)) (node (lf 8255135803) (lf 101166076067876) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 927837185985019950) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1004418179583852624) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 107763548586026) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615890572) (lf 8264925050528321617936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9002893888271801679880) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 9002947960054632546364) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 9003002007648207601732) (lf 1138821)) (node (lf 2214830097) (lf 7600923328666862616592) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 9298167921729048674362) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 6936642381429482881036) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 8043645193033766928412) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 9150666047623862812768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675407239156768868) (lf 7969822183543728963604) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 114909770817673) (lf 11678277678) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089973376620322978) (lf 1080958476085690412) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098997070428668052) (lf 972868785353195558) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139105067049149) (lf 8117477209723059650596) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 972865490509791368) (lf 1008923977362178134) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557187757) (lf 105565330604086) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353243) (lf 5460866824533992112136) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 120958225186866) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 134153707094086) (lf 2483101701)) (node (lf 303139) (lf 8265069165716397735952) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 8265105220901695832128) (lf 50033081278475) (lf 50033081278475)) (node (lf 2040049) (lf 9002758782482003574796) (lf 2040049) (lf 2040049))) (node (node (lf 9887652990688889487364) (lf 774708755769425936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 9298140883638609985564) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078722576) (lf 909801897895477256) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16712130743) (lf 114359142055956) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 13826023502) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 9298239971626505338924) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 14966816828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007711) (lf 134151425392676) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 778319) (lf 8117306057544056471560) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 108863999754296) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 120960238452816) (lf 13221666949)) (node (lf 1026915284114751620) (lf 6420241642551826022428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832771275) (lf 1117005965339246664) (lf 14832771275) (lf 14832771275)) (node (lf 16175194319) (lf 8117414146134136815628) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988677) (lf 1080971122617221136) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 9150368781461153497132) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 747678908379611156) (lf 14698602707) (lf 14698602707)) (node (lf 16712130777) (lf 7969759141945038684196) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537312389) (lf 1080971125167358006) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 9150404811357684154414) (lf 1581241) (lf 1581241)) (node (lf 16711950553) (lf 1004418178912763974) (lf 16711950553) (lf 16711950553)) (node (lf 1958111) (lf 9002947947960004640806) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186381) (lf 7600833256674315042832) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 138552290541646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191840) (lf 101164197019656) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 134152767569976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368229) (lf 10469572636) (lf 1368229) (lf 1368229)) (node (lf 61028197556295) (lf 8855419053356566134862) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 115458116829196) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 878304193461829676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362461201) (lf 7896026213243641315372) (lf 4362461201) (lf 4362461201)) (node (lf 16443400389) (lf 1004410480049553444) (lf 16443400389) (lf 16443400389)) (node (lf 16980598971) (lf 7674692301558441803812) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659209) (lf 1080971125838446656) (lf 10134659209) (lf 10134659209)) (node (lf 7010609527555859234970) (lf 1116988373153153070) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8191345281055680184474) (lf 13959422032) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050849) (lf 114360618450986) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 102264245534736) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 7896071254737473241142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 108860778528776) (lf 1892547) (lf 1892547)) (node (lf 3309881) (lf 120958896275516) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7748569368537659473990) (lf 1138823)) (node (lf 6509830161) (lf 8855301925681393827856) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 981890277923422272) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892519) (lf 81373255860236) (lf 1892519) (lf 1892519))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 129204361715851) (lf 981870486714122268) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434569) (lf 1564767) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028069) (lf 7969840197942238478356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233932) (lf 864786796906020910) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 8265069181109560524844) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 11409285162) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664395965) (lf 8117504231320823922724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972878685320413320) (lf 1117010368419266646) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 139100906021037) (lf 131953610063926) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304989) (lf 7969624018563054534664) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 7969840217733447778360) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 8117540281008563880010) (lf 4630618117)) (node (lf 1351843) (lf 8043744265628499492880) (lf 1351843) (lf 1351843)) (node (lf 12175328519691862294538) (lf 8265123235300205346880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 93467883945996) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940491) (lf 13087408144) (lf 9731940491) (lf 9731940491)) (node (lf 4094009357) (lf 9150666010240467468316) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353743) (lf 9127583752) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 118757188632596) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 11677532206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1004413780731969604) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105595) (lf 7674674288259443916838) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069837) (lf 7600761199080276983824) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 13825065032) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 7674593206973476683784) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 111063023042616) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 120960372670546) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 7600833263271384809500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832722061) (lf 1008926169741606984) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 107761535320076) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 10940022812) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 105564659515436) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 882786897200971796) (lf 14698569875) (lf 14698569875)) (node (lf 16712114393) (lf 8117369123332002562084) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 990900776048754758) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 120957419880486) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719763613) (lf 8855211853688846254096) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 123159932829786) (lf 565315) (lf 565315)) (node (lf 876645) (lf 7969840191345168711688) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 107764756545596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3162467) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 123155772080156) (lf 12416491657) (lf 12416491657)) (node (lf 114912858300615) (lf 9150666037728258162766) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 134149814779916) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 107213927022636) (lf 1140957193) (lf 1140957193)) (node (lf 7583834157) (lf 864785691287486508) (lf 7583834157) (lf 7583834157)) (node (lf 16443482329) (lf 1004417077119418404) (lf 16443482329) (lf 16443482329)) (node (lf 16846250171) (lf 7674728330355460833316) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563860617) (lf 123158389325896) (lf 14563860617) (lf 14563860617)) (node (lf 9224227823600260169882) (lf 9298086850338686091310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 14093639762) (lf 1810525) (lf 1810525)) (node (lf 17249018049) (lf 6936804531906789441586) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 117657408552976) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 7969930263337716285448) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 7969885260326791331908) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 7969930296323065118788) (lf 155653)) (node (lf 1237135) (lf 138548129792016) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 8117540244724680163336) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907719) (lf 3178869) (lf 9731907719) (lf 9731907719)) (node (lf 1400875) (lf 819740898920677404) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 9298167937122211463254) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699))) (node (node (lf 5436088337) (lf 1008900885470511148) (lf 5436088337) (lf 5436088337)) (node (lf 11289920813158002606098) (lf 8855301941074556616748) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443482309) (lf 11006631972) (lf 16443482309) (lf 16443482309)) (node (lf 68727732084797) (lf 7969885242734605287460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416360585) (lf 963883583041880142) (lf 12416360585) (lf 12416360585)) (node (lf 33539064438813) (lf 9298140893534214635566) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567305453124927516) (lf 14496292952) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3187075) (lf 107764085456946) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3375433) (lf 7969939304621831503942) (lf 1597579)) (node (lf 15100813469) (lf 981863889644355600) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 7896134310629814681664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 8855364982673246896156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 1004392885984198664) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 8855401020266358947884) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 1099000916571226162) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1139548161054572732) (lf 115459727441956) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361555) (lf 1080987066810892384) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 131953878499386) (lf 139100905906333) (lf 139100905906333)) (node (lf 1810589) (lf 81372987424776) (lf 1810589) (lf 1810589)) (node (lf 3326221) (lf 7969876246530466807864) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 7969939310119389642832) (lf 10000343173)) (node (lf 1315075282931302404) (lf 9150566924451595370512) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15772377291) (lf 9298167925027583557696) (lf 15772377291) (lf 15772377291)) (node (lf 1126030764498567338) (lf 7231952416195958210572) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95117487743109) (lf 107212047974416) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 6862972516317008347180) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353681) (lf 1004411577950584844) (lf 132506252353681) (lf 132506252353681)) (node (lf 13872528070710259515480) (lf 7674593222366639472676) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 151734483853330) (lf 16643981379) (lf 151734483853330) (lf 151734483853330)) (node (lf 1405189058732695606) (lf 131953073193006) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1549291054346977352) (lf 1004421477313478724) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056439) (lf 107763280150566) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 9297861653864642740240) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575929) (lf 16643981384) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471084095471648) (lf 7674647250169005228040) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522847) (lf 9002947957855609290808) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 134154915053656) (lf 11208302727)) (node (lf 12282290311) (lf 783712101901647900) (lf 12282290311) (lf 12282290311)) (node (lf 120960239354052) (lf 1117024657037197384) (lf 120960239354052) (lf 120960239354052)) (node (lf 1657395039200723024) (lf 7969903243938975268876) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11745239183) (lf 1008913529384468508) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832836819) (lf 1004417076045676564) (lf 14832836819) (lf 14832836819)) (node (lf 9445854497302812229816) (lf 7748461263454904713252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1499287) (lf 927847087293972544) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 8855301942174068244526) (lf 103916399648939) (lf 103916399648939)) (node (lf 104575551798932480008470554) (lf 13556768842) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658034785) (lf 7674692304856976687146) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 7084333429808762830864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 138553498501216) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7748515291257270468616) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 7969930291925018607676) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 115461874925636) (lf 155659)) (node (lf 1826959) (lf 8855256889685120040976) (lf 1826959) (lf 1826959)) (node (lf 1035945575865442498) (lf 7896071256936496496698) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 96218878664843) (lf 864776895194464284) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 9298167939321234718810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681444) (lf 7231952420594004721684) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 1116987276527599660) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945163411) (lf 963864884029227052) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269854691524) (lf 882796792805621798) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 14020102025499227422780) (lf 7674755351953225105444) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14564139169) (lf 1080977173353726030) (lf 14564139169) (lf 14564139169)) (node (lf 68723839311917) (lf 9150666020136072118318) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810651) (lf 14967079004) (lf 1810651) (lf 1810651)) (node (lf 3318163) (lf 7969930286427460468786) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3162443) (lf 9002983994349209714758) (lf 1089541)) (node (lf 12953329809) (lf 1134986279256653840) (lf 12953329809) (lf 12953329809)) (node (lf 12101460473106039095304) (lf 9150512907644345892928) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081637) (lf 90169349013516) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 4094009387) (lf 8265123215508996046876) (lf 4094009387) (lf 4094009387)) (node (lf 12396716473473078771784) (lf 882780300131205128) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712130803) (lf 9002902902068126203924) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8855446056262632734764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 14966784056) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 9002983975657512042532) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 1117024659922944112) (lf 12550627475) (lf 12550627475)) (node (lf 9298023808194401632412) (lf 113262583201856) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 794719) (lf 7305649318299359805448) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 7674737348549831868472) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3342675) (lf 8117540284307098763344) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 9298167898639304491024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768011) (lf 981897974504865864) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 7231970430594467725324) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 1008895936393117712) (lf 11611021453) (lf 11611021453)) (node (lf 103365704237196) (lf 8043564137036567134252) (lf 103365704237196) (lf 103365704237196)) (node (lf 12470404365078690807826) (lf 14966423564) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710125068344) (lf 6789167521225479897124) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10537312403) (lf 864791194952532022) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 7084369475098456277038) (lf 1515703) (lf 1515703)) (node (lf 1777879) (lf 1098986074036666436) (lf 1777879) (lf 1777879)) (node (lf 2023663) (lf 7748569350945473429542) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 6862963493724590800912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557171361) (lf 123159127523406) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709622460577) (lf 7305739390291907379208) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260709) (lf 118759604551736) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960239304844) (lf 8265105228598277226574) (lf 120960239304844) (lf 120960239304844)) (node (lf 1990771) (lf 8117504218126684389388) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 819749701120606252) (lf 11745222791) (lf 11745222791)) (node (lf 4362461229) (lf 7084369473998944649260) (lf 4362461229) (lf 4362461229)) (node (lf 14832787653) (lf 1099000914557960212) (lf 14832787653) (lf 14832787653)) (node (lf 16980599027) (lf 7231970443788607258660) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 963865983540854830) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 972891875097378896) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657838145) (lf 108863060230186) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 8855220860888101011472) (lf 270359) (lf 270359)) (node (lf 1459221259681833026) (lf 7084387493895012302902) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1876131) (lf 7674737322161552801800) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 115461338054716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 134153572876356) (lf 1204357)) (node (lf 4362346525) (lf 7896071233846752313360) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 9298276008120105762874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 7231790286609372577804) (lf 1958119) (lf 1958119))) (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 8265006121918684200988) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092016033906830) (lf 9298240000213807661152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 8117396136133673811988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 13087653934) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 1116987273641525292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269451923604) (lf 12819152934) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224719069) (lf 111061680865316) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 972878685320429716) (lf 1080981569252753494) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557187741) (lf 12214403126) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832853149) (lf 6051162634893771505672) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 134152364916786) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 114362765934666) (lf 4630585349)) (node (lf 319523) (lf 8855364976076177129488) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 8855401031261475225664) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136355549855972) (lf 6789167508031340363788) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9887652997285959254020) (lf 878296495001272336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 8855446047466539712540) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206735) (lf 1004417075240370184) (lf 15101206735) (lf 15101206735)) (node (lf 16577880279) (lf 8117513229723985657876) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 891820484734795844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 6936741474914936373286) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 6715317483540607893520) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 131954281152576) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 90169080578056) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 7748542339243313807416) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 9003002014245277368400) (lf 13221798021)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 14027415693) (lf 981902372551442504) (lf 14027415693) (lf 14027415693)) (node (lf 16175194287) (lf 103363488743436) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611119757) (lf 1116982327450206224) (lf 11611119757) (lf 11611119757)) (node (lf 3154468903) (lf 9297942734051098345516) (lf 3154468903) (lf 3154468903)) (node (lf 16309215443) (lf 1004393986301149204) (lf 16309215443) (lf 16309215443)) (node (lf 16712130745) (lf 93469494558756) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286293) (lf 1116992774085738550) (lf 1286293) (lf 1286293)) (node (lf 16711688377) (lf 9297978763947629002798) (lf 16711688377) (lf 16711688377)) (node (lf 1843417) (lf 972886383981690950) (lf 1843417) (lf 1843417)) (node (lf 1958079) (lf 7969939287029645459494) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730843) (lf 7895981161854204739600) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 123159664394326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 7231970428395444469768) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 7305793462074738245692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 113260167282716) (lf 12416508041) (lf 12416508041)) (node (lf 43435743043599) (lf 8855446074954330406990) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 8117540246923703418892) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 7583834159) (lf 8264961094718503436332) (lf 7583834159) (lf 7583834159)) (node (lf 14161584277) (lf 891802892548751396) (lf 14161584277) (lf 14161584277)) (node (lf 16846315739) (lf 7969840206738331500580) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376981) (lf 1116999922857476160) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029098) (lf 1135002771931070510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 14966980688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 7969939289228668715050) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 105562780467216) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 8265006136212335362102) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892515) (lf 7969903241739952013320) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 134153036005436) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 7969930297422576746566) (lf 1204359)) (node (lf 6510092321) (lf 9150449830861283524624) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852103) (lf 1008911876090298432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 6567779557548658819084) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 129205167022219) (lf 1008892084880998428) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523123217) (lf 666607518017028104) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980582645) (lf 103364025614356) (lf 16980582645) (lf 16980582645))) (node (node (lf 936836693155233928) (lf 878307492130979886) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772796967) (lf 8855364991469339918380) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 14966669354) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606975708) (lf 114360215797796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 1008926174237950042) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 138550679928886) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980386013) (lf 8117197971152999383048) (lf 16980386013) (lf 16980386013)) (node (lf 3195149) (lf 8117414170323392626744) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 118760812511306) (lf 2483200005)) (node (lf 1368227) (lf 8265105194513416765456) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 9150566950839874437184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 7231925394598193938444) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 878301992559493136) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124849165) (lf 9298239962830412316700) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595473) (lf 14966390792) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577650871) (lf 120956211920916) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 113261375242286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 936856481008582724) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105591) (lf 101166210285606) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569883) (lf 7895909104260166680592) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564859) (lf 14362001480) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 9002920936257845018680) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 9003002015344788996178) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 8855211860285916020764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832771269) (lf 1135026961187029064) (lf 14832771269) (lf 14832771269)) (node (lf 16040911023) (lf 9002893890470824935436) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 13087506460) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971431) (lf 11543314476) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 1004410478975811604) (lf 16309182611) (lf 16309182611)) (node (lf 16712114361) (lf 97867541135396) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691175943) (lf 1080971125435793466) (lf 3691175943) (lf 3691175943)) (node (lf 94902964506261946789871642) (lf 864786790799114286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 13288333382) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 134151559610406) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386137229) (lf 9150359758868735950864) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 131956025983066) (lf 581699) (lf 581699)) (node (lf 942181) (lf 8117414143935113560072) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 7674737350748855124028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188989884648439812) (lf 3285391) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1515685) (lf 131951865233436) (lf 1515685) (lf 1515685)) (node (lf 131405666967755) (lf 8265123247394833252438) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 6789140490831622602772) (lf 16443662515) (lf 16443662515))) (node (node (lf 2214731789) (lf 927836092177694764) (lf 2214731789) (lf 2214731789)) (node (lf 7583670289) (lf 7600923344060025405484) (lf 7583670289) (lf 7583670289)) (node (lf 14832836757) (lf 945846088077295652) (lf 14832836757) (lf 14832836757)) (node (lf 16846119099) (lf 7969876235535350530084) (lf 16846119099) (lf 16846119099))) (node (node (lf 14564139159) (lf 131952334995528) (lf 14564139159) (lf 14564139159)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 14966997074) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952545) (lf 7231952437086679138354) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 927841584031531062) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 8117504215927661133832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 114362363281476) (lf 286725)) (node (lf 1564823) (lf 7084369458605781860368) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 118756383326216) (lf 2007269) (lf 2007269))) (node (node (lf 1122439) (lf 3277173) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 8855256896282189807644) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 9298276023513268551766) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 93468420816916) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 1008913530458210348) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 9150449846254446313516) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832672917) (lf 14966620196) (lf 14832672917) (lf 14832672917)) (node (lf 70926889558109) (lf 8117459195324550135844) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14563844233) (lf 1008919577168183374) (lf 14563844233) (lf 14563844233)) (node (lf 68723570860077) (lf 8855446057362144362542) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305051) (lf 14967046232) (lf 15101305051) (lf 15101305051)) (node (lf 3219847) (lf 7674737345251296985138) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3424585) (lf 115462009143366) (lf 1335443)) (node (lf 1319057) (lf 1008885487811231760) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 8043708263219759530048) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081639) (lf 7748371178268217606156) (lf 16712081639) (lf 16712081639))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 8043744272225569259548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 1004400582565707784) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 7969885233938512265236) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1116999921649516590) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508503) (lf 9150548925446248644652) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1004410481391730744) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609204125884) (lf 9002956954059747770404) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361547) (lf 1080987068958376032) (lf 10537361547) (lf 10537361547)) (node (lf 864795044787617948) (lf 136351925076026) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16980353181) (lf 6567779555349635563528) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 8117450199120411656248) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3227987) (lf 8117513262709334491216) (lf 11074084997)) (node (lf 1315106069726666786) (lf 9298140877041540218896) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 14698504331) (lf 9150666030031676768320) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 7674674273965792755724) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 927831143100301328) (lf 9731940485) (lf 9731940485)) (node (lf 846771849111306380) (lf 7084333445201925619756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1080987069898670224) (lf 1004413776973873164) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 113643749955258445950812216) (lf 7969741127546529169444) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 151734014066692) (lf 16644595832) (lf 151734014066692) (lf 151734014066692)) (node (lf 171531867463734) (lf 136351119769646) (lf 171531867463734) (lf 171531867463734)) (node (lf 1549304248486510664) (lf 13154902084) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056431) (lf 7674737338654227218470) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 6420241635954756255760) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543137) (lf 16912449608) (lf 4362543137) (lf 4362543137)) (node (lf 106390194929471083827036192) (lf 97865662087176) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178789) (lf 7969939296925250109496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 134155183489116) (lf 13355786375)) (node (lf 15503646887) (lf 8264925057125391384604) (lf 15503646887) (lf 15503646887)) (node (lf 114362766885004) (lf 1135039055815114824) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194321) (lf 111060070252556) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892722831) (lf 1080953531236483100) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 131952938975276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352197) (lf 9932627988) (lf 14564352197) (lf 14564352197)) (node (lf 8389615707) (lf 7969822192339821985828) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 927848738507571264) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 9150449847353957941294) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 14966931530) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 7969840210036866383914) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 783705504831881232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 136355548954736) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 7969876220142187741192) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 8117504244514963456060) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 118760409858116) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 9150422809263519252496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 8265006138411358617658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 7600923335263932383260) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 9298239996915272777818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675405039932162148) (lf 7305739396888977145876) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 114908697043081) (lf 1116999921515298860) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213598867) (lf 981879282807144492) (lf 133603213598867) (lf 133603213598867)) (node (lf 990910679371776148) (lf 1004410480183771174) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139105067245789) (lf 7748542328248197529636) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14564139145) (lf 1117005968225271886) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311901) (lf 9298239972726016966702) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353243) (lf 16375513183) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 115460666966066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3244363) (lf 120959567364166) (lf 872488965)) (node (lf 15100813457) (lf 7896134284241535614992) (lf 15100813457) (lf 15100813457)) (node (lf 12101460473106039078920) (lf 9298086860234290741312) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974501) (lf 9002749775282748817420) (lf 1974501) (lf 1974501))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020251149) (lf 8855419025868775440412) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502259728) (lf 1004410478170505224) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 111060607123476) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 9150593961442522431532) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 990896933999181884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056863) (lf 120957285662756) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 1135039060579942512) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429847708) (lf 117660629778496) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 778331) (lf 7674584199774221926408) (lf 778331) (lf 778331)) (node (lf 3195157) (lf 7748524324844804292664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 118761215164496) (lf 13221601413)) (node (lf 11611185285) (lf 9150666003643397701648) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 1008919572671742024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 7674692288364302270476) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 1008913528579162128) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 8264925065921484406828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470512451469747699730) (lf 738671709124853780) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130805) (lf 6936741473815424745508) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220755) (lf 878307492667850806) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 8264961095818015064110) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 1099000917779185732) (lf 15101272279) (lf 15101272279)) (node (lf 2023647) (lf 7969930279830390702118) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 7084324422609508073488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 141300197728417) (lf 131955220676686) (lf 141300197728417) (lf 141300197728417)) (node (lf 9445746397716005191888) (lf 7674674271766769500168) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309861) (lf 9002983986652628320312) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 12416508069) (lf 102265050841116) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 114358605185036) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 878301994438541356) (lf 13892706439) (lf 13892706439)) (node (lf 3154485265) (lf 819749695013699628) (lf 3154485265) (lf 3154485265)) (node (lf 16443482323) (lf 1004393987374891044) (lf 16443482323) (lf 16443482323)) (node (lf 16980599019) (lf 7305757420083579682852) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1008901980485648430) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 1004421478118785104) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050873) (lf 7748569353144496685098) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 188431) (lf 188431)) (node (lf 1459205866317692932) (lf 864791188845625398) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1925351) (lf 7969885227341442498568) (lf 1925351) (lf 1925351)) (node (lf 3178809) (lf 8117540273311982485564) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7969903275824812474438) (lf 1335429)) (node (lf 6509830173) (lf 8043645186436697161744) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 927847081589669952) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023655) (lf 7674512144379207122956) (lf 2023655) (lf 2023655))) (node (node (lf 5033517067) (lf 3506553) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 9150449837458353291292) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 9298276029010826690656) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 101165002326036) (lf 16712114419) (lf 16712114419))) (node (node (lf 7674566190327676371080) (lf 878301994572759086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089973376418857106) (lf 1135001672419442732) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269854576788) (lf 11140849702) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141304224719037) (lf 7748569349845961801764) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972878684649324680) (lf 1080981571400237142) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 139101174472891) (lf 117659958689846) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843421) (lf 6789032397843495747592) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 7231970454783723536440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 9002947967751213940810) (lf 1409392645)) (node (lf 352291) (lf 9150512881256066826256) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 9150548936441364922432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 7674611223571009454092) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094009381) (lf 9150593952646429409308) (lf 4094009381) (lf 4094009381)) (node (lf 16174948559) (lf 1004418174752014344) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 115458653700116) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 14631329882) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 102266258800686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1004411581708681284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 7674647266661679644710) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 136352327729216) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 9002749773083725561864) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 7969903268128231079992) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 134154378182736) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 7084324429206577840156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832722117) (lf 1008923970718318664) (lf 14832722117) (lf 14832722117)) (node (lf 16040943823) (lf 7674728317161321299980) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 1116999919636250640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 100067101294636) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 1004400583371014164) (lf 14430134419) (lf 14430134419)) (node (lf 17249018101) (lf 7453286336677250744356) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220741) (lf 864793393975787578) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 7084387489496965791790) (lf 16711688377) (lf 16711688377)) (node (lf 2040025) (lf 972886377539240006) (lf 2040025) (lf 2040025)) (node (lf 9445859000902036996286) (lf 115459861659686) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 8043555114444149587984) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 131955757547606) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397715736690848) (lf 7305757404690416893960) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309863) (lf 7674728343549600366652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188959098322862084) (lf 3514795) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515687) (lf 117658213859356) (lf 1515687) (lf 1515687)) (node (lf 100949364644900102929465358) (lf 9150593980134220103758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 118756651761676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 878307491996762156) (lf 1140973581) (lf 1140973581)) (node (lf 7583686673) (lf 8855256905078282829868) (lf 7583686673) (lf 7583686673)) (node (lf 16443400341) (lf 1004411579561197604) (lf 16443400341) (lf 16443400341)) (node (lf 16846315707) (lf 103365099356196) (lf 16846315707) (lf 16846315707))) (node (node (lf 14563860629) (lf 1135012670153392192) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150620029082) (lf 8265069182209072152622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 1099000918584492112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 118758665027626) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 9664266256) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 8855301946572114755638) (lf 1876165) (lf 1876165)) (node (lf 1990891) (lf 111059801817096) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 7674737355146901635140) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 8117504250012521594950) (lf 1335431)) (node (lf 1319069) (lf 9298023783451228373008) (lf 1319069) (lf 1319069)) (node (lf 44535120453641) (lf 1080969471201968192) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 1080949679992668188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1004384089891045384) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114405) (lf 7305793440084505690132) (lf 16712114405) (lf 16712114405))) (node (node (lf 936836693155217544) (lf 107214061240366) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772796951) (lf 9150512896649229615148) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 1004410480989077554) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 9002947946860493013028) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959660571) (lf 1008926176385433690) (lf 3959660571) (lf 3959660571)) (node (lf 106115557073053) (lf 105565599039546) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101304989) (lf 76974940848136) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 103366441533496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 120959835799626) (lf 4630683653)) (node (lf 1400995) (lf 8855401004873196158992) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 9298140903429819285568) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 97865930522636) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246859) (lf 837759150552727568) (lf 10537246859) (lf 10537246859)) (node (lf 103915460059301) (lf 9298275991627431346204) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079633) (lf 1098983321566609416) (lf 16175079633) (lf 16175079633)) (node (lf 9150697582724241866934) (lf 134150351650836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 1004417079266902084) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105583) (lf 7674692302657953431590) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521677) (lf 8043483056850111528976) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564855) (lf 14630469704) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 6936741458422261956616) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408159) (lf 7748569360841078079544) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 134154512400466) (lf 4765048839)) (node (lf 12282355879) (lf 95667980976156) (lf 12282355879) (lf 12282355879)) (node (lf 14027366541) (lf 1080987063388209224) (lf 14027366541) (lf 14027366541)) (node (lf 16040714415) (lf 7674737324360576057356) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 113261241024556) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 891794096455729172) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018073) (lf 6936804524210208047140) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 7600923345159537033262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626206978123) (lf 14966898758) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067553) (lf 6936777505910978658346) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 9297933711458680799248) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 136354072559706) (lf 614467) (lf 614467)) (node (lf 942183) (lf 103363220307976) (lf 942183) (lf 942183)) (node (lf 3309873) (lf 7969885255928744820796) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188989885118226438) (lf 3408241) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1351817) (lf 136349911810076) (lf 1351817) (lf 1351817)) (node (lf 114912858300559) (lf 8855419057754612645974) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 7231862348601457147924) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 927848737165393964) (lf 5435957261) (lf 5435957261)) (node (lf 7583834129) (lf 7896071249239915102252) (lf 7583834129) (lf 7583834129)) (node (lf 16443449541) (lf 1004418176631062564) (lf 16443449541) (lf 16443449541)) (node (lf 9298289549712696230074) (lf 107763145932836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805747849) (lf 131954482479176) (lf 10805747849) (lf 10805747849)) (node (lf 35738222026797) (lf 8855401021365870575662) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555816989) (lf 990910671653404760) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 7674674294856513683506) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 123154966773776) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 1008906378532159542) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 114358336749576) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc15142a1847e0a822b8c5b70ae1113e1f3844ea1070904841448f8b76123a246c5bb0919124e2dd8492866f0efc19b433b877e0cea19ec3bf06790dee1de837a86eb0ef41ba4373877a0dca136c23d04d90a9611f82a486230904188431584820c52271c3e909c5104e1f284128a6f16e429b45358b7214d2299c5b90a650cd61df833486730efc19c507f81d241fa18cc24106310c4e1208312862f090418b42a7847e0a9a20ac3e5082910461f28410881b0f94206440f87ca103a297c5b90a5d14c62dc853087a70eec1e943d587760f521e8c3bb07a1174e2da85d28af316dc2bc45758b6e15d22b9c5b70ae515de2db85768ba316d42e845cf8b6a173a2eac5b50ba945e61f29178a28708fc8a151238446448a85bc5b9216d439e12090e6a18f0efc86351979146228438551958c0e1a8a8c9c8850d1d464623082caa31f0a3401547bf8f7e07c28c6c12722c9462e2f886a290ab21dc42a47ed91261fb28c4c28b06e5461e113811ca30b06a40f048898d1e0fcc40a8888a30704948b2518184460f5a8bfc22907ad45f63d98888a2f71d5c170820ea2f301c43128414a2ef03b4074802a87e70f6c1f951758b5a1db42e147bb842e21e40e5880b0f7545ce1138190a2e31bcc1ba45c78b5a171a8b7c6510c9e17f28b6c3bf02ca0cd28b5c6c522d321c4448c8931121459e39e87450e3945961ed803f028e44a41f9516387d20f8c2895161834e02f40f0515f8ee21c7a8aec3e70c8617f21bbc3bd06ed456e0f981fd032145660fd82090321455e8aa8623843e07f40f2461f8c46187c3ab430584720c128aac21f0321454e17b8b66a2a31bcc1bb50eb8ee243aa8a7c77507a91e5e4358796a29b089c0cc514b82ca0cea8a4c3e50c3210421bcc3bd06f1451e1de86f306f145160d481e6a287190c05482a485d30f0417451418776088c1e842538476183c129513f9caa0ab471d507b857641ea89ec2e52277197432c85fc8a8f146c2a343d98f020f6223ec44f08fa11b26cbc0ff0206365a89cc1670a6544de1de86790cfa0dea89ac1f303fa064a899c23b058a44aa40ac86b102944c60f981fd033144be30786a2a25b049c01e824d215f42bc0a347b390d61eca895c04d04a544a640b87b58ffe1ed2893c78104620f5a892c0e50235448e1d191218eea0f5a88fc761079544762d687690956171288dc22d07ad1f6e3ed87c6a233182c77f51178ce604940a383050fc7047c3d646e1a2061dbc3ab45d78f02175a36ac6d50dc21d5a144c0970511047e44d87e28233047c0fb81188baf16d411885d6822f089c0738116a22b3bfc30190148337401c3009056832f065c0fa819a87e304f4271432b876e0caa03cc03507e201e4889c793101d395e01a802f1cad444601a83f0a21f0f9403580f1082944360159087061a0ce2885c5b92112442601581a5041d07262d685c50392441e43787b791461eda882c1670331440e37786ed0bf9440611690ff81ca047287ec3bb07b143ee116811e892316ec0788490a1f31bd426c8574a1ef201c43ac87710e943d61d0871ea1e7012c096802aa1e30594114834b033143be37581a306c143b61de86fb21d7193c3ab459b8b6a166c2e950e984620f62873c687027a0c52872c0e503d708b408a41e983d207cc0f550e38c26017c20250e1814a17d42f985ef054e06b401550df849201ec3e4c7c90f2722743c950dd8caa19aa3c6d0dd0f9e1e3440a86091f4a182c1ed8ee7008217fc1fa50dd8c123e943058ee7008208cc2ff824aa1b7017403e50d98de61d5a86bc7710e3943563c2880ca1a717ac2f28410a1a308a40ca50cf843e0652866c0d703a2075c10750cb86d6083a864c1d9021a035a863c6bd02e20ce2860c09b218120b6416889b1019431607d8dd0a187070c05a50c1813242fe0bf8173041d42f6300803f07e942ee34286fd062d42e60938148849b180c12650b78d7a05c429950b5842e07c42e187bd115221b2859c3e10ce2049c26850b1829242be3e687b190fa1ec2856c6cf0dae1d5a855c4b72153194c33550a783ee07d4174874d0675429632a82e8a1471bc42ba50a19b6a0ae46cf509f813a035a84ec5b50bad426e31a86df8da61b7c3ab50998302425e0ba820e800f001c0029096825b04bc096820e8923197c24842e787820b9a393c5bb0cbe1252392c7250e761c9a83cc24120f1425e33983048fb316ec248478f8f1e1f62410c86b1041206644d882c8f0b1e1440c484988be3c723edc89b0fb5206e0b3820e8f171e2c42447878f0e206a84ac611211d20ce417888d108d1f563ea889d0fc91f7641987dca12722743ea42e387820b8a419c78d1065424630586091c411f4e44d87d2a11f08ec129508d90e61ea644187a8a117088406181e2a11305ac0b7802aa10f05b40b4802aa10b058c0b0802a87af0eec1eb489f8fea22a444f508382620c52840c085011600aa83fc7430e7e0a34173507d85720aac71d507b855e3da283cc1310cfa0c5283bc1f503fa079a83ac1f703fe079a124c2330491248e11e85f1061609b245bc8b712460bcc4695073826200ac2fd8316916f0bd417f88b6a0e31d0c3a0906f80d201b4107506d85ea0bfc4f7506b869a05940cb43ef87b60fba6c9d06b1b2600bc0198e0e9b2741ac6d080391b2541ae0188037007a3652834c21d0795) (ReplayFast.packedGroup 6 0x4372057cbc510ee02bc0ae8be2839708ac2e9415d8ee24732057c877178a1dc48bd8877178a1dc41cd8ba707422edc53f894712860bcc5a386550c5e18a488180af0afe477c5ef85fd088a048e1478644815f1db42d68a7f033e08541d9837d128a25042e2886f10f21edc40481cb039a218c01b80af01ee1ef409181470f5a1ebc3c187f102ba0d1a8f0c0cd23c14816843833a978b2f1443b83a1240e2f9a8fbd205176d43ee06f8478978b2f9c43b83a123ee2eda43bcbeb14fe21dc5f18bc5076243ec908cbe7241f1dfc8f1520d8dfa15e28f1c22923c543ee8dd837d0b061d7c10b85c510de21cc43e88810e1a1cc43324bc5a1f62f9c5e280c58986483205cc0c5017200aa906c0cd233b023c08c4bc5a1f62f9c53f8beb10ee2f8c2c18217140646741d5920d176e1d7c1be894712862f1425385c510f20bcc4048b471136195486e828b067e0b948f5873b04e609e40ff81f7040a0dec16581910262034c8bb520d976e280c5f185830ebe085c1be84970b8a21bc43c82f30f6e20245a3889b067e19548f5828b05ca08140fb821706fa09cc13c82cb032202b40a081cea41714ec904c3fd0d56057c292519d97ce160c3af821706fa1dfc1c98ba7223e46745e2511f8dd2160c3af911ea1f729fc5f5887717c643ec5db82ff1406481e0668bb705fe280c902c2f524072d1c900c0e523ff023c8fec227022943ee1c98ba723fa47fc50180cd011e43ea8ffc393174e1ba42c1875f06fa447c88e51fd8dd2160c3af821706fa125c8e751f582ca0ce243bd1f517ce12fc3be866b21ba1d545a38877176e47ec1798a02a3f71df48fcc597234947d68fa91f3076147d68f98bb723ea47de17f8a02a35319248d451f5845e1304066811b01ca0bd45a351f38f0208c48f151f1802a0c528f7c66b21ba193c13b8281168e3d4408e82d501c20a8c7b951ed8dee06b4187837aa3d70a2c17351e9a1ce0dea8f3c49d178947960da857690ef0d4c43b51e386a643f28f0c4970236039c5e2849b17a1068e0d186eb06c5464e8c98bc4a3bf15ec8eec6990e39476e0d18568a3b30c2419a51d7854e0b2a8eac1f7040a064a8e9ca0323a3129c5e251cfa23e17128e6c4bf0b3a472e11585d4a39316742ea51c7844a445a8e2c6190919470e0d58576a38306842c086e70ad146fe2548bc4a363085c8d851bd97c646ee2528bc4a373087c0aa81e2a36f033408d51b581ca0b9a8d9c6a10e3946c688e91afa20e07328bdc4a1095645ec5f351ada1ee17128d5c6eb0b1e2f7a8d4c0dd08ed469e32483fd08f1469611784c10ba9468e1fe842ca3431954173519f8cbe0b9a8cec5c52327125c8c9519b8aaa174a8c9c4a509322f9c8548bd0a313155484e517ba1562f428a5c78b102544f642191928acf1b9c2b3512d840a066288fc70d10fa21ba1ecc3bb07b1445e2cf85d4a223053c0ca510d8f8221b2031c06100c6083a875c22921f91f0e0f887c2a1d3194c24948898c02222286fc0bf005543363af85830b85432632a82e4a16b1ff443c50a7827a1a1c18b5073878245ea834c04b219911f61f3847c915f0efc88648ad8b5a42d2455c3bf229522a61e0913c87b708e488b41c9842e072203cc3db00f1229e01990de9147090483948a1877a462244ec6ef21d5226e1d9911e912708cc896488d87b64442144c6390511221e3bf866a910707e485348778efa43a2126c03d049921ae02190c8848b08cc122443d87be10f22e2c5ad0b890ffe1ee83fe880b0f74202432d876e0cb212ec23504b9096611a825884b708d412d4257846a095a21cc3df08710d7e1da835e849708cc12542478466091a183c239060d218e1d9906887970ecc1e5480b807e0fba1f6c3db07d90fd61ed83f4899f0f84267440187ba1002201c3dd0805101e1ee840689970f8426544cd87c213322b2c5af0ac915a62d7856888ef16cc23b47bd90161ef2404c80b10111ff640587fc83e321dc0f847b990ee1ee241ec877107920ae43b88628fff21dc41547e18ffe1f823e8c7ff0fa11e963ff87a48f331ffc3cc485d90d621723d1c86b0f45212e435884a9103220c440483b910620ea414c883105121464498850904f224c413412b914604aa43ec8a31141218645188608fef228c3fb47c191521f023c4c8a90f11217e454885e909f22a44274835915220d23fac8a90fe91fa645487e890f721f4443486790fa219a42dc87d10b520fe446883e905f2234417479f911a1e7a42cc89d10b11fc644e87f08bc7226c2f1478391361e0a421c89b10851ce645787388f8b22ac39c47c3915a1ce23e0c8a70e71178e43d85e283e31f0c0f847bd8f8a07c23d5c7c103e11e263de81f082571eac095400f8f12003a3c1c783001d4666227847b08d90d761da835c86c30ed41b04363876a0d8a2b3c5af0acd148e2d885228a4b16c429244798b6611e221bc3df086d10ee1ef843a886b0f7c21a44d187c213422e1c5ad0b8517062d685c0a2eb08748ba5171877a45c2851c5b72145453e1dd914e87b308c41ec51398b7244e28aec23f22b945461de9150a233182488c512b847644aa88ec21b22390fc634383f0a17b0f6c85e459b844a166a869c06721a542ee12090baa1df0ed487750e387ba438a87cc5b721f142961e090a485cb0f0417242eb87820baa24ac5bb09290a7e11f829e8547)) (q (ReplayFast.packedGroup 6 0x37406d8b78a39f1d7c8e75221a2ee0ba28f3d1e709a61d142ba521f87d20f9c2b9521d81aa48660aa81e8a42303c417451f785ee2b4a86fc5a503fa058c0b091b910ee437a195c6ab0655479e26985730a66111c8445111a22206640cb815721094446043808d210a444401551bf887e46fa8f2d1f7107147862a68534a37f1cec39f91bd8aee467e0ff87d8a3370d2487e8b478e7a1cfc5a351178b2e466a5f3c04b01ad2f8e14682e697a320ac3fd4ae984be0b94171874d15d12ede2638a038b1a1cfc39d80f1087e0ba424a857104c609845014b4784be0ba4574c205067529fe31280710825280e2698412928f0e4c91040c9851602be078919e80a301440648227140501460648a03015e251c5f3911b176e014424b8a7f019a2d1a53fc0c9140602bc4a38be722362edc0288497222d251e0648a0300a2251c5db82fb15d229fc5f1822f23c1251e02880af224e46f2064c0c917ce014424b91bf17a2194c4a38be323a31df433551bfa3ce01428c7c225231d46ee37d829306f146c61de9240a33b0114031802aa24b07fc08e4a7fa37601424a3d1d100a103268df8051a33a014453f8221128e2edc89280c9168f2ba41768b4701ca023c08e5125a33a29fc4a38bb700a208840579117823244945a382ed23562ba24a3c05114fe08848ce80af22360f441eb894717ce1cfc57482f1168e039492591009c4b05940ca4beb8562389253fc051233a02bc53f9121176e251c57482ed05f62d1c5f38227222d2f7e151829f0c86479253fca7f17d52f16148925294ff29fc8ce80af128e2ba41c88fe8974f182c895494780a2467405780cd235604624a1c85110e12286430886e80a3280c4508bb700a20be4574405191422edc5018bdf01aa467417f8be705e62d1c5e28beb015e251c4a18051174e0e0c72780fb1bb246ae13f82d097bf22845db8a0314fe0bfc1798be7168e46745e28beb243a2f8c3be90dc978b1dc486e48a1978a02bc4504bc5a422280c5e28a7f243202b4057912717c6489c05782f7168e48845d3912717c6495c88e886d233a02bc7f391b1235606740d0819f24522f7a90cc0af224e2f8c91380af05ee2d1c90f8ba724ae486290fd21f24a207dc1eb5257815e0e248bf8beaa4a3487c14583d3058e09bc1715219815e449c5f1911d10da0bdc5a3919d1c9e3f9c07d8dd923560b1c928827b03ee0f428d5c7f5050a0a2c5d3819f24320d8c8d58beaa44f160c5f58775244d495642791a590da171a8ced1a509864672929c309005548a69148ba6a2371dfc88d525185c609c41635215833e4852927c1a5034e00aa926c1670a7214d28ced19d17cd492e13a82e8a33b46948ce8bb705f60bd45748b4724930334900519da33a469290ac38924294676057822d23394486116912086630cc418a52478352451a90dc73d0e8a1c8a8d2ca03234a02bc923923d176e0be41798ae924922d1a028d21b03ee0142924c0af01aa0b4405785a520ea09cc8525247940646940578be705fe2edc450c353228101460d488a10516486c0f08131058e01448bb52458d6a1d5a921c64d08ed490637b8377247f1a043ab523d844648ee3bf83d684a70144129523980a2423a91bc73f05d148d640388750b8d486e0d4921aa4671bec1bc52318f061f1c124522f851647ac0ff9146a45b067c1c081cca457084c912911f8712447a914c6fd06f146968d28a7ea44b160c3af85c4a2ff1dd48bf5221a2fe487e145873b0e7e0de40ff91eaa34b280c05791a5243e449c5db521f897e487a8d2cbe3140646945db92252441489e057857b0afe1c8c3788bdea44b48745f58771015e251c4a1862f0c52440c911c5a30e454886501921f85fe2f9a90ec76d042602bc1c7858305fe17145f382f905e62ba488f8b47174e195414582e504e60b228d2c2292349486e14591eb0e8e0de290cc583033e46c405680af05fa2ba4166828505ee2d1c1458ba7242f067c90ac6e906c54696057919d86a60f428c7c77d0ba9445e0729215023902be8c780af222e032c8ce518fa34a130c88b481b8b72206a88bd1a5015e445c24b918f17c6474e3be91c6a31f474c88bd1a5015e463c3be8225222e12fc8d2518f815e087c8c752138b8e10bc901c82910e5463e9098a0317c6480c5db82f915d20bcc5a3821b231d47360a9814d0055463e5db876d015e0df406a91cd0b8e21e44048863067e469432a80af128e250c90b8153029a45dc85282e704c2463a90bc1e303fe456c90ac2792149484e2d280aea407483c8d251f790a214928f7c54f2209473629c80af128e250c0aa91b9034a069c89a808d010e00aa8d2cbe7234a02bc06591cd23ed477e0d591b8a39b02bc1cf8ae901960bc490151a597ce280c8e680af073e2f128bdd17705cd21de068815903c502be43b917b015e2f8c8c9c7730b3a4692057c877015e477c5f387712325477e8dd80af90ee02bc8f78bb723be2f9c3b8917b15d2130c86e82ed168d47be43b91df17ce1dc48bd80af045a43f43b884c323dd477e0578ae905f62edc8ef91e2a40f0b8c17486590549477e0578ae910ee1dd417d8bb6a39b0bfc5db517b940621dc8bd8be70ee202bc57482f923c62eda8bdc0af178b0bf457449458c0a01041f6824b018b1f4440b40af815e280c0628bc49283023c11391ff0f5f08140c8415d897e) (ReplayFast.packedGroup 6 0x4e4604e82a2a71f1e64411538d80820fca647cd670aba35f255ecc8f15794e2e02d88a6991f323c2bf8c949a3b0acc68e440388e2100a2b0c45d1aa1003e1ef93890252003a2afc5610abe1f0a9b5c5b90b6e4daa9c4c55d267d4e1e33e938582620c5a9abc67d26ad4e0e023908e8807017c3098402a2fb19c48be90b8801f1e2c0075381a2d21b2a9bfc1df0e3d4a662dc85bb25314df62fb84e2a6674ccc40b451f8b6e16ec28ec0a90c86113a23ac67d062d11ce28f851d08ea11cc3e1537b8036035a9bcc7b11026202a9bbc60f22554dd61b283a8a6e716e42db83f0a2fb45f43484aa78b7216dc2be8583154d203e2a28859101d1e7e3cf8794a6e303348ff536f83da171a9b6c2d504b54dae09984e287e30fa41f8529980ce103a2d0c7730b424a629b4c6fd036a0de28e9c4bf23a54d9e114835721f943663b890d88fc70d3419d4307824a19cc0a387e3060d044e2e68113098d4d9602f825aa6c7178426847a18f621e82425c1270f62051a3f3c84b0fcd4d863788570a6bf1f54183535d81f64d6e04a80b2a6b306340be820ea6af0d9418b53558de61c7a9a9d333109949f635e927ca6a3071453c534fa2960fd29a6c815008218141fa534b83260a040ca53498eda17129a3cd031a8e4d163029306a65b0494857c03d215d1f5608f87c684b34cb43e3824b0bba176418287d504b14cb63e9811f26594d0e3c48800a67f04a499f52ff8c0a010497f53418fa2092299fc67509a14cf61c18adaa6771b8c31a53399012226299ac601007e4cd499bc81707e94cd609293338f6a051a998c55d09a14cbe3c78816a65b09642ef8304a5f32cd497c8b38a60f010498352ffa5fe092298cc3bd077e494297bc0950aba10ea6aac57d1471353617782f916c910e63cd88190871345617b82ff16b932fe0938146995719ac31a4ca19a2a09e410381f904ee064468a827904e632fc6a686031aaa4bdc6558ca1260f092c97fd2ff0f9d4bde65f8d4d0c0600cc1258d4d0066355465f86030f9e20541fa8d469ac309e40cc4d559a2a14040fc827904ee081c0cc4d4d9a2a09cc6814d09840e07e40cc4cbf9a2a09dc10381f904f24bdc65f8d1504ee09e49968d4c997f345413b82791a124cb465f4d099a2a4c1c684841b084e35542818d609a13342430283bf1a2a0f0413982791942186c13680592631342668a82731a12345413b827926593286020803519414cb610381f90a060662995c6db0c694ca64e48ac105e62b6a993c5f70d454c9602e9319a6320fca991c3bd077e0f04990c313062217c400e826ca63f0274153531d877a0f0498dc64301520a9a98cc817262f1e6403e53158c7210e2989c8550a494c46267930f8f16207a986c7c904914c2e42587cea6131d2c10084e709f215d2983c3bf07821896312807104d94c1600d826ca607019c2095301812e18e421d52ff902a0fd297ec4bd02394bee1de83c125cd4be61a0814722fa1a3a97bc50103314bd65da82f316894bce10381f903214bc633e8312a5df0e045d452ed81f602ca3e5c79f0f954bae10381f903254ba65388a6f07062a02973c09d053d101602e8404a5b300f496c52e58aae0654971c50b0dc94b8630c8412a5bf1b0c02852dd8cea04a426752db807a180c96cd0af04954b5e9688248a5ab21ec3e652d38ce61a3a968c7cd10f61a3a967c5570dc943a625e90e8a59b0ed437487c0a5972eac1c18ba098a331449658c4f0946289a965c4ab093e2882628ca2918a2128462f40c580820fb40628248a59308fc11e82e4a47f28f424e8c6c8d0b1a1491f52c797ea2fbc2538a06a58b1ba43864be3805645dc5f152c3807a0912960c77d045e13142ea52bf8d321a8489d52bd85ce0ba414782630bf94aee11581670ba64ae639e8534a56f1a9c29f86c4a56b08bc262877d21394ace0fe8578a487037c92152b182ce064a429c0a30132119a41dc21b01ba496c2e341e7819608840f3472d81ba214c427883b10da11e43969290a55f08a41e852ad8066180c03e92ab8f92092a954c05b006a01f4953d11307dd4a960da86fd0ae94a8e3bc86e4a5430384071802aa3931dcc8e4529f833e1ba41b0529d8736451a94dc75f0afa171294cc2250ba54a5e3bc85970ba54a563b69290a5271cfc83882e8a523086c25385c6a51f1aac0af832ca51b08b41aac3552511485e1c88287242d4a2e2c181cca5131dec87e528789d214da879c09d047e43ca942c217034215fc8d7d1af0b854a0e72582b91dd538660e281c71c314a0679582b91ced49fe1da86e90c921f0293ec1710a6d49ee35386c6a4f304ec09b820ea4ef0ef40d4820e98f706a41bc4c65a4ee31ec63284a318a531ee24e84a918f549de5278a37093628aa929c73b0cd5248e0aa81928663248c19848778b4a21dc929802aa4eb197c07884928657057c1955247873a491a939cc4318421264616527196e612645bc51db8dd6476a937d26f146e1264515526f894e1284629526d8b521c8a935c44f08d549a6076826b05d1499e0a781570055499602180d6a4c7134c299525da4ba06bc18852118cbe484219ec2e3040a0cf292ed0e724ba0c4a930c6410549497e373870ca4bb1a142ba525b88ee496641d8872a4af03541cc9144a4a706940a881e2a4a304c4188524182e214d2914c1670a69489e2aa859a81b7))) (q (q (ReplayFast.packedGroup 6 0x1cfca2c90eb0e9a18c4a118eeaa8d7074c06b545986a65162a34d11914a636d2a33d1191b6a106c78487550ea6197c8a4801b01da51960379463a40e432c17153cfa7a2103400d80ed279e481c1b582e290431f5c41090e2a8b32734305946328b102de1408607016d518e13b82810c0e03d42f385ff0bca44646da8ecb00b601e420d84251e123c7424080b70cc151869dc83b0a1a744648698f2a9dfb3bf4a308dab083236b2a30c421084e3be2a2fd1191b6a109c795545d825a467291ac21d2469516e24080710821516614089c70cbe4f242f291191b6a515c213841b1e563c242a4840ca7934f244e85457946a131c78e54558a9e48a2a29c08f138d3bf66d88efd08363c12a28c41b1e0520961fe91a30a4a213c412544f80e24522a26d1a32897480c2e350d3884610648698f1ca893223c44c87e910120cb40f683ca905320a444a544786d60294903544586d60a92a21c7550ea60c541898367288304d4107543f843a5032a1ec217281950ee102908528730274171543783ee076484f82e2816f02dc900543587fa1492a19c21d0a8248d2a11c05115b60bd41a08ac1280a2b5a05bc5eb0e8e1d4c39f80e5284e508c05b543193920bfc56d542f844e5006a00942d840a0452a15d4270cc250a60739186a84f03948c350f7a2ea43dc43152358eda48d4431542595f60bd4564542388c21c72a10c22d21f9507e02e8078a83b374c07d8e4aa83717242635419960e505e17f89dca21b1bac886541595820bdc4e454138042035aa07c5a30e3902de1d483b103ba077c0ec80b724ed271e4e382f705ea273a4e3cac705fe271a4efc2ff13bd50362a0940ba702171aa02c25f0fc550062f385e50eaa500c08a93c501ca19829fdc6a90d9547c60339148a303128458e4ad5a2d2171a562c221019604524e6c5e70e8e1cfca0586070e3e27341e9860b1dd60f1456d82ad27ee3b5404e82a30cbe0b749ef8bab175a4fec17e89f50936043c78e49cda81617a42f387470e7e1c7c30589cd055a4fdc76a809d27762b5456282fb27f52b563a3873f07ae46041a481f3045a035c8f88376958b502c39f93fb28164fdc17e940e94a7106c78449cda816182c1408db51e661d1c39f871f0bd2500456d89cd16661c241c78f2f0b4a29724e6d40b0e8e1cfc38f860b050236d42f4940115b609dc17a82ff139a294ca028aea94a7179c2f286610546271c56a80e7013a0e3c08a822114a527364e68c7b281a294c1c78ad4939b2734a088ad507062b12a08c0e505c527364ef8383139950063a3873f07ae46041a481f3045a50041bc8377062a005484f8e2d01f62722a07cbb9072229c406589f4a80b0e3c4e4940501962952a06c37903fe0b8aa05c60b1ded50261798ad0a80f02540075401a8023bdaa02d0e501ca2b6c08a838f04422952a01c1f303fe0452a00caeb15b20e0c1c48adb230229529ffc035102e1e6404053fd80ce10429fdcbe9071a0e4453e918117694fe625c8660a1a7434c78453f79dee0aec71650d38902434a9face0d0e1238229f9c149001a02d2986c1a5027d08e6019930c801f08e400752978aa64a5a5f1d2c917c54af689d92bca4a71d1c929447d8c7611f2457c5fb115d1cb624e872c818b1814062483b894220ea198c06d06614a2e10b928aa1bf07d486f53c3842e4f0a9d8c57f27614fc601e824aa1b30ef486c53cb80760fd2949c0ed252546ce2d191b2a34f126c8d3538d8c0a4e3295dc77f21f905b60b693ca8fc705943f1529f8a9e4aea912c389253d47be10b9224851308ac8f74237846e0a22126c2330499218e3b688628bab12d42ea50e981ce43a29f7c1f303fe046a9f6c2b705563d9247ec8fd120a126447c53eb848208fc9f4c3a927cf0ec40d4837aa7cb481c14f53e3888603ac24752418d7a49029f0c6150c2e1d5a9efc60b05054f7604e809905cd40a62e28c51a4b211e2512d3dd18b628942508c4c946b28d46285025835615d280bd029204a157480b53dda7ba129c24e8c70a7bb290c24c8a309247087c49153db9c0a107c81453d98e9a1d1c344916ea7af17cc2f586349bdf37bc212841f1ff537be6f784171bcd4f560fe81f503c528d651a93d5093a12a463a53d5946a28cc24d8a48a7a718ec2274a35894e129424c8a34a7a3187420853cf8eaa1d342dc816f0a6a4f36035820ea797099419d4e6b9852127460e4c03980612745ff4d9b9cd6040c07f8d9a9cd737ec07d8e6aa7930bf417f8afaa61b4c3403b53c78d0a0c5a9e2c5bb01ce083a05bc1fd016d4f0e2bf85c2a75714f49d553c187424482845c6570bf917562c4843f237e17540f981f70aee1d1c3ec40b78442078c84580b721094efe06e84a30c9211e29dec2310f02174a9ddc09d05494ee639f87470e394d9e3bd9366a36f12e4073822d236d4ede11183d48187087c4a0808f018602dc9dad08503214ece3a98741098619aa9d8c1a1275d4a6e10d84a125354ebe10b81cca45b085491653ad85f60bfc4ec53ab8eca49ea9d4c5b50b6e316c54d858318b94cc60939330a74f210c26753a58a364b729d1c67b09c54e8633e86a2a16300f4858824aa73f1d9494253638aba4d8c97b539d8016050a9cdc00107e51f6e119824d0fb60a229ccc03121b54e5e1ce8720a72b07745f3517d838a1c248be52d5a5aa092a9c9c03d028d) (ReplayFast.packedGroup 6 0x21443f694c0a99f05941a8914ca99b532c597853b164d532e2a0853f1645532624e94c781ba4792a62c4c90a29504611f823d2821530e8448534a983148c19584c906061a22366c4d522711b26366872b0d9152fe45a88b30bf952f61fd9028816f18bc05b54bba9760bb4a5354bb96ba0bbc50854b993ba0bcc5694ac995920bcc4e847298e522762a5bd49705de2d8aa5acb5f09322d72a59cb3905de27d2a58c1ab03c552be9c882a3014247faa56c0f3041d52ae10b89b6a953164c2bb54a796ba0be44f35313912e0ff40af931295e32bbc24c8af0a94b1aa4a51c7652879296e52d849914b152864e9849913a1527e05082a2a9333d3c16a8f70971752647954b7b96f62dd424c8b8aa93b037c8f2c15f23c9526e7b982ab1e390d7e374835ea3cb0ff435591e4a9330aac7bb50b1824e42c2a1cc6a9281941f683e9438a92f2864a4ac2ed13d52b3e0d585950aed1ca658182f3159d0d8e3948362a9171aa4966548586ca0c4aa3fd1c9240d1eee3dd85c4a3030bc417e89e09d9b46044ed4e35a20e170a157c2af1c3e0aac71a42af85720abc766545b80ce123aa20d44105fa0bdc567544193d60bc44ec482190424d92a12c5890b9d50260f98574a3cb479423c53f9835a51041bb53378b060e3c87b52ad8b2e173a955d2ab159e2c4432f849b16354aae252849f284a197c58551ad8eda46b443152018ed2171a7bcc5550b32174a0f7c1ef08f1271e4f689c713b63db6a048b04816f522c04793f9291602dc9004f6ba88e083a6ded2ab00ed20562a08499246902de9fc85ed291602dc40a8dbd01ca0adc07a85eb0eaa1d4c8c3811128fe18242ff8f411bbe3f6c019805b00ee1e6499b4dbd855609dc32f82430506181c304825504c20b747bc8dbd27a23dac956805d1ed950be02083f4a85710947ed535fa90a37fa7b5c5e51b824d7c7b58f730836516c7b64815a916023c40a53cf8272083a414c829085d4ed630386091bd520569da85ed29164fe440a9200a76b522ca1793cf0bda02dc121828329164fe41308111021617b42f587550ea602ec063802b025a17b42f593b4a7f3179c9e785e527f2522a9fac2f5159d4f3ea15948a9e8b184c2034815816e522c13b9411050a0b4ca1581110c12181c2ff85e50e8e1cfc40a8dbd1bd2010412487c70fa64d946f993cf1bbe1c7c23093f515d5205607a85ff006609243e788150c1252547a2805b047152562ff83f4a857179c2f2942a962f1c7c58b5429897250a2a49c2d51ea152460b8833aa91f0104125548d95fa0bfc4e9548ba8f251929afc42526bd522624e8bcea11b129c3b2908c9b7b370416e8dbca8cb5204a32948105f6521e17e89f4a90b401c20d9020a11b086c2a085c7211a041a9b2c61326c9520e18a8376a90350c4573547195da0bfc4e5545d827251c2a1dc215071e226aa1bc861100547860b391e0a84716948dc541b845e130408d47cb8f9609229afc6091ed5434e7fe8e071be610646f44ffda1a63ff4210900ea1a7106c213902a939b19cc9af45d7857239520e7c58323de441c0e74113882203b417140b78e7e478c2eb808f284602dc4e685d70c1650e42f589ed0cbe0b74a2382df0c0e47c46a68f0921a6446420b8f1d0226506c3aa875327720ec41d481e3052e517205bc5d7011e2734a1180b70bae182c02185eb0eaa1d4c4f6865f0c1209e48f88d4d288e50dca1d820f01d245dc77f8f0924ca053420b81951e3a1554263541f85f60bf450e5081835a42022ebc0b70e7e43ac05b942327be175c2f2945b0c1618242ff8db51dfe3c2402e841b1a9a03d403c45d78c1618242f385e51e3a471ca0f866113da039c2eb541f8bfe179432f8261082236d477f8f09084a507a4f6c9ed05f60bf417889e494a736d45298efea8ff511c10780c7287502de14080b6a8fb0a5c1d44d4d9a9a0bec17e8a10a8d7026ca35448b891611921e6d3bb072a427a05bd4230bce179430583cd016e198407384b90baf047411685d70b97172c17d82f116b902de39f91e3139a02dc1e654698d52519e3b2940ca8bf135c01554578b261c722ebd1191b6a109478e45cb96e20bb460f43cd8c16508c4e685cb079a175ca2f8a288baf0f342e5873f05f2478ca2f8c1e879b0bc417e82fb0b96179c2f285d70c1209dca2b83cd28d219849e79466a8d3197c2408efd13cd515ea2f8a108baf0bc417e82fb0b96517c50889e70bae197c51a8f1c8b97172c50085cb0e7e478c17c8bb48b970bec17e82f10e7e172c8f189e48b97172c13b82fb05fa1cfc32f84c70b9a478ca2b54678bfe44646da94691d96518602d8078a8af519c50854399daa0abc71651c981d250e22e5d4790b95471e0818db48b9751844f6873f0c0e515c2e591c723920ec2a2bc65f28ad51eea3d83caa8a336bca288efaa8f74ce43655461a8c251e639f91e2a8c30bc417e82fb13ca197c5088a1309363c722e5c2250b965182a23c1ff288e0b8aa3bc1b503560ebaa3aca0105de2d12a39c06f0a5a104aa38c367062d51965da946385f228026a6ca2905f2307a50dcbb505da2d124f6cd4d14360bb44f653cfa79e518ca32546f8b1a134c28654658cbe1d543a98415221e006ca3253cf8cbe4f3aa31c65f0eaa1d4c29693d1003603b4a31546d81fe38a29bdc01126f5508ea118ae6a8b3117c08e54238c16)) (q (ReplayFast.packedGroup 6 0x160c61c4b27a98e2d82592c9eb05f252da4ccc53d02be22b24c7c541061926060f9912492ab26644c7898129ca255258ccb1906f6535c2884b23a9ae144a013c029004e47b48b74b1f951e2a3424c8a94963b4fb477982ad1da1022e847912b0116046258cd1370d452c160ff837a95f316342b84af58d161b22579c1f525552bc62c18391242e227e44f92c493df2bc44f782f916cd2bc617782ed14392bbe1fd853695a316b488693c2921f06d448748ad8afe06844564ac58b0638d49454a5b8c7a0a824edc01b01da481a4b9c2b91c35243e2c690f8921b085c0cf9201216a0d72026c04d213d241e83d913e91f31d1c39f871e91870aac74347ab8b222b121a7c34f12e60be4469434f85f60bf4461433d847e08f4120833c837b06f4319834e82e31d340b690c702e24f44a6b8536869f06f4594834f0e7e1d3456893671eda0d644ed8227011e1eac5968559299e06640cb908b0dc91eae3638b25011e2c4c9b38b050c8e087429d876d061a50a458e430d89320ff487d85c6837b2ca41a780b70c8e1d340de8ad316622434487865322de2c7c3668b270f5649ec58a830d15f223e495a8b2f0a76539247cc5390aaa5394597430d811e089c8b7874d02ca0d348fa81910cce0c340ab92a1230d1eaea7081bd8e7e06f4382c22b222d06f6a6a834f016e2c5c38294ed044e023ca7186670232461c06c820501c603840de8193120a241c9334705816e2c5ca74874d0c9e1944a65865329aa0d3ca778227011e199c08c918701b2081407180e129e206f457a8b0316362c8c9898b10837b53a43a6864f0ca2532c32986470b5a1d94a6c83b3043a2bcc35387050f5650343658af1112e22640af80cb10ea07c44048a5b22ea06f443147ab86822b5a382c21d07661d942d688fb11f22bbc8b7834102be1c1440288710f56032c4319175037a2962579c21d0eca2c645868af309321aa41a0940ca9e30d3419b819109fa140493383e708c9536657e8afb09325362a77d4d529db0d3c99450fba4b243eaa75c4a7294153a632886530e9a1b340b3854d29b614d48b794e7803e1042a72c0df09324792a71c08f02ca0d348a654cba9c61504a6586cd29a5538e58888fb11f214f42fe86cd16195386594920f1661220e3548882a6271d9c354931329a1537e25f909ca9b32b1c57e8aff293a2bb2564cac915f553569078b16a98308f411d8282a9730bcc4e5548d843612842e354718be217dc33054538b524ee2a18ca5507022b62a0cc8630d4e4b3440053c983620a8a9d6c6990e8e1cfca075343840a0472955c20502354a8e2618118a4f752e458343618ff60d828d2c4d50a65422e12981630c2a3b32595d12b24722502594c34f28f2514c59480b716560d642ab94cf032e453430a923902c63b3613682829657198c58bc0b7109d2bde0fe90a2866f08f4120833694bb18f49c8484f8c2a18d22cdc65b21150d3e1a7859b162e19544858909109d226e10e91a48b37197c32a834f163a16cc05b8909121644ec39f874d13b603748f19405160a2bdc1d982190d9a2c940af91f916620d047668b2d045615542e98f790b36161c5998a5d16560e3c44d81a126853b364ed82191d9a46928fcc73f0e9a1a5c1ac92cea34b1db41a0853d2213171c38288708d9b1534366472b81ba0ff439684790a4a20d439591a491ef12748f2434f8e7e0d3c8fc8b17069e154c88486590cba02dc3a688f70d2e0d64951510984620d52562c4d92049295e84291089107057ca1a470591225304345927a869f02dca3c834f120a241c58193ad0e0a213e072865d0cbe1d543a9822723fe023c1ac86c7081a02ec0639085032204b4015856384c201ca1a7c5630cb2197405b873f0e9a2ca4a08834f0a72150429d884f0d8e24041ac93c92275213ea6a86cd164d0d3e59482d328f2158c95580b7162e1d3432f884f069e0874900887110a21b1c570920b15bd0d3e0478ad701ca097c1a7828311065362427c0e515fa501404786c715da2b1457f8a572416085c427886d24014f2634b86e4965351e4a18479b8f3602d258bc0b70e0b197432a86348ac72c44a3c856327920394a0891ff011e0d6447d80bb018e42142ab914c8d8f059c04783590aa245322b1d479162e1b1c2b18b150a7a2c32363d47905a64aaa2b1c0b70cba19642b194190ed22bec10e920110e221b4a388b1511220ecc2d687470e7e191c35483410f8248d4363837d0d161c14a60871f165151c63a6940515dd5066a0888fb0bf9158e32c865d0cbe02dc3a69419291a23dca0294710ac614f457f82ff13a9158e354849f0ed2158c17f821d0682275490088711122530434586c68ac70edc24f87690b5a1d1c32389cf15fe086c06e883b02be4804218887110da21443e087890a4606742b184c90af22c0258bd4790cb2197432f80b70e9a2c5ca709411297e14e4a6f54e18a72196432e80b70e9a1b3447b4b17a8f20b4c95594790ed216b43a3873f0c8e1d3457d8b1507660874a02920115de21c443686a9068222443e086c7246a1a2c382837d162d52fe2fe816707d20f9429b48f7a97e0bfc47a88f70bf9537e26a94dd8a6614bc0b78410a9b70fa41f2852ea9b344ac08a54d784820fa434385fca3370d248cd825f11055356486890f0bf9534e48289070bf953461a093faa9831aac0af87470e9a) (q (ReplayFast.packedGroup 6 0x2bc48278c1f192739ac50c4c1f93fe2c7e1798b4295e3191c5428b1f15e12a163b285ad076629d45128c1f150a1aa4a688897111e21543e086e717a5307e9ed84a70932355254ccdef23ba27da533c61501161d3433093d70c6a17b406080d314ce42244cd85330816517a533c34d050209f43308e872116185431a85ed27ae09dc3a3873f23660cfc83d808b1532307c240848708ca324c2bd904f245a301c5da9109225e0854533522d894a12a471ace351431307e06980c1210a0aa43aa8753183e1184242922d00e60eac01581ad27f2083a60fcdef183d48b606980c1210a11842428073005648b49fcc1810a2d2a6654c906d22a628724f5c9eb05ea28629f6d06d14394f3e6d8841f1e094f0e354912ea42f429c9c3850e983f307c82748af8e9a22bc19c921722dd47767038103209d324e8278e0708ca040c2bd8a2b14222824513876722ea45a4a684c1f9c0e040c6494b7196e20bcc60f4c018e8e1cfc8ee4a85950a2fbc99b8c00988b1d6c622538b8986119a83dc08f20f54dbe3aa8753026a4f3a9a1c7470e7e0e9493652cd852202aa840c1b121011dae3b583caa56b09ec138833aa55702948025271a89610b2926c767079548b63aa87470ea60b249fc9004a4472a5460783891889485e0148316978b2f145b69004a3f719f418a51e581ce123a8ebcf6b17692a6654c8c46a27f1d943b38c4094cf43dc533512f8ece51ea895c0e300e5324e795900f0c0a324a892c2d526c9443603687b89e93017402d8f489933135c2994c939c0e3cac9c58f58980f1a9c3548c069533324c54c933719313ff67fe8e06977f2f1c5e0857d177d3dde7ac82d51eed442653e8bb5071e2fa2802c63d054d37be6f78dfb200a106c80e50fb94ce2a52845c607109d3a1e304884e97b3004c12791d696db008418b4b238c3a103255dc1f5285925ae91a896a803f007c00d801104ca421c0394a9995762a5a4d5ca990afe30fa457c16d115d266ea6d94c2930707d49a147df8f2e1f7a4bcc67d1645259611f823b059525864b28961130614f44bc496592ca26aa4c1c54112c125ee13b807292d73a1c62f49698a8214f45b64967819a04624b2c99b0a76260a4b0c9930a7e25ea4a7c13117b125362a0853d1831246e4b48961129a2594a72891a923b25ac4a7896312ce247429f94e4980b1a9c60241cf842e073a55dca6b05ea2aea533ca67156919863aa87470ea61cfc9f0884f0bce1982533c2f514cd41ee04580cd20f52f6684592a094ef43dc431857b100a4ee44488af494eb08742e3887110a22f4c99b8a6d14ee29d49058a7297a72e745e38bd924162f4a865c6a7172d2bc63238baf21962bc45c950cb94c62a3c54194e515192cbe5978c4298a32d8c6198c2901be3142845c5fb062941ee11392a32802213a7b6c38f16913dae53e838117492fe66108c37185a47945fc47b98eaa1d1c3a9873f0f71324e6498c4305ea2e22743c2f516dd38d65f082f51685314660e8c2923ca2fd25bdc6a716952dde33e912e96cf1d1c39f915f09f61c8a5acc21d06192d2e1fe8479107220d4428886d26de50d2597cb67184230dc61694e517f12cb604d8099041d2cae3aa875305ba0b7c7b54a5b8eaa1d4c52d949f21952c96008801301e52c7609c836706211496035841083df1a9c1fe81ef0a492c5e31e82a295e31d9410b91089147029410747b98c3e09b2045cb170e7e478c0de865501161ee417c82ed13c11ee632a8af11671022e8fd86550e7e478c0de808b13de1ee41a688a3164a2c7432a89e50ca62d7c25080dd0eca193c32881bd016e191c0b894a716c2150494883fd18a11ee639f91e3037a02dc5958655164a529c58e85410caa194c32394e90f712cae32a873f23c606f405b82ef05da525c5038b298ca6284c3238a110a825394a748a1481171d34113808f0116538c1a6816d02ca199c08e80e129e12c9ea748b808117130c39f8655044e023c32794af0116478c08e811903fe02dc3a380cb018e2c9c013837b062a09042fd92a0964f1d1c39f83a724452c7e5d684991755022e04586550e7e478c0de8af116722c7617c89e095e306f4451c2ef05da27d23dcc9e516be2d344518b268117194432a80b70e9a089c047808b16560a0c3339187040a038c070914d29e209b2195cb77169e2dbc8f28b7c81171cfc05b8655069a0cfc195808f0c9e52bc32991e3037a1d1c2618af10116461c08c83a901c602b40658b1d22922dec451838d163e1ee49384b1f8caa2d0a3dcc75b0c8e1d344318805100e200444887b9165253449268b1e965329845a5858324592c7e2d6875b0d525344966853d16b1228ea5a8b628657023c32a864f295e089c328873f23c606f405b87470e9a0cac59582830cce41f48c3820501c603840c8826d15e2031c45191f48657014439f8655011e193ca5791e30e8e0cac578c4c3230e04640ff80cb07620de24c7cbad175653945d7432b8e7e478c1d480b70caa089c1a6833f037a0bb4047864f295e194c261808b230e046458e81ff040a038c07080cb018e2c7c5d980b7037a0bb4329876515e22ca410b864f0ca2194c32394e9131e0caa594c9670932258a4c7c76512c225a44c78964865717f4015926709ba064c09f853906060caa578c2ed17f62bc45f6432b842e1d949fd8897111e21d43f485c30656) (ReplayFast.packedGroup 6 0x25ba597cb1f17652c9e3b38c44949329245254b1984563de2578cb9329162e7a549c57d15252a661798a5f266e2d22533c21d0b8d26d64da82ff14cd25d69b7802a91af25d446b4a39952e0bcc535472b97220bcc62440278e7e478c013417196860bdc5f041058eca1a9c29e940a804f05c408280270e9a1f8c0b2822b04f2162e2aa81988a43162c38e4171804e1d34082816d0c2a41ec32389690c5e199c327865302e2104451c91f511aa535c578852115320142290c21905e60f242908b4316762cfc59e84a70d4e03745a5452181b629245c08b7916e649bc1fe872b1696148480d4af18ca62c645938af1183a305c60c87650d4e4e04a464af1965e30a47358af118652cbe2538fc2964f30dc6108c2d24e62bc258cc65305e62c645a18b3b167e1a9c44c4b1994922e045bc8b7324de2bc61fe8fac95332ecc5d58b39175e2eb43b2821b061928e6013810512d2194c0b8907b0c8e23544c740df943a28444f28a131432285406f84990eca2dea4c7c05113fe27d44fb89e113f227ec3b28b5892d3279c83d892489030eac1644105a0f61cfc082853911aa08ac84e8667090225a2082c73f020a08ac58c898e91ef23dc5c9498f93ce28e2082ca3920f6279c31781051532220c329864717662ce45c994e9131d220e1798341166904163298a9915e20414329864729d2220a578c21905e61d9c5a18b3516762cf425094389533194c32394e9153126d64da8bf694731cfc51c822b15e22c66333918895e328e483d8a95004e185431a85550f1928e683d8a95124a18bc51c4a9593ea01441a089f09473014451c8a0713ca2ca450c4a39811603544b149bd8d521f6a082ce6b258e04144de496394720df448d491785e6258c48b89210d520d0444c4a778d520d048974a3f8d161b12506c05f1e8905c630a862f0c9e194c0b849bb940e28fc50649b585ee2d32013c353004d243e24e8c76804f022c06a80269133086c4da488398a2086c3b289bd17de2fc45a6830d17e51f6e3b3943e804f1f6c013833f20f60d3444188990aaa243a47bcb3917562eb447b8bae921f194c29c8647121e26ec1098a7717ea2fbc5f88b4d0eca0c342a68bf294ef084c32985390c8e26f4735854d18a126f63548765136a4fec60b889710ea52324ddca8d152a2a0c10d86a9136b1d94253940c921f194c29c86470a9a2cba44cc55504320bcc29c833f00a22264487837d16cd243e8978a770d522d3a44cca5f11321aa45a7933716a922667b6912e9107194c19f8899110628745088a07142626dc354890f0aaa2862487c765093250f2441c37d0ca614e419f891b0a9e01443b38a85121e085444b89b9137a26ec4da88551105246e028891b14ee27fa44cc33f113129d6502838f136528e63298051147228445038a13143226dc24c94a494731d1c39f891b22be1c8c345857b0d92225c43a917513fd246e60f8a05266e26ca44cc6530a72191c2aa854d16ce29d44f088991422281c50a8a1329ca286244cc767121e2264404891b150a218c10a89c092371d9c487889710aa307c51c891b17a6126499b89b894eb2874525926f0eda29d24bac97505e6249a51cc9bb071e28e247bc0df11ed2a6606d8a9905e62fe4616849d18412a6606d8b5316e62de447b8b80950b1d9c9269339121d258e48f82f312c5299e1798b50947f0bd44f147db811603543ed4925924a2782514c40b00e51f6e01385550fb5279e97a82ff05ee2ce2492ca0105ea27d23edc02720f624941a989551272282c253854d0fb524961a9854d20f626a449c89550fb648b450047db8a720cfc1a68924804f022c06a8026890312044f3466185aa1f6a240c9550cc21204505cd1516e1120639f874d0a7e282c1159455090242724b4c9550e7e1d3433089a90a7e08ac84e8481245225a2013c0270e7e08ac2e98461213926a650889a9145127a6505896992d227a249cc9391c69282e51f82f705e630d2013c02706a6235249cca0b05fe24e251fcb6105fe2dfa4b4ca1505ea28fa46ad07b13ce18bc46a89eb12d2299c60e82f316dd299e4b4853f14ce0bcca748c3294cf53a45be496992d20bcca74894c92d353a44b449eb93d6289c29f94e9147927ae29e854129d2288a46ac9e711aa29244f58c2105e62dca524cb8905e6310a4f5c53b164e0bcca748c3691ab1d3451588d51496235c29d916f0d9a29024f3c95513ce27ac505854116e1282e62082f3170d27ae17f82f716c615045ae49e793ce29242a08a2893cf27ac2a08a1113530bd44f3495592aa26a462382f3171926a6836915292ab4fb4527493985ee2d8a492c7651236086c2e3887111221b2c9fd86a7180e0bfc5f9491b8eca243c44b88750b8e0874a55490f8d964fec3538a0a804f0d4c013432b893228e2013ca670c5e53a483d8615050209f4533862f0cce194c13b833f0e8e1cfc323840d15320f8c231834d004e3004391916f06fa0cac49c864714ee246a195c9a912aa2492013c4630116194c30a840d0e8e191c013823f04820b241d5837b036a014449c8a851235009e231808b01a611641f186530c2a1034060864f0cce1d1c323916f210a35541be82c30756009c487802b00e603640ff8b1909ea0144578832b144a405c84581051cd64f0c601508b9466289c1fe8a3c865752641954d5581160b24153890f00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x6442ac8d55011607fc171826f0595355671d865f044a167c13a81e3034e06ac71a913527aa15640f491d316563a1c6aa4e3b844a167c13a81e31c6a07fc17493d504ee064271ac2750b3e0894913855502aa46e439f93d503fe492c0ca4e23a59200ac8bb806505d1388611e82ea9b7f12a42518bba8ac7021c2b14d55851e49aa6a6c5172746143a68ac3e707c611aa63bc16503213146141861b0c6909d62aa8274949f293c17c8b3084eb167c8e982250b6a4ef42e985a10ef209d2623cb07283e311a1a7c5f529cd09d613a834e97b32eac1c68bc6869f4f5c1a789ed8bea17b431a434f817e0344842892284eb1d0c39d80d5019602fc0688c77290209d40fe8c5127d60d3c842427581aa032c05f8bd924ee065413a920713d931de102828118ed325664a94871769325617d946298ef05540ca4b139626353457d4b13962635344e84b1385fe35345894c51a17e0792622c5f10a49310e32494c89883104c03587d8983f2b6499e8aea982b0e943924c13874245fa605c5a30e49301e06a81e8980318a4317910297f308ac2ac877921392fc630287c9824e4b620a5c0fb05721f2403b4145829600140a24bd981aa032c8344bd3a57607dc8524bc58c2a4caa5c8ca8f18160e2461748f791ee488a5c6cc89192a160455a4331826a0cc2593c765164d2dfe35a91a496e71d8c89f47ab8dea1eaa366c6b50d992d9e35e94908abf16bc2af44738b6611ca5acd21f23cd2d563b285c296a3019c9e84b4b83fa15d259fc0e502292cf615e8e3a9653089c578cabb03252bbe04b93148567394477a82b31ecd2ae611f823b05912a6684291728f931f241224a8b824e18048b246918ce21a42544c983130204749e2852494730b7458b4a37a10a06624f5d3ff111925d61208974936b388420d8e22822f12e408b498f807a368a4b4ce6f05723c724b1d2592485248610a8a76923b39547b482b31ded246e7b18dbf084a3d9248bd1712792454247bc8f707060e3c54448f798260e0455c48af85160e6c164489b8ffe1fea395c0cd28351946099868882db47bc85a921481bf037c1c1838f1515037e55f83811829036e5d582f31675009e39f870512d2193c045802712ca1cfc3a3874d01b6037c1a6816523ea05b43958bd90ca222bc0108475281d19462f586508e57037c3a6816501b625a4013808b0e8e1cfc1cd915f0e460b4428492b509f641aa328c9650bd209445e282ca81bf1cfc8f180df165e022c013896512d2037c028862f0e561944327873f23c61d3446b88f68e5718bc39f91e30ca625943a68b5122de1b3439540dfa0f627fc028907b12d2037c39f91e3140e27943178b2881bf014483d873f23c62a5406d8969011618bc9a1891681b7022c013873f23c61d3406d80df1236226c13987e29137022c013873f23c6036c06f891b04a225a4328864f12ca1d3444d88d78d9a52fa44dc8d70116009c39f91e301b6037c48d825112d2194c328864f12ca226c02840df91ae25a439f91e3004e022c3a6891d069a47d40b68b510616259406f491d91ae1cfc8f18b2f00a2235c06d89690ca61cfc8f18027011624844c78b55131e194c39f91e3136a086c3b286470e9a2eb406e8963123a29c24dac98f0e7e478c5dc498f8ca60bcc4da86531692086c3b286470e9a2cf406e89630a9a297c29a85832979258e3a386470e9a087c1cc914503520ddc2bd90e715de40a2490c05111ae25a439f91e3124223de329864711ed248646b80510116009c4b289690e7e478c44182f30ca62d4459f872b0a7a45bc54c8399169524762c1902907f6478248dc2d105960eac10f8b6691af235c4b4862f29d1245e4f5896291af0144323907b0e7e478c4b4865313fe27ec29e898e81bf2d645b9916e81b725a432986510c9e022c01389650e7e478c0b3816501b6037c028862f113523563b2853d15aa4eaa44dcb510bfa191c59785ad0eca086c3958bb915e22eb45d7886d094214f42e3472b85e62cfc59e8b350942226a06fc0db02ca059c39f91e320f6191c54a8051140a27d44f9838313fe28144fa89fb13e616b43b2941881b705948868167040a07d40fe89690ca6022c01389650e7e478c83d87470c8e1cac48d839901be235412782bf06f6510c2fd8b790862036c46b888317721d6c5978bad175e14f441d48d78c8e022c83d873f23c625a4329802701be0594886872b11aa09fc3338a5081b7292493780da91ab05940b3896505960a0c148808d210a235c49089171239037e0458747004e246c1cc837d02ca059c4b486530e7e478c83d8647152a235406f491b85a2093c5bf472b84fa246a06dca4914721cac51b80db24b647ba5bfc16502c207f44b282cd06ee0a4418a85fb2109246e0bc817d067e059c4b486530e7e478c013907b0116191c168837d0732199c46a8d9b01bf246c06f4b7b9d0e015a5bcc1fd040a02ac8424b7384a20b2a5b8c15522a92d9e3aa87530c7a0a9c95580a1041d25a639f91e312d12d66185896506ca2f1412782d092df1aa44b74b558942129c60b49bb937627e25a9c2f316692d4648a82f3125d2d3e2508c16969709441684a519b2e391c07d8dce946f28dc5bc82f318591cae3958a50937712644fb425d80be09724dac4a709422daa44fc89f242925be4da89ba91ef2eac47b853f175d2486467892105e6) (ReplayFast.packedGroup 6 0x1b1c8a8824d0b6616c42d6848718da261c4c489910b1a134c35c84df8dea137c2fe84450ae126468a885ad0b66121c4c885b1245231b226fc4df234926462d685b3090e16c463691510c3226446ab91a58d6a53726abc5ad0b66121c4c489870b6231b4363824d0dea17f44c88af9888a2be24c8c4d30d8d121e363848709a6264269acd351a86105c6ab4d35883a108c69a49938e7e194c42782810dc926462d885ad18ae1b1c21f89910b6216b424b91e09323093424b8619082601ac4c844878d8e10fc24344898912350c2128cb8891310a42118cac890f121c363824d092e12242bc81ff132346943ec4489892e1b1c2d885ad090e26444c9824d0e8e471437a44878d8e454424b921909121d343a38487256614ca244c4970d8e122410291e68913125c8a892190d8e14cc3a2848923cf10fc3ec448983fe12242bc46c7a2a216cc2d785b10b5a125c8f3920d18fa31c462d86c72446489c29980e70e7a290c254866b19111b1e90686c6a44f16b490685af092e45448f385b118fa16cc6389219081226744cf824d0fb2488c29986b523c9488e2d785ad0b62059c63e52198a6214bc102874d0925479e8f3920da2a2481e24b85971ef1479e8a885b30b5e16c42d6849718fa31c48f3840b240e07dc0758489241a4864233804b00864ac290cc5ad0b5e26742d88c7d07d2517a906c5ad0b5e26742d88c7d07d2517c2d785ad0b6231f402980492561481e2d985af0b5a31c424b86c70fb216c463e91e7081226741f4824d088217f42d785ad0b62135463e46c78b5e16b42d88c7d18b616cc638824d0ca632242548a430d8e213a8f3c5ad0b5e16cc63885b118fa0fa48a8849723ce124c3a69228a3cf16b42d7899d0b6631c42d88c7d22a2093424b82051ece14d43a686b5091a479622085fca3c312348f28653147a12a4641519f8ae215cc3a3919ea3bb06d490651ad8b1e4d828a8c54d0b6216b42aa849722a216cc636824d234a1f6424680ef25c146962d885ad132216cc63685af18fa264c3a3859b09b22be237ac6f50df217f28c4c6530fb145462d985b12312454421f85ad0aaa31b28c4d1510a9e16b421f85b3179945468a8854f22f716b42d78bdaa2a316c42d785ad0aaa31f28a5c6012295442e42786350c32124a837c6170d6a17f264dc7710cd520b6154906a800716cc2d7800290231de42e74639807612b441683f28bff16cc2d780970c7210f2126c609049917b60c38ce8895f4d04411424d849a3522001c81d0f0a20bc406843700060fca256c5b30b5e442a126cd8f22a2093465d85ff020612ba126cd8f22a217fc4088041229641bc9c684ad101a205c40c87d10f0a35ec8c485ed049a33a22f6cc9b0bda17ac2d985af0b560114099802b012210dc8bd8d64a31316cc2d8805900ce10046ae517b814e028c85f424d85fa09328a5c3f3229645962d785b10ce2132a408c60b1a0912be2d985ad095e20441f65151a2a235228a9c09f005545462128423082e182c2ff85e50b5e16c46ae8d051976361498180410a4e35ec33883f52296132a8a6c84310ad451642d881ea27f026404f87d8908301ec3cc8840a21b216c2a2510b812a10da884c1c30b0942762d785b1024e133284ac43710322192845c133005541ee3be85cea0df16cc2d6938d102212ba256c5b30b5a12b2182c675060930562d48c14a0db1dd41e9408381064532835c055212940a613f860b247209f40cb40818aa2020280bc21d23593de611585d08c4f18b431385fc9edb41bc1364f678d7214d27b2c36d24c13b3634283129c6b2f4490a46838c064b5a33fc6830cfe1d5a6a6c6b50eae1a0c29b44ada71a20442564d2ba292186429280712149204641f88108cf319e433b87569a531bcc1bd4c5182a205648bb4a0b8eee43724f3cd2b1a52083a357c6af0d5a17f22cfc35111550d3e3599404844b1da411242758ede1c72112c21b0956171a040c6b10a6901fe040800100fd011e2cf82251c6a011c0b3854f253e3d942e88201034e12d41a78275124516862f885e90c6909d61f28067011a442a137c6210ead054e9f08634808f011c2aa85a0808f15542cf82751c6a353468a8153008e089473589e6808f08ec0238a0b010e493a0a9d1f323a6167c13a8d4d1a2a38d41128e4704de282c0d483a903d2054c04389ed249d09be13a8e3504de08942cf8e4723a616d47b381a924ee078c0b2816302ea31442f28ecc9ecf47cc6a682750b3e0ea490c4d4d8b3e09d46a68555044a05544f34d4d8b3e09d471a8a0b034a06ac2aa81551a9a0fe404383e312ca493a505c2250b6a078c85f81870e86174a4f3d13503c526a650589a8924b279c4924f658b3e09d48dc4f63889e3d162f785e70c6938d62cf827503fe46e2137c55504dd355653f82e90cbe2c8a137c2250b3e391c6aa823f04de054c0a68e3504ea474c2da93bd0ba6168439f8f451ec6066483b8d150332058c11f8a3717c651f27b1c2e902ea4f5c1308e3a9e8b08fc68a91769c8f1de42ac85d29aab09d46aa82cb047635548e9825127ae18d413985f1115138ee0a9814d078245dc7234d559aaa156471d4e6b8c1648e2723c20f034e473271dc26f02a605348e9808b25920b9c9eb91769aab09bc0a9814d04ea167c11285d30e7e3454964917a84df38ec112859f04ea078c71a913527aa)) (q (ReplayFast.packedGroup 6 0x17ac2f98635241e24ba1aac4b707ca0f9c9f541cd839a0d5449742c7819a0b1a1aac22d06aa483c9eb423186960ce41b283d08447168c23541cd844607342d288dc839b24bc111895911764fb40e680dd126507360e68947117615ec11885fb00520c5c494833984520d2c0b292f5067108c69f688a5128e08c40cf892a914b0f941f485ad0b6216cc4c489850a9e5002118c94704624d9c495894b114a01443ad92c484630edc10987bd02b6057c11847898e9a0b92118c3e507d2478c39e85371269073645d821327da17ec2f585f90be60f941f481cd11fe24442d980dd233623bc1db91f329a612848f7886d04621e240ad815f23c6240439e853684630f9c1f481a1033e240c8ee88f2839b483c45d81b9004a006406b857b27da0bf405881b907ce0fa44c689af12be0e440e689a323ba08c44ae89a70dd2473a0e6c213034207343db886f253647cc4d3495f87c60f9c24b846692b3239449747818eea43aa118c7810462422a111c8bb125e2564891835304460f442fd85eb07c60f9c1f48d150d46257c28a4d1584464a221d1c2230746453a4afc1dd08d525664978d15004a006406b88dd23e6251c0568e2512764d844ac8c1312bd25668f7886f0f6e503c94593b112b14d86712899f275e15fc4a59361126d4ebe9d7940f86fa479a9d7c19f04264ebc3db886f0b8a1d648f14e2587c60f9c712521f87ce0fa490f857103fe1d1c173489f8712227aa05d127098d4d861f383e926c125664ac819d243d267e88f91ee91cb1dd48f148e391c616042c1899e91c723942be88e2a803059c298415d8efa057294bc22b252d2c663b98b18a7ff0f8c1f385a308c94fe61158e46a58b0e2496251ad87ce0fa48d653ed8cbe4fb2396c3fd241614ec39653ed87ca0f9c0788494a7d7194c24653db81e21c9a712c49708c911d623a90a70272428a1a8c3511c490d7e43687f506bd4f2610f9276a7870e3c97452efa5de4ba29d5c21f29614e8e1c19016a71f12e4a274af590c643dc402857b11222bd428a538185160eac168518587324612966c1b125994de63b493788f77085c2bf87baa6f3150493853558a9a44e28e7c583042e473a9a1c0a7089d4d06320836d054d4cf640c884308764ce62f084caa65b12645f04b518ca62d42993cb2d295945d688f9174a62b51b478c52f58e7a43f244fc75f0b06227a96bc5e7264d4b562c990a2a58f1c6c2364c998d623262930c0eb24c11a6e34a869b0bf94ad61cf9140a5674f749324c47843e38ec0ca4a4f988e293ca0f9416a5571dd49aa52238bee488a943c655004d49ce168809d059149ae9bc8146a4c3112c3ec525ba14e431a92cc0e505d112f60738653097a1f6292ac1670d621544299524b81ba14ec8d39259044949162aa8f78a45b0df415b93f6a44f0a4c37d837aa4470a3c45445998b321dcc2e9407d80b601f290cc47b289d4436886881ea1b74e3c86d520d88f61042903c25f05d1167e359859ea3d31a9c29f86caa3cf0d4c95751e5833e0e240e651e18ca6102c24943578ef60d5a7e0c2811f81472e01f9332a37f495490551af8b7249128cfc46105a145ee3be84bf0cd513163be84c50cd50d760cf835ca2a706bc26d857286330d9c18c508b875e0f5a450c045211515a62e288a10ad11bf637e91dd036a47a24ccc765133145463bf83d2a0db0e8483648a3853e0284451430582520c12868c62b0c6217f2710c23f1c41355e92781e09a6b0c7459a425988f647c212bc2590f8e002c3e9825698ff1934a4e411b841a16d40fd85bb023628d262ac5b90b761022625c471083a146c6254c318c064b543484b598ce2134234fc1af027d17561a990d08b131ac429744898d3e1a5c2fe4487842e46ba126c24d0aaa1752204c6190819093612684090a0a1622204c4090b6616bc24484871899162624b8f790ba9121e2ea822b092e17542c485d0836706cc2434b218086454a2eac5b10b5a16cc2048c6d189e17542a684888bab16b420485b30baa26244c385b118da16bc638824d09fe141426983f909be2d6435c81fd24c51226204848923e234d2395c21f0325102624b84090e5616348df4a3b8aaa481a4cec22d07a11cae8bd84090b5e16c43be8781133a30c463f8c55095228ec07382fb0e562c824cec54f240d1b1e2cb822f845e17422d5c73d2271102620486cd22a11026204858d0d8d102636391511aae09342d785ab0b5a125c4cf899d09de13ec90c84090baa166c2fe919f0e8a1d4435890a902a5467e2998205040e1f6431f87568d8f45446ab85af0b5a467c4cf899d0d8e472c20486cd0baa47928e5d1510d9a355c8a8919f0b5e16b42ea86c7133a267c12684970b36124c10284410bfa1ae49438f668d8f45443668d57233e472c2d685af133a267c2cd86c6a397093424b860d08c91b1e2d6919f1aae16bc62d84970d8e1f628cfd151092e10fc269919ea37b10fc8de5151a2a2355c2d685b10b5e31f41268497087e467c2798464a34b4cb496151519aae16c42d685af0b1a31f26abc597092e472a1abc35707a5264630c93028d8f039c52184a9215632222eac607049b125c8a886c7049a509424b91510d8e09342ea873d0b0e498c0fa85d08bab125c8a8824d0d8e16cc2d885d50b0e173c2e8877d045e31bc51784a91895175612685d50d8d121e0d7802a849b) (q (ReplayFast.packedGroup 6 0x230445f83811161231e24f88c6918b231446c838111e123161bf838b11bd22f647a8977070e255a45dc90912e20dfc4ad48b781e2197c71048b5847608f43e0c6e305051de648992c9047e08f417181f70e7e445a36cc2ab1ed11b4e11d823f12391b4631992868d6703344b242c7847608fc163464b842e160c5aa46278eca4fea2fdc50b09ea417a2fcc52714fd17ce1bb83730c824e422f5c0e725f9167636886d90ead108e6318a9d0b02316a1f2cdef0b3a0f9421184191bd9170e00c86f70df6189a2e0c5c1084210a480f45c19bfa10746f8459d87ca378420e8de287cb108421484271fed0e8e1c48bb886bf393c7f381c31d31095e00c820501d603bc0cc88a1032900a630083f280330e8c1f285fb00520c5400c86c10ef2095c1af83591f010fa632694e487cf0b0c7b243e587ca3d0c00c43e580321de42ab898887c708ac2ce8e4686bf00641af90ea8747155c00c435f874600641af863300321de42e182a90ab23ff21afc5c127da0e8c1e483c706be006436083e907c628d41f28927131a49541a783e687cb4fb41af8a3500321de41f488c9119e234c92a834f2402232c1f288bc8b87170c45a82fb11a5170e00c86c1124e0be448545c18746006431988b687470f241e3835f00321de41f483a324aa023c4c485590c661b4c894940527da03948c384970b820bec47545c1931a0f9e3bc8953134e46fc4cb43e59286482a1d1c0190ef20aa42ab8ffc86bf00641d1928d125e0f9447d82fb06bd0f961d18019251a24bc1f1897f05ea492448f43e38c6600621d1c0190d822314493835f8c6625fa1a2c38306bd07be359833a83c31d942e041cd8de60e6c8af4025843e078200cc05100323c1449a4019868a07bc1a285c3039a0d1401283e300320f9c2f582a90b460e8c06b846a87470d142f9821b0bd60f9434588d5067e0e8c17c892e8be7073445d45eb839a22ec1a283e307ce168c23580ad068a168c49881cd235a17ac06a88ea8bd7009400c80d704361de43b2929110f220242f985eb11b917ce3b288d50d161c941be83a1079624ba2f5c7790bd64e7c49b45eb867e422a0e6c345039a170e24b93fe839b07341a281ef963224ea0e6c345126207bc0e643e587c60fa40aa85a70a2907be3bc876514ce21b441a887110a20f9448a93ed126607bc324893f09864ffa1f2c21d0eca1de41f2830d126643a44c241cd8eca089c3538345235a1de40e6892f278217ac2e19123126e2374495891518f62b422f5c5fb005217e41cb89171eea453a2e1c3b5077224621aac77528410d164a587790be60aa47fe85fb0bd61a8c01480510eb63c142aa8935127624c41aa891527da0734499821d0932171c4388851241624a41a2833f11dd0d169f68933039a08743ad8499068a50321aac2a91e0a24d42d887791ffa24c42aa893b1eaa0d143ad8f2111c623742c18217061a170c499886d0f82192c1aa893e9eab0f9c1f486e90dce24ac8ee893698f70f94325864d127e43a4499434587ca0fa435386a9068917ce2f980250bf23d540e682a3125e0df42fd802911d60e1c1c8892b11ba06a463d83730e760c541a593b69eab0e3447548e382aa0f8c1f48f548be717cc471912991d60bb448a48e3811617ec2f586a32252238c47582f92299238e01285f907c60f9c1f4857b0a2a055447191dd054a487a8a6c77900a224ec45d90f701ca481c1a08928a2530f8c1f485550b2e1432849c08f22e50c36326830c9f9f12648d14f058a9a3c12219c4330f053d562d2851492c31ecc3eb47798a723c147e785391eaa25843bc893a92c325841f485391eaa0f8c28685fb0bd608ac72385990d453d567aa8935212614ec49850938b2e24ea805c21f03c23fee0fe81949f9f24c429d89348253151c28d81290cea4534267492785fe0bdc0e6892f26ce249a7bac34b06293d5629c8f049e8709e42cf4f2187660ee40e689149e0b0f941f494008fe344a41f747d584061d5a1a2c92924fa24d212bd28b07c6095c1a292891dce3e9430280410fa90d163f88345131206148b1434584ae4a2c1f183e91dce3e947e38fcf0c0a19d4347888b0fa20d123f8c5090fe20fa41f182571d263f1c9458ee717e23e923f8c6dd00a11f561f183e707d23e947e38fb71f964d3c9c443458c0a523a12bd28b1ffa0aa401285f907d23fec12b81cd068a0a8c3f7811f060a3c841558f7484af3fec7a18ffd13120bb412b82790fa91f963f287f1068d095e94583e507d2095c79092f51e09095e302804104ae523a3ead28b07d23b1c7aa8605060a1f54a474ffb863a262413c8f589e8726241f1929b07c60fa480583e51ff6262418287e5212609747a152f5a5ea0c12997c7d304b94bd63f2909304b94bbe0d483729ffb3ff4945c27f13113ff69458ffca1170df4845529b863a3d0e13c8f42a46308cc01c809524614a2e97f8f2aa51326241f183e9030a143a8e7d3c325dd43ae9b3892ea1ab1b749d0508b878a4abc4974ffd87c6403a712c0b31a2b1e743c98076958b0ae406249af8ebe2b124d1c0cd211d262649883e507c63ff24c2c2f5127d257e289871b0a1d1de63bc81ca92bb14242354959a1aa0fca488c7450e761b9212ec61304b9240e9b2932f271924063a2871e91ff0d0402848f382ce153429848ef84be2ba48b6828b062d2296013866a8be7) (ReplayFast.packedGroup 6 0x26346b3845916a93006600812525b1311e20e8402980316e42db8d2307e235f24e0d37319e126fe4e289bf0afa27025fac0fb19852fae8e590bc97c708240fd8198978b182c8994b798e1234ca5aacccd191e147c68e8d068a2f145c9b5850c967b24b45f24b2b8e761d149674b218c5e23a43354b0591e2254a57bcfc11bf52b4616181d9213d2ae607580ef11f52a7689e92dc8d6b1ad40b585309523181c86a492d94f616045ed48b9867a22e417982f7127a483c49641ab83562a4254cc241047a0d348b64a8389762a0a548c0d528452a3e10f91b902aa3fea4cbc581132d2a0e3be90a894cf1df43824a63841208340394a5b91c2064a52bc06f279928de11080cb0b4a26be49a81e2935b02a432182a2934f03bc01549a5868249324d0c4d324c6163c57b49978342159ca1b943a8ad3068410b85688d6b14bc92086b506292656000800b028d263609384d0931717d430d861900e600aa4c4cb3917562eb45c98c7f175d261e6148b6317ea31fc619498594c62a0c5478c7f152125fe3b3802306821aa4a24497d8a9a44124bcc7410e7e0954650820f20e2059447093dd04d925de952845b23b925d62fe889d0c6925b62c385490ba607d4931495b874a07a246dc61b047a236a137c61d04dd255e26e867d027d006600c8c468d37006434d4953803248824a8c0192445228600c88a0929f00648684489803212224a5c0191641137e00c84de8deb006437a4943803241ba0d9c019036524fe00c8d569277006471149378032314249ac019249d24ce00c8c008d5f00643574931803238ea497c019240924ae00c8a369253006454c4927803225d248fc01916f1247600c9080803f006400f459b8032166a061c0190185246600c93d8922b006495f491380322f8a485c0192541242600c92bc920b00648e648fb8032499a43bc01910ed23d600c90f291e3006489d48ef8032437a476c019233902e600c80b891d7006488848e9803245ba454c01911511b8600c86e091cf006488148e38032421a470c0192109237e00c90888057006401545fd803217f246ac8d51e65237600c83c127ba295c93248db803242b4320848891b30ae472d48d5857239ea469c6730d0523462cb92448fab08043ea430d8bd20c32467c217135d23361e191ce91970e6c9174231845208c2464c76323d1231637894568ac703b42b148c18c0e2f12167cb2b059d0fa629d83e8917f152c64c48bd8eda299a45dc0ef23c122de32a9206863304e418c48b38de252a2458c6012795218e3bf90dc8107058c04143e7813a0f9a32bc65724c1201e1268ce28ef3093469e46d3849a35c2323c24d19f1157e1268d72879b09346b443b9849a35b2194c01905a60cf48bb430d8be225e2167c63d14b50b1e120894e850f14ec18641e785860f32011c76729a1005e11f8023067a005c45b82871ed1005e120823f117a45c419e8017117e2ae417788f0802f005c120823f117a45c411d80cb03ce0b3c47841e7802e032c3698023802e008c06582c7092e008c00b88bd0b524fbc0f342c7858e0ca41dc8017117a0cf489182f511e90ee619e82f10653008c00b80cb058e008c120823f117a45c41dc8329224222ea1dcc2c711d208ec11f88cb17d638da194c4c300450b1e163802285af039c3ec40238046191c1bf88b68047090411f88bd22e222fc011877912ad008e011923d002d008e00b88bd22460cf41698924802f236c55c83b9048208fc45e91710046005c19482d7116622c42af42d785ae464c45e43b985ae449c1dc477985e60cf21dcc33d05e603d455c8241047e22f48b889570046005c06b88c911e90ca689382d795720b5c47482ad05561de216bc8bd22fe230411d823f05ae0b2448242d79182218c16388c1119a218c2d68241047e22f48b8833d077208ec11e88f511b2231410e876d033e3cd47af82d7065207c440383cb067e023c1414329848208f40ad832911da0d3419a4863867a2ae443188f4919b2304120823f117a45c455c88f09183090411f88bd22e2233446788c112ad233e120823f117a45c419e88cf05de22fa466c23f119a0e147b448cfa24222f2466c8cd067a233c17888e6919f0cf488d82ed11c123361548023002e035c369823b047e2cf476a48c9870a1b4a460c2ed067922f645e823d1e8222f411f8f6905aa0cf245ec8c1116e0aa48f38241047e0e341c888bd25de2382460c8b7067a479c1768976916f2ae4474486385e622ca3bcc33d047608f411f8ecf05aa3b02323d1e7125916460d585912371157e06b86d28103059c040447985c61cfc0fb90fc867b244c3bc833d2822230446684a11192234219ec913067a504445c433d92260cf4496947925910cf63bc8913119e0bfc1ad83c3047608fc46688c9067a0df416488ba867b037410d88b7047608f411f92c905c61d34323874703fe081419e895108f20cfc1a08283135a47c4040897d0e5a265223cc76d0766218c80b9235100e15ec29c883d08f211dc1fd84310a6a15dc4ca89a10d56057c2af48cf92260bfc120823d047e4b2486482e30e8e2c144ad48cd916e08f411f90c91315232e11d823f056a0af476847798ef2244c46489a528224b24466873f05fe478c4b648c9847a08fc86448c79a520e9a460c779122622dc46088c7119923063bc8913116e12ac25189869163)))) (q (q (ReplayFast.packedGroup 6 0x146c2668bc9041a10ca049c5171b1a13bc1018d410a123374093803709f6024c1f08041041207ec0ca814704f61eb467982330f06083610180410b7647c469b805f1801024e04a80930a3d080e28b85051b190106020833f13190106666820d0082080c6428cf2840733341068ca50082080c62a8cf70836062466885171b1a13ec2728d0b151633fa106c041040632f4339820d03122b141f585171b1a106c27d84e518aa27046a98c9919c108363398cbd041a1d2420d8c5519891d264a28673808216de6428d4a8b6b2b6c87b8ae4841b145c6c6820d0b6a118465a45b5808208341018ccd0a2e36342da846119f516d628b8d8d08c633640c48c550a2e36342da841b19c213945f88d528b6b18140c485b519ca145c6c6918d1ad613bc9b98d7719aa34822dac51708c23632289c51708b63632106c5171b1a118c6a58c55092e145c6c68463199a08346528cb118ba2512106cccd1a0e10944a240419b0e08346668ca50a2e3634339868b0e92222465780410a2613c465b8671190e1b042da45138d161d244448caf193e144c2648cd50b6d22266668ca50a2e363428384ed193e32dc01e8671024e1eec267851b18aa32c23ddc12726a51d2628b8d8d041207ec3dd8749195d1eee1f587ba8ce7145c6c68cc10a12141464f8caf0ce61eee20c8bf48ce7333465286050a2e363466084ef231a32da2b0c1a10f7508362b0820d03f619cc056811501f627da339c5611112279c28b8d8d0ce6335c2388ca71986115c6634cd78a2e363466b846319b3118469f4cd7998632046644ca78a2e3634231845b1a7522262dd8bba8ce7080c2b085b50dba1b046668035194e342c3398888994f15844a245b58b6a16e45de8bc10a7a01424f3cc550ac2333467b89e7128a34da4f3c5171b1a08240fd87498a0e064a2b0c5171b1a10842148bf518aa1582101c20903f61d2428b8d8d041a08240fd820319b2329c27e89e699ab18048c14ccd84fa263628b8d8d041207ec4c69158994f08240fd8539033132660938bea990f32bc4448cc08b6f16e42db8ca707e232da642c51709f23632640c51708ba3632600c2771a1d2fd662a8cb1084e34da5f1c5171b1a13ec2828d44977f00cc03e4b7986360c4a5aac421154127066608d4f0836358a4c6c4fd03311d260a081908a2f263410481fb0a2e1d2428081911382145c3a484e71af927064e08a7984fe341a4e0c5170e9213fc5aa89c094c7049c01e9353266127063e485170e921404675474f9032210c9b147498a2e2de40c38749195e145c5bc85031a9e13ac6a085b50b6e05543a78cf3006630c4496c92d0b0615f453c474f96f2053c0ab85170aae1d24657898d1a4e315410682090e8207ec3a7823b0c1609cc91c833b14c64dc401590fd01822fd454a474996f2145c0c38b790a2e140c4e0857b0e921d042da85b70e3a2efc20d8cbc972f00d49924b79938215ec5bc85151a962e5c5f1803f26e630046928c8107ea181413f8d0a990304949994c01a6e64cd46914be3931a4dcc13c8cd919da335c66a8601063a2f8ca178c0097c74cbc4064b97841226340fd819096f32e5c5f18c8119ba00f45bc4c81807e0104600c27f19a12f8e5f1803f006a327a5f1ccdd006232ba5bccb7919e52e5e6a58b79268a145c2748cff19a2049c0a387b110260fd43028d0696f3263410481fb04fe0642553c31d06092a8628d8c69261e4b7228bc98d041231540fd8be3032a050413f85171ab234046408d890c064c1c5538d448a2f31546af8c87276622e43a087530cd632644c681fb0412065487e8c850a2e15ec3a48aa10e3a1a64285862911d617f4224846b013a1912550c98d03f608240ca81550e9e0cec1068741154210645cb86e518022de46a583b10756117c22892cd11d52e5e27b850b20f22e5a64cc98d1a59323e16882cb05260eaa643cbe3190a08343a982e90e8207ec4c690fd011e2492640c50b19012e5e2dc84191a1e347c6a0831d0a362e5a642c98d041207ec6b04be3931a2f8a28bc6070af617a4304851696f32de46c84c7ba6fa113a4c6c277050209f463d898d041207ec6438c8f190a33ca647c27d18f6321c6808ca519de263410481fb006a109c1f7880d0f0a315467b819318d213dc67f4c8798f609f44c684ff19e633bc6528c5519ee106c9544c858a16064a63dcc7b268a352a640d3451a89317662e8d3f083632d263dc98d0a1613fc10481fb0502064a63cc31b06292ace2ae8ab28fe300fc3f8814898d3146c8714aa18b6a16dc21193a90afe15f45504c6380721a0a62bcc5715c5317620b841f195d315e572857d15d52aae0068b58931b26344e0c5b90b7610246af451f9a76147c68c498d931a27045538d911a96180c9834aa78e821d242bd871d0b6a16e467584f50a0235f46c3851b15562a9c2be8c8f18ae114420e8d74954f16d42dc85b718fa05545534aab8b6a16e410185b718ba3204642857f0b7e31e45554c5d8b6a080c2db8c6918c631742df857f154231e6a11815508be3392634c5b50b7614ec1fe8c78980330042da85b918d2321c29d8c96980316e46008c518a8214f462c4c018b6a16e4642853f18c5270613e8d06931b09f44c68d068ce719c433989c119fd26364c68b558c0636424c6cd91028209f42bd8c010992049c338851511264e4c3d688432662) (ReplayFast.packedGroup 6 0x13d4283850104f209fc8f88f2f1e121a34792469184ba04c463c468d9e5619c42ae86c30a36243c2658a9d109a211c421878f105e2214980868d1daa3b2c76e870904ba3bdc18d836524a1178e285827f1e6510e678f809388e23192048c27904fe47c4048845f08ba11447408eaf12e610e470d85e301263af475584ff09e63aec75b851b121d178e01c82490f8e210c40c8ebf1d7a3aac27f84f31d763adc28d855d144510e61ef89730c06091c3e387cf0f9a1f4c40c88430f4621ec70d8039012a12b467980b501ee03f475e8eab1d0a339c0dd805f04ba48c4191831d0f7e04ac2ae86710d22132c21b87070e0611ca048c88709ce024475b423385721f2a048c27f1d0247c413f8279110e13fc27c84e71d66023c048804904650f763e585db087108ce2348eab1d7a08cc15482b71186427c7578e9d03a615742b99245144908ce0498ebf1d5e11c42ae82470f8e20644218aab086d024622c8eab1d020f7404886131d09024675b80931c3600e404840938c063afa048c9731c3609243e787a30f8e210c11980ff0166024c0488a670bc619c475f4a678bc218dc268855b089d221e4438eb294474ce497b490f8aba176c2ee92f71066132a443c90f19f6023c45c827923e2182467c8a230b2e28d475d8629250e19ac20e877f14ce500466c888717fa0d044a64a23811e33e44878cfb04f247c49228a3517fe4a1c3358eb91d6a3a0c39e877f083a146c297882114460bcc60c4bff811e243c67c86091d7609e4140841d0b7e2ffa67fc41d0b7e146c653d10d18d11f2e07f80390f9633ca632cc4b083a16fc6538c4e887303fc04a843919e5243e67d808f23e2182467f8ead0a0a47c47528ea71d5216fc67c82790502243c6328bff910e173e1ec85d10b9e07dc39f877d05d226a2443c90f117209e451a8629250e221c66c8c1d06822ffa632c53f248a500491f490f98ca299c943866b0efa243a67fc08f23e23a9467c8ea719f61a2c361851124de165c4878a6699f7023c8f884f319f63a9c7528ead19f24b7a67dcebb09e6023c759841d19f2299c3618ebe94cf31949378a6698c34a1c8e84a6794ce318267cc63317f228d267bc8df0a6133ce01c935a99e3136c9524ced8c0619c440f4823889200aa40fc823103e1f443c58cec8d631ac4a6e4cef83f60142676c4cf19d700141254ce589120832671c6a30be222e409b817319ca083c8708ce299cb0284671c2cb20fa5202670c8b904f20a0402485550e0a08ac39f88eb0042254a66ec8d11469324e05380a31111300e6498a9511fe300a66cc7e30e7a1adc2fe8cd78c9e19aa668d0f9089d274e4e889d513a627641fe853b203926ee4dd89fe999b4a9428e449995ba2b9424c8ade99931a1418a449f893e332424d932c9993127c5e784a5179915be2b78cc78c7e113a487c90f14952ff650484a117f92d3e5a78a108657129c19547a1812a070c01b80b50f4205121edc31d07b515de37a85768b870ef42e1827a8293049c0e180370e9e1eb40a44cc38ce24cc20fdccc303f533164968aea9987150429f8bd4998309ec38e8cbd877a0eaa09bc511032a04dc27181fd11c2111c2bb449f97862eec24f8bc0961b533458a8b0d0a7a2c4254dc5830afa2a6a0d8c1b1035a00aa65bc6e50d5a0c5265ac53b175d32c626e8510995f00bc9764cab9bb6106c7ef4ca78ba2173c0fa92b892c7258c8f74ca582d204fa3d7c1f70f5d327e1df8165041d252610c82ff05e60be45f48b4915d6327c943805122f62f1c3b38be50a82129c9488871112225241e28ca522f62f945e38541280a189c5ce4ca58d4a519a4a4c94928660cfc1a08b9d280a2ba435b86bb051e18bc2fe4c9f85fe18cc5f44c99a7ce0dd2643c643047e1cf43a686170d5e32aa642c943133532068ae846695f3134c57c4c5d86ca429a62ac32905d530060368069041d2fd622f8fe897e307441074be38d6215443724bc9814a083a5dec359032d2cb60888752958b180c969888b0fa24fc252bc66904f501060208a5691b7010446d426f808209ba4bac04112e91676020859c9517010476648dd8082237253cc041264d279e02093c88033010400c46df80821b7a4e0c04126b1228e02088a2931b01046a6493180824f1a0a9c04102a523d6020893091db0104596467f808219fa33cc0410cf122760208f6c9113010485f484180824f823ddc04121b11a1602086848eaf010493b4753808223d23a4c04124f11d0602088ec8dc301048d840638082018a36ac04120e519ce02090688c3f010444e45bb8082187a2dcc0410da916de02086e08a3f01048564517808243b2289c041218113be020909a8963010484c44338082425a096c041025909ee0208756841f0104107420d8d5e1b92104c41f08e2017442084b08407010452b84108127003400280b2808301049a28092808329e4020411b871e405a049cd4b19021d4c3a0866b0a2e36346a5809308c6320408d40939a9616dc6408d6f0126080c6b540938126352c6408d770ce2145c6c684631992010494c8d510a36141c6728127006e1eec26742038a2e13b46c641fb978214f45de40938a2e363410481fb01262f8c29c85090329024e1018041031e35140c28cdd04f633cc28b8d8d09de350409393930f5a210c01e82330126330c2898d3b07c216e42dd91f11a6e)) (q (ReplayFast.packedGroup 6 0x17463d993928b7f3c540a48f2e80bf017c2df803d048a1f3c2e7c7b3024e4e4a2dfce7307c300f412287cf0f461ecc9f981c320b5017e02f8f231c4e1e84787405f9c5a08d402f8f070f423c0211acec30f423b2202fc5bf00be08d401b812707c219b433a8cbf0f5a1f4c3c1825d012a0c6ca428ed68b7f00dc7958127197e146c9d387ac8ab71414276845d20ae3c7444990488a8713e42aa84c708d113460b281ee899f11cc4f489a912aa20a495b44af83ee23aa239c95513d214fc4d44439811e33720f7c1ef0676185c31a4091850202420a2c1450f621f349618f1c87bf1c2482b4325940a25245dc432385960dac16840938646024c5854323a9d6127458d42d993a608bea5089d8816b156c1f840918122116422b827f016a1144941924509323f0a05ac08f0122116413f82cb0a3a259402480b5010e06ca05ac09108a2116422b827f059614747e186090c86259487c85fd0c52491451a409389422c42048c27f0126024401c80b51dd63eec0dd87cf0f4600f47e18fd108be4a0c7258095218502d6049809104f200e48f88fb31f763cf405a87c71dd606ee30193f0816b1e144218403083a02d42738fcc816b3f246618fd08127024413c91f109da117427c8fc304fe3ecc0498ee31e723edc7da86030f7d024e2388eeb1f923f3479e86030ce2146c02f8613103e101a048c27f04f200e40a086090092024422c845108ae3f4c27f84f30d22024c05a812b059606ec1178bf90dae1a743678cf911fa5084672808515e64fbc51b84490c7e00ac19d83b1027e0de4189422f8c6a41ec47e85fd19ae1dc435141bb8d2e18d483d8498825708fc28e864322ba4a9424490f9263618d40ff90a48127115c22c84f30d2213fc22891f10c56185c29780930a3a0b2c9228b0d1f99024e02484f30c5617d42f884570c12021c0d990a30d45024601c809101263f4c2798fc308be3eec7758e4b0572025401e8fc91fa2049c0e1874f0f35024e282845d1f89024604885051fa502468f880911f7a3eac79c8fb909fe13cc7db8cff1f6902468f88fb31fa2024427f8fd2812311c47e68497025500e6140809100723a5c2858fd280730244140827f23e2024c05a8fbb1f86117c22e92831dd63a5c301850109ea3f247e68e4b1fa23ecc338855d0a3600e4265930b049102d62288fc28127024413c828104fe47c40498e970a0213d47758fcd1f663f2405a84591f7502d620e86032506392c79e8039095e31a2049c091050209fc8f880931dc239f4280850709ea3b9c77482d91dc9024e04882810c0608cc04980b50a0e3f4205ace1108c63a52049c497012209e414091f10af6024c05a822f09ea3ebc0dd8fc6825710742df812a845f15ec24b8e931d1e06ee20e85bf08e204ae627822f0b9d02d628084e71d21024e04882810126140474b409381220a048f8857b1f660b647e6409184f247c404885010a0e142c27a84390a8602d40498603025606ec338855d064640ac361885d110a222c42187d119d61342191c55d0862125c2388bcb0ae615c40f9873b0e8e1744335849e85b311c424b8c648377125c82c90270d86178a095d02f20c23d6c20e905b0a3633b46344093a3e2024c818906320ba50046254093a0be125c819809320c902d62a184390122142c283850104fe47c405a903320ae41942fd906708be146c2ae88d51cf6243c01c809504924cf43e340b58a8610e404884f50a0e140413c91f10d06133c04a80390572180c12587cf0f4602cc05a82130f8e206425687cd10f61f4c05683df0d1a06ec23990591eae35e4361805f26ca097463188d30d2648c416c8325064619bc383812b0f8911ce301824b0f9a21ec3e38843103219c4618855d0d1e1d6c38184cb086e1b0c6c08472899f180c3e5824b000a133c22f8e771ce61e3c36186712279133e301904f20921b0c28d8671227a133a3e5c6030f8e1f34421887b0f1e117c3e5478f8d1a39dc739855d0f1d1a0e3418e6108be4082341c6030072221c12543dd85720f722f1c471083a16fc6298bf9189d150e21c809109ea141c280827f23e2178c34185432032180c22c8691048e221e3e6887b10ba1b0c815485d8d1e19c481346838872178c301809109ea141c280827f0d0611642288691048e1f3443d87cba09e1b0c347867120911a0e34186c320791a0e3418e6708be40d2341c03905721a0c33890388a8710e42f1809109ea141c280827904fe150c30190391e9640f43dfc6710a36107440f90e28a87180c22c868d0d22091c3e387d310861efc2a18f591eee4d922a1c6c3083a16fc2a147bf8a3a156c952931b05a64d947ac8f570f1f19c428d84ca8d230aa483e8ccd2285150e3e387cf0f9a1f4c42e887b0a861a3c969851b0cda3e3c3488f568d1b416c8308e790ce21b0c15c8c628bc70244285850723e240cc83380910bf60244285850120ca024428585e32086114482b45e38122142c13c841d0b7e146c6538f5c88730244285827f1e6609fc04885071e5e47c413f8f0904fe024427a8f2504fe02442808f2b04fe10e413c86c30bc63c542288f1c8bc7146c20e85bf0a86215c3c28c691d9510e604884f50a16141c280827904fe47c42f1845f0d1a3c2c7988f2708723cb2346cf2f1e123c9479586710aba146c26588450f0e21246238eca8bc709fc71680910bc6) (q (ReplayFast.packedGroup 6 0x9b2325c18b02f6083a1a1c2a9245a027414f93910bde185415b83c50c9603d44ce808f050636d43378011005a012c1368e8106360d0c3f987b30f2e265403b466f856e36d491682a90cc2038c0388f09044e047422f8eff0986106c2e54661802e00ac13681ad061217ca326c2ef1671192e9578615078a52ca30acf9f056e3baa2fdc935041d17d6098802a8be300ac48280d103c5156e353853d0eca45ac325431980c2516a167c76f028b239c38e4091811e00da02fc6f5198d00e624b8cf8806f22e401b863300be09fc048833f04f200e402493670aae051416783190ab623ac0fb8969037a0ba44e3455b92d2156c23480a901460b8c4e3431988ba4fe426342cf8aae4d9c19f8141026e47244e3413791720f3c06b403780be024413c8137006e0b3c047920f0c12117c2f188b90c523362167c08f006e117c2319245117204dc01b845f059e18a404882790c120c621e7c8e1219d0b3e01b805f04fe117ca4d809d08c6024419f8279007205043048049011e0f84024909f047e0b3c043821f126a0792167c09d25f608fc19f804910d651ac031802b11d6238427382cf035e0f3c1b282d98bee0c4a01bc137241e00e40a082790122017c09b808f117218a413f833f0c12012401b83c121921954852895303fe07dc1028061014221dc47584f909ce155409f82d90be217dc18782a48be317f48ae864114ae11a216cc4e709f213fc29c812111721d1434091670aea17f414c83a905b2331456d8aeb15ca29548ba8ad885b313fc9fb92db11a900de09b82d90cce19a422882790122017c04788b90c520cfc3048049010e00dc1df916d0fc61a143a285fd0c8a08bc5b6829e845f0c2414e802a806f04dc16c84bf08a2117424b803904f2024402f808f23e200dc4f7827f012208bc1a082ed05f2278a117c5f11432284c4f28a11140e0fa42a0822f142917c61778b63169a2d7c5ae872d0a822d84117c54d250100de13f807507d608bc01b85f116062bec583821b0eca484a2f8c2f30be22b4a2f1cad711fe2b6a2a1d0af258500de29c8b0d28021b3427984d7062a00da16cc03904f2024402f8137011e22e4314827f23e2182466c82d9011619aa16cc8d10eb21cf43b8854305b211a4218822f0bc62b4c1798b068bc7178c2f8c34105e62b0a2f1cb0315f62bf456385410b9f193441d422f939e272c1a089dc8127024c11742d991a213b427c855b26aa0b622a1d07d135a11a42d283b1087225a209bc5cf026e182431a85f50be23a1c02f827f01220cfc13c803923e201240478087028a178c22e8451098e150c94f870504562c6467088eb0e761d0c67145e392d2156c23489c712a60b948a18cf10a39173e09b86090c6a17d42f78e8700be024419f827900720504231808f010e133c1e7c049213e4e449dd821f11de24d400c895303ca139c1b281ae826f479c04783bb0c1218d42e78841079e2394048833f0bea17c42f78e8700be09e401c81410092178c23181e728d60b940318a7902ce05ec09b45e381220cfc1ec8a35098e0eec30486350b9e21041e788e50c2e17d42f7827f007247c402480870bc617ec914861508d225a42ad46158bea17c40a08457026f1a8c09b45fb8a8605ec05180a7041d178e47584f909ce150c22785d1836615d22e7c73b23c516fe9148b0c899f0b944e342d981260b6221cca35067e4544122405f811e22e402f8145092e234404882790c1233e43148319a41e3364122cc03152a129c9378bfd06822d3a11ac6f50ae1051624b843880bf09fc1548091067e09e401c91f10c12012402f846308be116406080d5019a09141f0814509e608d418c82c3099e00f478d8ec51de63b640e2831d14d9133e8248cbf0f5a1ec442187cd25863c6c76c93891e190c6618c92c30f8e1f3c3e985cf20363d348928f6e86333c6c7818f0d1e2e3b4478c8ed90aba4e944199300846b118c22f84590092182419f80c1019a0f840a288b90cfa08d4161831911520c4c94e83930d4618cc492423588c6117c22c80490c120cfc06080cd07c20514164867d09e61a2c06688b90282182403a83eb06260c5435a83bd05160a4c1b881350bfa210431487590dae17542674145a0a60aa40a282c304690f8645c88e3067613441edc73d0e9a19aa0a2cfe9038a0512122c05f08b2117c23182a904f200e427f84e7046a0b0c78e803d20ae41248298fe90c0645f211acf5120ae40d478e86611ee506be0b0813e80bf024419f827900720504304804905960b444b2805f08a2115c28e8c87015224bc122823509fe139c952931b035e254c3a3868911e106be0d7869f21f20814484424586ca497211ac2cb00be147422b896504f200e40a08609009208d4279812b254a185498d82e912a6081434f423580be0b2c28e80490152259422b80390282144426d80870055017e16882cb0552024413c803923e2156c02f84f309ce317401bc0371c5a00f412287cf0f664e4c0928e3e806f08d41ed81c3006e1f3c9618f14806f00dc3d987a327e50f6e789903b20823e243618ac4846b00dc3d08235048a1f3c2e881251f2508d601b8edb046a0f6c798405f8ab6017c73983e11e49017e2ad805f09fe16fc7338e790bc61f1c9618e2c8bc7157409387d310862d649c493311c66398c720866d04ba0d945bc45bf824e00dc2df90af0489) (ReplayFast.packedGroup 6 0x82433982b71b523bcc0818a2b1422097c13b8a0906823b7a15bcdb51e3a040c15b42098c2a01e41108db51e3a109420f8eff1e12116410446e380f219cc371861b0552088430a8423013a2c4c12f827707a20f4c8a081f30e761dec06b8635002a179c2f49483277519ce211867304411b8e30d8db51e3a109420f842922323c2479586350a9629fa36cc1ff03ee0792367c0791e551ad6321844f0d3e15b432191430d3e535c1bb442380f2108c77b46a780f23a022f9c09d0be62f9a34fc09d0c86450c4bb844e8c2b01e49fb4037806e09e490842b7945a0e345084209892234aa086c1b521f101e611082a9056e0aac15c8e551ed2027403c80e504120ba49f2808b0c2a02146ef82830dc63fc421384290d3d02163a3801700860434042891d124e0dda30ac0e5242218547ed845f0122461a30acf41242203d416986050d9e51846ef420980f20adc1558f690572395411082090c2a3f6c22f82791fd2377c22c841f0922513c7f0461581ca0f0430282791bbe106c21284271fc23fa47f880710bf22cb47f687c91d390826110807901ea0adc15c8e55128a3f6c22f8fe904f2377c880803308b212447f1944f1fc211c410482fb182d01e615b82ab1ed20ae472a8221055201e435392110d6a3f6c22f80911fd218546ef46b59e82484435a8ddf083610942138fe11fd23fc430c84111a5651cc292801113b6131c84f85cd0ead1ad616991f11fc24d949a687d68d4f027400b82db05ba01946ef93451fb6117c30a8fe880f30adc1558f690572395411082d305521a9c9088f4100f2117c7ed86cf1bbe1a346958fe126ca1f5c3cb8bbe80f348447f480791fb6024422c8ddf1fc6040c2dc8a211a561ad203ccf4124220b4c30286cf1bbe016c08180788d9f47c44818fe08d4f1a9c22f89451fb51a9e00b809d05b60b740328ddf1fd2040c3538fdb08b212447f1944f14421ad62388fe08d4f040c30289ea8d3f2fd47ed469388c20d22346d40b162519ce16d918680cb010c0329265043e23722f9c09d0ce6075c03687528baf479c58945b99626449c51a434387820b7430d83428b6f0c3c2fe44bd9fba376420d8fd68693010c0fb8329029a07921a1c63505af1abc2db42ad8086499447089e684430aa416b82210b720ab41dd911b24761dfc91e81f327ee0d0c52e9391013a0a7c84f85170be600541978cc886870884211868c8657289c2c18a2c855b16e411082d705524fdc34682ad1daa26b49c8809d053e3c542f78641050236d419584bd0bae3bfc231845f0196212466b92c11e5e2f7c3b88343083e10a47848f2b081a140429384ff1d023c941a48f328baf17bc1408db50bae106c21284271e123c7434f8f2a8baf0a046da82771d96016c2618db50bae3c72195c68d04420b5c9fb82a9055a3b549c88a5d050236d404e829f135a16e4a5d86931dfe013c231845f213e212466b8f2f231e06a408184290ee23cac28084ff03ca3ccc0fb870906551a4e2f7841b084a109c7848f1d0d263caa34fc40d0cd214ac28b432b8fb20cac52646938cd2198428b45b984420b5c15493f70d1a0ab476a8d030b711a361108ef68b7329749c885ef0bce19042dc86348ceb186499d425b80b600d403d87910f321f4c40b825b0bb222322ebc103096700d4953807a88470ab476a44039de211c47774349838a1c2455943438686108a110c2d705520adc15582b906923da46988e5514ba4e442f785e70c8216e413b86351e820a0426182b71bbe0aa41558f69135a12f488d8663057239549c885ef1fc629747f4866b0ee20884212841f08523f6c7f08ff108c61034280852709fe3fcc74e8fed0bae3fd2110c2b71fd2377c02d803305563da415c8e5505524e4432085ef135a3f8c04e8d3101ea01ec3c887950f321e1441f881708063f845448221271a12cc7ed84631fe62f7c1a1434985720aac15b82d705523da46988e5514ba4e4404e85ef0bce190414f85b90c6a0a046ef867529760d2491d877f247a07cc84f85f3002a332233ac5ef0c2a3fa422f86691fb6145c213841b1fe23f84330c52b096e103230ac429084a3fc47ed8501009e3a7484f84ff09ce06e47fa8fed0c0642c22ebc67114c50d0e54d8b7505da308a16bc3431dee18544ce82a90cea0d0c33085d725f629749c88ddf0bde179c320828305ae117c7ed84c30b9613bc34942d7855226b47f18a5d1fd20b5c346944f1fc211c45b582ed182d1a4e2138ff08cc3023c30ac67506860aa430a82830c361a7c9fb93910bce1a9c154867506861854141869f27ee027414f93911b52271ca5d86611de6117c3348eed0a2e109c20d8ef50d263bba330c425083e3bb43308eee8d3f0aa430d82b91caa377c9c885e70d3e1a9e8a883d30ef618d234fc2a9013a0a7c9c889c729761a347f4845f0cd23f6c28b842708363fc47f086938a5629fa346c425083e3f6c7f08661809e01c43304615855219d430a809d053e49940d4868d030e087c2d281e48d1b0aa433a8615013a499400b821f11d518569fb82a90cea0d0c30a92af138e52ec2eb9391013a18cc2f3926523a61a34349845f268a3f6a349c043013a0f847f48a9505f21a462538bb28d1b010c03286608baf0d0c2eb4661a72202742f78661053d19d61a186751ded1a0e92983788ceb1b641a1c2b7055a0d0c76a466f8b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496249ac089011e0d4ca608929818e02ec494491d968a2e6c5e78c7f17ad181630086051e652176303871102a51bee1bd86f70df50bee30386790d450bb653082f1150d022642e82ed011247fc07180e111f60bea487c2b921410bee04491ff01ca2174154894104fa0d647a280b7a93e41f2044c85d0552022413b83590116496417d408990ba0bb4113808f00ca0aa4044804b03ba2f1414182551942243c13080e50ea604b48da802b0e9a1cfc05b808b11e20e9c04d9137028e1b92487c85d05f5030e07188fa81132174176808f00ca0aa40cb87af0186461c48783b1074e1bcc04486db08c209d2044c06505520e9c04580892369243e8498207011e089c63b915b00ca241c484d3df22660a0a483c61b11392176047885d2545240e317888691fb1e3c1d448e5987630a46198c0f2346226c0d148dd87ce027451c86de91b30f04057865f07ce1b7a469c2dd0505230e13a83b0911b2af42c1857d155d222e3a6873f0dc91b1e26086c6856f0adc6e94887a2660192442c6191ecd1e3e1de827b0a2e1e3a431c6451285217606584c3055218cc424c08b00ca1f14335483f883e381a419cebb20ca3cac7c881bb024a27323ebc7450fad0ae6277841b057213bc20d8e60905b3ea46e9841b1f6504de9ca813686db010c0bd818b096e0db2414d4bb13de15043e4481f8b062a4a176c33d05e20bb2150c64105411f5e322869285db0cf4176897085573d841558eea86db51ac53c42ef85f20bbc5af8b4d0e5a2d82150c36d054106360c6818903c51f2e22187d88f9352dc17c94948f8b1dc41d847c1a30251d23dfd25b216d0cc6198837a8f63010420947ad96de0bc462f47a194ca0bc454f46e391da06da15cc2b91e1117ce38986e282230444085820e85f7286c17d85f28f371a4c13d44038036100a3ccc041081d1e5615483a68113089c07283c106d61a3410780c701122aea3c8c4e7027e254a3c7c6f70bf9100e00884028d7346bc35c85fc8f07292c5228a1d141e068c85a88bc8b7316e44fb475b8cfe14523abd1b50e7e508237dc6fb0bf91d3e53e928517b91c8e8f182290d1a1dd41d74707878209bc887407f81f601fa381c76f1189164e28e859308d91b8e38c827a8d9f117c4c146b586d6074c1d646a783be4aca349c6bb0d6e17f2346c2d3067a0f0414b836b11c2083a33ac4c7146a25a2339c0f105b6131c51a949a8c7f18fc13d4615903629fa2e5c297074d13be46c8efe897b0fe40154423a35e45721ebc7630eca317a1a4c9ff05fa2f8215dc27b06f61a1435f410186d60e9a042cbc305fa27da03cc4bd00f2375c20b8dd480f3107c2128fd480cb0194154906b07ae0214483860b04fe09cc13e908f247200440098015054617bc32080791fb6377c15d841b06923f848a4841309062d9c8ad810085770aa404283d7120e26b4032906b04fa172c8a8938b297501e6154808507ae241c032860b211e004c14f83bd054619042f78b17002209f403c827f20d60aec1e28e5b1b3e108c2128427083639bc73b8e6109de104c334852b04f517ce1788b388b9702148f385ca8847479c5d5408587ae0aa4032906b05a6108c7ed860b04fe09cc84792391bbe48447a08011005a452402d8fe108364d943eb8797273201ec0428e128baf2a542dcc2f91755108e1eb82a900ca41ac15d842300f2396c1e2860b04fe09cc8478d9f2422043c00891491cc2106c5d5442384fa01921ebc06505522e9a1a4c34900c90f4e4998722869309fc4168ddf28563fa215bcfa9084a3f0a156cdc91f2e106c7cc425b9b923e5c2138f9a844307e4105811c841313e4234414782ee060c107410f87a20f4c0fb923682034f9415183770bee0c5207ace4f01fe03ec6ec408581f6377a03ccf9f0576392a032c22100ca0aa430a8085084603d404e8079002e04046da810f055a51fa080c2a9044201e430a8423013a021407a845f00ca040477f9211084e106c3678f091a5618648a484c70a4a51cc00889db0b9a1d5c06b410181ea0aa4042822100ca484434690a503ee48ec30a8423013a043c141833f1a5618cc22f849700f20b4c7658eff1b6a00d402d8f0910424d943eb879700f60be40808c21020a12fc60e410f83fe1a4c9324065821e0aa411083c10c2a03d421182db0be61a9c16e808508be027403c80171dfe00fc0328db5084e106c3678f090bf2486453f8f251e2a049c28c81470f5a11844218f2f0aba1332087c0791dee043c104827722a1043e15485d701eb03d430a80850552088407282b705d2117c045810f00f236d477f84270f821b3a07ac615010a0aa411080e5056e0ba422f81110e7e0f5c0458747021e03d403c82d305061b7438f8bd91b523b0412d8eec856f0adc30a8085021e01e46da845f1dfe106c9c78f08856f01e477b820904ee2672104c07904ee3bac1e28baa810b1854211809d04420aa43818209056e48440429265008e28d485281ff0b4a0d22201c01d1275021611082b704121854211809d05520394a3f808505d10ade13c82098e061854211809d00f20884154867324221b8c2dc865524a619ac43182091a561dc43178629056e1ad46d48403020628822dcc22124220aa42dc828300f236d4212841f0852446478486750d9d1c0e03c8f1c8dc7509c1104673884601e411082dd0dc619ac50588630ee2) (ReplayFast.packedGroup 6 0xeb4364836d112e2bd48978855146628f40f69434878f01941be82f911ca086c8468107185a30dc3d388271f9d0eb63c1836d07920f1c4ff89fb289a27e21b6ca19142628543b2882507fa07b493842ab811200dc154806501161a9c1e082f085431a7c26e915c8203483c08041df8eca45ac948410180d60aa4314808900ca077c150810104fa09dc83e90a52422511c07485251eca0aac48785b8855713e427f91b90e45040615081df00d604043d788b70555040603583c10c5e022445c8065055205dc0c1923920fa0a0c13082db11ea04040a342ab83be01ac1548633011602243d782e904e64a0c2eb81df00d60aa4319808b0f5e0ba413990a122b60a8404488b900ca0aac1b6866909f213fc8dc83ad0e450db6941808912d2040c54a42ab80d60aa4319808b0f5e0ba413990a1078218a404488b900ca13bc487842528e629fc4b491550d6a19a41d642a180d6022445c82a1055609dc85280e901da23ea155c1df05520194317806b054248e483e808911720a0c13081550b9623ea0efc06b07820aa4319808b0c5e18a4044806527ba4e5415082ab04ee0d3486483e703be117c1b641df80ca43241f392110552022c04488b90cd61cf43b883b10752077c14c83650bfa1eac28e846509fe139c34442ab80d60aa403280890c66022c9ee93950542240c31488b905061ebc8ad825f23420aac22f804f0cd62b444bc42ab80ca0aa4044808b27ba4e5445c82ed00ca0f9c154808901164f749ca83c105560db6334846104f60bc62a686bf057319e43ad42a1832e09dc85281f7040a4d2a035c2a90c66022c907917b055201ac150827f20fa26b414082790c660bc494082b9012212dc10442b9855209fc178928120fa4a0c0c5817b00ca4d1c451836522da0f82150c7a1008e1e8410f8065055201ac1b6907d05424284044920f297618cc045862905e24a04326817d057213e427f91b921ae06a41d442b980ca0aa483e82a105724d1c45186b503521ec2326c06b0f42055432647a1855218cc045917b011218cc90789ef29760aa404580650f921e8419f83b1074e1dc43dd866b0d4a125c44c87db294626da3d0c06b06da18cc90782f125020194154907d05420224a5d82830a9a29fc48784f909fe1c8e86b83b08d6b13bc15c84250a56295c4b4436d80d60aa4317827d24720db4326d15b28450db61548633011645ec154906b0552019413e862f24724bcc319808b011222e4907819706da0eb413d86a50cd6125c4f787c90eca14e4a5d86290c9a423c1d88011082620b41f08c770422171c43888910d8a1a2c337c5a321ad1936154806504fa18bc91c92f30c66022c04488b9241e065c1b683ad04f609cca5d852b16ce20b41f0c089152a0be4326436d80ca0aa43e242f1811220a2155c2a9109101ae1548633011618bc314808900ca01ac13f82790502010c907946b13de19bc0ec80870d6a0aac048845f08b20bc42a6848d04161ec2155c2a900ca02240bd89ef0cde077c0ec94bb008651ac13f8075015a4d1c1b6864b11da0f848c780d90f92423423289ad152a0aaa35ac065011207740218281117202fc1e7466f811252ec1548065008651ac13f9265213e02641788b8b0a821f242f8c77d0456537a178c64b0e864d1c855809080d7483c03542ef8c8a17f2035c06b097e0bc4481806b08be022431989ef29760aa404580650f9215045c5934705dd121e0c4828285df150433484970c5e18a445c837d05de07640ee81d3090e1ebc19f92350be21d1449988fc8be309ec352889913e90bbe334862f0c5222e42308455075a19142fe86790d0a435c64c82ee875b18bc314874512661e3c1d642f180d612fc0358669055218cc04592fb00ca0f9c13d86a525ce0d941b5835b011202749ca8903092e27bca5d837d0f92150417881d9073a0bec41984870f5e0cfc44c923513e90bc6044863313de1f243b294bb0a8201ac33482a901164bec03283e704f61a94973836b272217dc04e93951206117c24b909f08c242ac0088015164a2f7c8a490d31382121c14182110cde171c35e887109c6224451f851485df118486b83ac80d7022431989ef29760aa4045862f0c520194929866b0e861df43b887c90a82221c035949b1716129c17883b103be07740e984870f5e0d341d48c991522439c177851508b212344dd42ef8a9a1ec2035c6330c5218bc154808b0cd61df43b88887011227bca5d87c90a821d0c032837d013a4e4497389ad0d6a4e542fb835b06ca0bc41d886a31066121c3d7833f069a01ac246854d05de27e440a89f480d7081403281df055202249ca88b90f6201ac293813f0be1121e64f89c10673241c14142f1843e0ec2176c8ef22a908b626e86888223135c29840b78096065a044c2a901124a340458935022224ec90791ff1e8a39ac05b4111926a022403282a900960774088835301ca1c8c3ab4111926a012c0448353011e530411680bb125614e44708065178a0a0c8f1875906aa47cc90781dd015a0aa41dd837d0672125c0858111097204b40ce802b04ca51dc2a682ed05e2297c5a19285119e2e12176c06506fa2524176848719061eb46048c7f18e9121e446848685db2ad43d08aa505da0fa45544949970e2e3c4678a68867308b41dd91871302242c4838131067124d6044893506a6250249dd0e504f2)) (q (ReplayFast.packedGroup 6 0x2232080c2790201170e3bb85c2845f08fc11745698afe15a212bc1f704ad212600b893e85670acca18483fa592254a419c5e712a10c362fb830c90531f244544301805a0c02026c2c10099209610b90cc8df31be457c47e782d247623edc4a32351158e0b1856282d705ac45f408b811622e23e4d4111171105612a84148f8b1d344c9414b8066052a3e0c8b513d91eee25293788f730edc4cc41bd805a06f23d6c09d05864c7c01585b7835a16da3d5c68905dd1e9e01f926a85df130c45c82ee8f43028405288888f2b17dc640479188ce113c2c6846c8f071df4956475b97ca2ecc1c78a7a8e9f23142c784f70ae11d2633386690fa90c1699f87e706091c9e1658579054d1c8e98d82c88af30b2c1b282d0866b0cd419d82410d250cde19b892e8aef15e427685768dbf0e6c853895e8d9310847d146b9a02640c420d8e0a8d6b19fc29946b387360a9a357c295059516de00b85b706f11a9e09c820e8ceb360c33a8d4687cf2e441f3898507121d7c10b8b57050e303234fcbb3173201444908a7a8ceb109c6544673a00a006c3dc44c3811e130a2dbc2930b6e0dda1d1c3a3173d0f263aa83c88c9b17dc32081ed04f5189e46f853285df23a417745eb80a21d942a081c914e5022e359808a8987130c2f5461594e62eac1c78bc68bd7259c045c4c30115175e8b486268117022c04794c1230e038407188fb0f5d16e6a27861916ce103224cc6b904f5022e9078359044e0cfc0168281069a17ac045805115ca2b7456d821d15ae1264a3444c595d616e456d408b811613122e5cbd121dd16fe9b783108ab7156c57245bb99a217f22dcc38f14a916663a28862869316641a48429083e3f7a2cccdd91fca10847ee455b95b62bac99b8a548a4b327ca2e916c8a2f14e42df44ef918e0ec2243c41f1df110761b482ba882b32842dd44038bde17dc35f851687d309bc3d8438583fa02ac47142bd94e20e3454042b5870a29c2159c37f071629ba158c2b3056a38e41588e28856b0ad415e8ed287cf308c6178bfb18720fa45b443e1862a4fa2088c16b02210f26493802b0e9224621e3c6af0b850eb61de820e86db00cc6de435b80de059c20a40b7816e24aa152c2a51e063c642108dae8693375c20e8dda860f237c47181ec825b2384015812d03290aae155902b085237ca155c41d107d0a969e78429083a36b2150c50708d10a662a692b083db185c35f41e7803645220e7c7af05c5057611492ba826f1a4c8fa408982aa0ec2035c187090d0196102827705d100e630b854d0d7d00de0529444805b0224154803700d600b49b38b13007204dc03285510ab219d407892111aaa09e493a872708a2243a032c039026e41f401b8089055200b49b38b1306b201ac1e080652502057432f921104f2236c89890a11222109c21484ef12d211748dc88c282bb00e409b802d26ce00dc0448065055219d41158599008e0ec209bc02d06b20aa42ab81ce807300b41ac863100d60f0401b808900ca0aa4899803911b215642638a3529360f9c46e86df0506511c16f864a80730aa4032808900d600b43188359226600dc9b38b13026e09e41308bbd272a077404e93dd007202bc9e890d2826f0a0c8e48043026d00e61548089005a01ac22f804f08b2427c2488039293500b6016855501120aa4016822b011601ac45c815d04ee0ba410280e901da23ec9a5415d82ba00dc04482a9005a47cc527822b00d6073c94092830d862354303808b117218d430d82e901d223aa0e7c60b04fe48e40cb415d805a08ac154808b00d6022445c806527ba4e542aa934b040a2384174808d010b09dc0cb402d80d600dc044802d04fa09dc908867500d60aa4045802d04ee0ba4074820503ee0b940329447011222e49ca834d26960574042804f0f210216154806b011600b413b82e901da48448a4803706a60a04042415d86ca0c4c2fb93ba810b022415484c7146a4d7c589402d80d600dc044815d005a0a640f6822902ba00b483e806b05060b6c30d8037011201941548f450cea18d430480850d1a055c02b408585b60f048a182a50e4e029430a402d83da0aa4045806b006e0224032802d04f2010c1728f4503cd00b60ae82830c360aa40328089011601ac9ee939522b607b48f182290f5e22e44bc804f005a06441e0881b05ce065c29c8775006e0a84a39835b072a0d940428051069202243ac80ad00d600dc032837d039e0bf4253874f176e4d7a0e7c0ad011201941be89fb140226cc502855b094a073c2c1830726be11847c942a18552022c035803701123d1433993bb05cd0a6613c92110ce907b6044803719290576154808b00d6182c13f827324721ebc174410184520eec8789131120d01ae01b80890f8100de035815d00d6022408082a90c6618a4317827905022f4c01b90a501d207dc03294470116100c45c81ed10ee01ac0448101055218a4317827905022f4c852820521920194a2388b9011a061c19482a105320d942fe84dd027d0a863ca806483db01ac0808279214a03a40fb8281011222e4475403780ca0aa486490a501d23d94908820501b2022c044803707824acc353939500860ca41508465238619a413d85b90d4a022401b82a900ca022c3539211080622e495980190542119424b8539015a0a1403a837d055645b435e91d9027a145434583c70f06) (q (ReplayFast.packedGroup 6 0xda63b28ad506d1036e06d89f686d31d9436242bb850e066c0ae86690cce246c317862905060aec1d584c3117224cc0cb92f304f619bc33c803885770afc0cb92f322b6130c45c86fb06d2153415d42d583360a0c48d8287057e4bcc8ad81970c5e057433384c311720b5445585b908f61f5a16ac6290c5e199c33484c311720b541d589330cc209ea16ac4c311721e3c37d87450a561a04137428783361ebc852819725e6456c314862f123605743338669098622e416a82b7124e257c4bb916d16ce22ac63b90a70d260844115851508c20b3432184950d06037c48188cd0eb62c9c59c8b91050e2eba341c19b02ba246c3348667032e4bcc16a84c3117218bc31482b712ee31dc11588ab0d6e456c493916d062e429c28a8461059a0a1409084970d0626cc19289f302da27fa4bbc95f098622e40cd86690cce246c317862922b6249c0cb92f305aa0adc3d790a50a72057424b8a8b14122a544bb898d149e0b3498d8a2a949f118415c498d82ce26324bbc19b02ba19a4333819725e60b5426188b90c5e18a415b891b22b6249c4af8a8b14121ebc85288b9152a14e424b854d12ee28ae24a8a1180a2220c4c44a09941220b44814a099ef63a2c1568f9719aa3e824afc19b1242065a493c6e1124e257a490c54d0391246e48d8e6b0505246e3d790a502ba130c47bc02d26511a0e1e28ff517d63a721e2cdd501f639321bbc2f10c750b5652e82fa856f239c38f41c9896e10220cdc19b02aa066c48d928719360a0c53781c90c52182c0ae84c311720adc54a8377057e0eac1ed866b0efa0b548988d9b0df6439c89c8cee86ef130c54a8c9b0c1603d454984c311720f6c166866b05261df446b8cef1b360b5627e846c856f130c52882b713ed066e94382831236093c53781c90c52182c47b87af214a065c29c92f322b6326c0ae84c3117224845308a9506ee0df415f83ab0cd61bec3ac877d21ce2ddc34f84a703360b541fd935e85ab129c10d92711cae03ec71b8e171c6239a473882d5024e19c497c437789862a5464d88b901ea0f145498a7124a616dc341837704260a4466488e100561d643be80730eb60fec2539271137303ec73749218986294450382b71372282450889211455246e0e484c3005a29bc5348a51139123de10f84c31172293a07ac0f501fe040c6cc48a5805a2b220e4ca8901aa29940ae88a5151229bc1418a61058243242618a95058a4a1c3358c9b0efa07249288a9311ee246c79f8f8305aa34d20e4c77d0eb20504160815d09862a5416280ad0d064da40ce8a9b1fd20f143ad8a71039215fc40f8c3e9537040c253875b1bbd29960ae88a5151229bc1418a61058243242618a95058a22e48ad8a650d064a1c3358c9b0efa23dc7f48a93878a0e8e1d192e891ef040c25388f71686246c16a8db893df1dc41e948a585062a2416282c1114a1dc40ae89ee95132e9c1414a8791c201ca53ac693115529be1ed88aa94d3483c2f14a678eb6129c5034a65819e02f4470915494c702845e44a6194c201422e7c05113ee2eec59d85cf178129865ca83411755257e370895e94bb13ec1e94487802a504a20bc417090e36aa20bc417084a36b252bc0d1017e2382527c15511de064251fc177147323b45f34a37826224c2519d0c51c910f4e26188b907a5229686488a4945306f43354a13942619aa513c93321ad288e65e82fa942b1b246e88a151f491a4634889f49443007407986a68b3b1c442ce4a0b88624f6a37fcfd30e123f421b8c3710dfd05be0b78a0a8b6b307c62b85b49437379c07d8e58942b106c7d84a13a1524f4a505c0ef145127be06a82b713dd281e53a89f493df18547cf4385840a0e1249bc1f7126e078a211d31d084527ae2c08c8a8b9f1d942e749459f4e251477449e783fe01ca4f2c6990d4217f235ac8850bfa250c35a4927852617f2364c9270d92372a4f1ccab1fb1276e069805693a7054448949cd8caa20fa4dbcc410811164e4818f9e86eb130c45c83bd0f1e1d14177868506e9037e06f85928dff190437f49a98d4e0c524ccc0bb016d1d3e378874e932f142427b921b22712576285895c9327186424a497983ee44b24bbc5fd03da18ea4b9c6190f6125c614d82ea904b447c41242378aba08da271c5f708a611142714969908217f24afd2330bf9254e22482ee92a30a84233426f84f609bc35f47a780161e9a4a4c63d0c82147a49fc58d237924ee3d3881700164c5a49ac581148524be26189f6924f109c20c8dcc92331a9c18b490f8b3612322c9c59318220e2462448c3a54a230a483c59708d9240e9658bc691fb29ec5ed8bb3132e2f922c9c0df152d076e2c9846683ab076c0ea820e91eb1bd42ba48e583b2074c10748e38e9a1f5a46ec5e52315236618b947112611a9e09a86a691ab2f6c5f28a7b1746068471a8566919f2f1c5d0816d14e5231e1cf81e8918b4e04165436fa8ba0c5c1b782cc875b47ec33e8139026a0eb418948c3a04a0eaa31fc2bf021d18ee31d863e90ef0aa443b439187220e2c5dc48bf8af20c5a45bc76f0e411e6e1df879a916b3f9c73681c11d6122a673a81c11d71226e8d1889b24291e562f785e70f29223628e846a91131d343a386890b35221e228857090ef26b483e44e389c61432431c59b0925215647882e88fbb1a4c19b4237846e1f7498045bd8b7a) (ReplayFast.packedGroup 6 0x105e20b94508d27035434948558f9221524b8c0e912e120ce1cb92aa8c7b1f2441942df8c7a0b7a2b7c0a70add17d612085f4927b22e4261893c85e31cf4178412b8c0e04aa4e1c53f26251eb611f87ac8eef022c66c4343847a0d0a2ccc74d0b3115de37a85768c9b18f432643c78eee0f1a42ec71710b9269e90889c68ca3194455b8abf0afa2ac24cbcb0913be2cca4bbcaeb14aa160c57248b58ab625dc15e46518ca2160c2bf8c90838b071445a498d805a505457349778722156a4b1ce8b1f3a070c72144cf820603fc6ce42b5837a133a159c2b3173e0ad456d42df85be527a4afc34d18ed252e12f8b6684d749a4135874d066d1d8e10d89f484d309a403946878ec61992254c7d9091e196c209449b8d0e04f424d41c9895207245e1492794ce18521afc35f1b7e522224dc2870b361f621afc9f9093628020e2c1c506bd248655c87d88b1347b41d5440b8b121ac420587ca92372ae4249466184c21982489c2611225240e489826c919b27dc5e182f71675231e1438492895312a450084a717c112a625484a513fd20f6146866e90533f5c97f8ef28f9700ac14387ca8c3b187498147d7850e252c2474799a78a1e62384c6a921951bee2d9927e822702bc08946eb9aaa03b4078840e89e320a48f6866e822713c4a2785e502251b864a192288d27169446346838a7a2f5a0e2c1c5038e385a2dfca8700550b869908a8b05c216fa33bcdeb01f63972337c32905c5198616e89128ca327ac64b45cf84c200aa2e5ce6d01f637f22c9c035007e368216bc23f04c60b7416b458b97660bfc5f0456982b2274a05ec0bd019e00aa287c21714e113c6057944f1052311417144e385ca20a4171874d0e8e0ca4098865089570ca41734499921647f2226c3bb077a0dd220ec4f122710e8e28d8c58871327dc5d582ff17850dd646683a286df41e4873850e85db169490e42bb8e1230c2143c0eb134d077e07080c2839327dc2558bc083371cf43a2874d09310576841831502c2064a086cbe514f60e245d140df920a455200fc633003e055400f84c311720bb200fc0df02ca007c115858a803f066c333815d1236037c1df801f22da04c43348931098622e431788ab0d260a4c3a2864508aa0b341cd8a2306fa1adc1b784310506093c4e68b670282125c271853909d6051c27e92a508fe173c08681c9163e4a5443682f3064a217c52f91c1168107265d98bb914e22eb44b18b38821b043450e89c3149629143b68560821b2c9c4d989fd0ac227fa06fc19b0cce45ec00f891b033618a4317815d0cce19a426188b9021a432406f81c909d6077c484854d09fa140c2358287075624cc38e4287898622e41de8403254a0a1c25b934283bf14e431782cd03be130c54a8497096e28420efc1770cce130c45c84551242166429b41c98336057406f84c3021a432400f891b0c5218bc33386691172342489883750392077c14382ba878b168c8b34287883a1bea0efc3e709862a5453086290c5e199c33488b902ce1ad42fb90830df60eac499861f0c8a1a9422990d70d16077c02841c994c218a431786670cd2130c45c8927050e07244f183c515250a1e33484c311720a1c226437586ea29821f3c05117660d045cc437589860dd454a43c587a6142415b4375965e096e2a0805081bf066c08690c9003e246c0ae80df04b614e427e850306ea2424725941d1e7a374c7d48fd30076016c03b911311610dd6314862f0cce19a416683d30392115424b83750b260ab43ad88cd096e0f9a12dcfcd2262342406f810d003e246c0cd86290c5e05743338669098622e412d814f19921bec15dc3ab126609ec0f686770cdd096e314862f0cce19a426188b9059a249c0e486c90cd211841e9859281bf037c484825b098650744fb80510a8227fa06fc01f1236066c314862f01be096e2a68fcc81bf05743338669098622e429c9131050e249c2c980df04b5043600f891b03360a0c12786290c5e199c33484c311720b0415f82bb02ee053c27e89cd08d6190c8ae931b0152043437088fb2332279a15dc19b02ba130c1e282bb0506246c15f86290c5e199c33488b91a1244c432689270bfa19e415b8cef08990f160cd828312360b0400f824f0c5218bc1e28fcd029e13f44e684b708d614748ae810d26350f1667782bb8a9a066c0ae82bb14c2130c54a83c50506246c15f801f0c5218bc3338669117244c41438927089b2a4c7f843c583360a0c48d82bf0582007c314862f02ba199c33484c3117214e48988287124e0f1406fc0df0a821d6a1e2c3c5084e377a15dc54d05750b566e480fb1c850aee0cd828312360afc160801f0c5218bc0ae8669098622e4143941d140e3e7a143c997056d007e48d819b0506093c3178667098622e43d78287057e0b5415d916d16ce22ac00f87d70d2615a42e5851507e204f4226802a8b970aec0cd84c3117218bc455828312360a1c15f866708a61f5a2b4c2bb032e066c63b822b098622e431788ab0506246c14382bf0cce1f5c21882110d4a45b4181837d0f5e429429c92f322b6057433484970d160bec27d84e90736428c06d85690b962c7c24b8b631876303c87787fb107a490c25b8c288b97077c2e588bd05e621b45ad8a6b1706217c2bf91da8b972a5c61e8c110afe172c8ed456993fe0da450e89c3141e29143b686eb0ad1)))) (q (q (ReplayFast.packedGroup 6 0x23b406140bb8d3a302a011c079205201e436380bb06b201e40418023018e1d446a38d831a06287489c84f7047600b422686750189031e05d817502820d4c1ac81150216125c19f80790106005c0568023044e130c476843311f6067423084b9083a1b347a288850bfa181c11d850d28de1324063815d03d5031e45a82bd12ee031a05dc35306b2045403c8083044e0a6497586c7067e09dc24b802d140e2c3405d88b480f301e40c48083133a140c27e85570aaa14e4392802d0bc6156a03cc079174e045203cc1150106005c4948023022a155c2aa854d0106089c0be835303d60cfc9a3853904ee038c16c80e113021e6403c40e18986125c07040e389863d149a380bb21fe26049c88799228e0acc03c40bb8986168424b810b135202ec15980e180a21a7c5b992350a1e041205dc4c31e8a005c48b9259122a302a041c08f022a033407180bb022a089c07083bb023a020c4bc819922621d4c8f1875706aa242439d8331075d0476113811501c6055c07083bb02ee23b427e84eb0aae155429c80bb12fa053c0a0837d098627b41aa8909121623ec1d7918704c24a9424b84b9035a00b436741178d060142070c22701760454a6089990176038c0a781572982242c113811d0762155c24b897d16320df401680e0821323fc5cd40e3811e038a073c54d01cb059c0ca40e38176065c2ab8115098627b449440e18bc6281a063c5eb11f902ee08a80cd017607fc07080e3018e055c16388fb047e12c2063c0bb040a089c08a81090326042c07380e501c2008c1a9820b03fe0e9c1d885570b4611944d684ef21ce4a9428a844f27a61c5c2f783768177023c08a80bb018e06241a983a7044e045c21981b506b21b1c0a0833f06fa130c08e8497097205740d6c02d07ad0576028802d15ca2b7c40a8ada818f089c14c8353074e0ec408a8023044e06b489a815d1a5208fc0638a5a835b0d4c1d383bd044e27040d6811d02fa045426180c70f8200ac25c841d881209dc895423b861a107439241df857a131208ac08f0229045e1de83a6822b045c1138941022a53040ef4117811e0d4c08b814f02ae142411d84988a13045c0a781570a110f5e52c8b1516222c3c1eb85608a13500c24c823f0482005c16584ee861b1cf43a2921b0a121c7a16cccef116907ae0168adc822f09f4113811715e105760c98165061a057208bc227022e2cfc011817d00ae15e41a581eb236e500c4b282cb0932038430a82d9027d15e61138117167e008c0be8057022a500c4b282cb09320b440738615027e15e41d586e3a636088a30ac4e509b6223208bc353022e005c120823f280613ba2b6c13b0ad9045e30a84e909f6045c0be85570046015c113834d022a500c24c80e112ae04fc18992a509863d8c23546cf95be2b8456b8c7f158115b6053856d18f518562ab85550a9a14e419f8023044e130c1a9834d1e8a046408a9403092e038407282a30c2a168c45a907d140d185628a90e709de00b41b982b3140d17d647088fb0329008e04785f5044e008c36783668beb089c0118abb06cf066428081908047023c01180cb00460554594802309f2500c0c640238046055c0a78227030a0d9c08e890b002e08fc07080e30bea260408c80cd09610d9e0118185029e055c1b3801708be12621b3c02302ae13d4283814f06ce117c0118185029e055ca018499047e2594258c35309dd0d9e0c28175044e090498c83670c2a126448586e308650d9e1de824106ce242c2584615a176221a2b9ccb51755008e50f818f0046046402785730c22268a2b9c3530046287c2a685570aaa13e4511818f0232089c08e85730986039c29c833f019a1c9445a849f1fd115ce1be8227031e0474073817d0442046447690ff0a720cfc1f584c3069a3d1406682a3093e526c4c28adc80470d4c5118a1f09f215342aa855709ce292c0668a23143e13e42a685550aae139c24b818f0a720cfc1f5822709860454a018b3f01b2039c2288573130e1c941a6896b0eb618544c488bd10e2224448e82f500a2008c59a496b930a25ac5d549878aae15542a6853907d60df419f834d130a25ac5f78a8d149e30724c2c987246a261452282170ed248044388827020a10ac61b83fd1859261e87d89871456085417a8a191711293e6108c190f72306a16cc57905b21c9a525c497031e14e422f940308a215cc1a9833f14961c9401688b5140d292e113811501ce0394261837d01b20cfc1a6802d15ba292c91a8985160e2bfc57687b91601292e016898727ea28aa522cc2b16ca2fdc63f8c34945731d45c38c0918fe320a1bdc1fd07620eac1bd823f05222382511c4ff0a16287e04791d5011e089ca2c91fe943b00b45864a1994ee30148974105820a48d42e385d717e5285e102813f050d284614982c8941f1e3c51b49cb8ebe171a4d5ca17143215f450f481f903e26aa4d8c9cb1361282658082f31599277601084d70c4d2766016927a93ab097c908439193aa277215ec3910579275e0de89c7078209ea4eac02d23ee2cc2383c70705d1272e4e589d713b227543dc89dc940f2b6c58689f9a46a2b922e5c5cb00a127ae2d685b10b6631b24f3ce0101f639c24efc0210b6e0a9a3b1c7631765274e70280fb1ce9172e4ff853d13f5133e26785ca8f43377407d8e528c5b1e8447d43c78c5a0f1a46bc94311ad) (ReplayFast.packedGroup 6 0x23a40e681ac8e870634420470d88aa0bba337c21f1091174e4f185d3084210646ea45d39faa109c6eb42dfa4ea26b416f44f189fe065a202c00508090e2e56e8bab071629ca1e0c08703210ef614584f08777194c39093ea844f1604373880310fa089a1b3c461059908ee043808d0361082e130866e840f0244100c451092907e62498090831b218401183c1077607e427c84ff26121554492820b10c20d9c016874b0eaa1d0c1008751077619ac86b845f031a33041de82d1198907e6105835910c20a041b3802d040e1d2c3aa874303f21d441dd8d831246064c11d84f50a16141c29985d319820b44586420b86ce2184103874303f21d44972820a86cf218410381f904fa09fc1b3420b90c2182465082550eaa082c3a1828301221c34335910a910b008c263487b810e0234015486180460f041dd9347033a24921dfc02315290ef61de83bb077e0dd46974405a6221012408c8111c111e7e06a906a80ff01fc3cf8cae902b250c313481181f639e2405c02306e508de7b990352926414c11b90488fe303341b947d781f6040c73742fb8cd2199c17d47c1884a1fc23d6c05d0c264db23d5c10313cd023e093808e8f4f12fc48342b793de18bc22682b68f33125c011805117f207223b9c9750d450db696c800b06d908e64ca823887ab082c1ea450d84761432262c23b098901e611480788eb700544ee45138476144a1e9c77307a505360b0814c83df15240f7467385ba19ca3abc65912e1143e02580d703ae08ec5f8421d843a143a178c55705e11d4e59e88d48e831eb49c8424580460912395c0430fad0b5e1e082d685c34c8c170449b8482126a390c619136d0ade00b82b68de3387c0628e4484eb1a7413a45218b7249021e9c6f10a41036e01180da839b18bc1de839b039a0f4c508844c8e3f155447544a197822eec24f84a1125d1c3630486c7012211441bc46ff919e2f0237bc77f14510f2603083c88ddf14ac37546218a6614c431084108ddb087c4d746cfa5b24d1474646b385a21acc165465b8cb64712366c45327b51b1e25b80908d2b224c801449d937612742538bcc83cf07fc0fb81e280bf079c02f468f95b6178c4fc45bd8b7a2e32346d1a10c5209b2308d0111c12106c81745cf8b0624d21cac88909290de642789930c690dce73582c523ce0dca091c65902450dce0608373124a0b0445c804b072a0de40ff812f0b9e0b8a1cac373124a0b040fb827305c50de61b98925009622e4470823b041e053c194437386e60b04305819d0c52116422f850b07b6494c1ca437384fa09fc1bc813105820b1445c913104e6007c30883730c52117c3bb831086f3061c2808273003d0dce1bc83730dee420a2e1c8e323e90f86011893913d214f44aa423b84760f041dd83c7804624921cac4f50f5508ee3aa8743072a1d543a1802d0cd6117c11d43958cd6117c0ce438d8dfe3e7a1c3cbe1098627fa1b9c37323760c2c2fe826784ce29d21bfcadd15be272456b8ae718862b82175c2eb17722bac1bf8ba885d71c0460f8387071a2e7a0bcc21f0aae05549a581550aae2ef42ab81550d1e05841028695043e0d44011817904f2244444586c7072a0e741e382eb07c21ab42e143c7811a155c0aa869502f21b1c34783951116081410f802311722384346829d078e271a363c179004622e452b900a8d2b055410f85570dba065401188b911dd1a3e10f802311720e648c29161019e23821eac0a107a91a0e01188b90e8224aa340d079196d0b7e24682df091d170e45c81bd0b86271a297cb191619066e0cd852e8ceb07dc10281948c0b0554477872a8bd700b445289d90a821ca21c2c38511c60cea2c4c607265515e6301824b8066092a2b3c8b91235156e01e8d1519e5142601681030a11154e16182e68a1b060c0118a3e8a13107c45344ef806224ec40544b38f4e12ca053c0a70c9513160ee818102ea28e2219cb9f23b62ec2091c6ef0245056600b876f0c5618c415b415182a230520a6c14d2619054630383a5002e05443b7862b11ce49b20a8c607086618d41d280d50b4e256c83a907702a2056428582d104fe262c16680a9044512c634a894e89331cf4480444d8e2a1c3c33c896888671dc41d285a907a5067613e819c834b07fc0d2898a87d314ac1f44037a77600da20ec71d0dde1bb44a74037806e078a1ebc4b50a390f567b282df04f50ac61588376877f1d0c3a5872086ef07a40828a5486e3439c952925c86ab23ec8ea434ba42234aa198c55310210b6648c831700420182163c80d07e90af643085668197032c1d842478c06091c3e6887b0d1e4b4c3388f8a85670b2c9398291075508ee6a392ff1a05089e3b0870c8443186490641ef8b0e134c4b685d30e8a50220d6c27b065e2a2a0cec27304fe007a0aecac329722bb2030c06101e504760ff8a16822b16a4392410b89fa14042354105820a386445441059d3639440e18fee81c7082423340e19c5a070c74040cb85861622063c68506e209ea061c6052229023e9a990b2810709546508c7722b62272011c08f0106032c01140838046500ca114023811e008a03cc34b22da22ac39e86810a4a0f52011c02302ca089c08a83bf11da130c1a69093153223ec13293df03dd008e0478115019a020c00b8115044e01e44cc80790106005c08a82270046260c8c382210326)) (q (ReplayFast.packedGroup 6 0x16cc29a8c7108f6029c22985af0b5a16c463e8d5b083215346bf41c18b5e16b42698535155a332c0e081c3014e0fac014868b0e661cbc111824d191a465c43f424d8b5e16b429a85b318e2157c12687370e5e12dc3328c888a6b163429a454b897633a229ac54b09a6157c2d985ad096e14d4551454b8046152a29ac4bb0a6a332a2a5c55f09be10fc263453599d2070c6c544df814e0fac23544d38b4a157c2ca84b9117212ec05383eb00524f54235847b09be11042a584d30a69152e2d7855f0b2a16b421f84b71912137c014868b049a1cdc39a872f0a72152c64586c5112a220434345958b2a16bc2d685b318e212ec2af8453275516562d785ad0b6631c405383eb0b2a11aa25dc4bb12ba00a2269c607128512ee269855f005213dc28184bb101e16ac23d88f28b57157c269802909ee140c25d880f110a16ac38241ef83de1cf4300480f89be4ef42af85b30b6212d426086d398de28bc17f8c2489bf16bc2d885ad13d610fc63e44bb8abe137c25d86d3087e27aa369c4bf0abd137e2af84bf098622e4014850309ee134c2af85b30b5e16b425b8c710df2181c26f8619033512ee2d985af0b6216b463e84bb18d5134e229855e814f00a46a480a70a16332c2288457100e1b4c0e184d2814f35246658d650052142c674880f08ba029c6c5480f8052141405386d28c031cec44e45ff8a5609ea2f6c4ff0051134e2f6886509a517b60148843213a0f3627983cc89a716bc2d68584858f0b1c6a444ad84f232b2163c50b005300a466582c706e7117c2af42c79a9217b401a84d300460b1c1b98d051b1e18041fa88170fa215e2163c4ad1a92134c011855f1b1e16bc2d68ce9058e206422a90bd1aca362c40b88130bfe1f444338d1b0b0a06e402681bb1a090b1e6a485ed006a363c30082c68bdb17b46a4463988aa34e22f6ccbb04fe15aa2b6c27f193915ae9a28d0489a700a466544ad8abe00a42308cca805300a42af42598b6616c450640a7812a16cc2d79095095900a60148d4908a2359404a80291a92363c2d985af086e20c43c5886722ca35ec27a8ce9095a11746c540299b1e180401d856b1b0a029c6b280291aba09642698cbb1af6109c8a540299b1e16c42d68419101e00a2269c5b30b5e096430c847b1976103421384d3189915ae6c786010ad635742f68d7b0082029c6b240418a4e11ec20789eb0ada173402045ed9b1e45943c58813116115ae01d8d8f0c0215ac6bd934f22c915ae2b5841b197617b42728d8a8bdb363c2d785ad1162204c43385ed0b0915ae01d8d8f0c0216bc2d68639229635946bd856b1b1622c440688130f0a219c38a8585197617b60e185ec8ad716bc2d685c90ad6316a256c5af0b5a4422053c0a709591c562d985b100ba106c20040a7903220349e540a38146029a284c05d0a11031677580c51f511c3e8ea84928ab721041654329804622e4194828d0ab51a9e01188b9011a021c2fd455b91c2083a1bbd2870cd50c1e19f92b4839b019c463414b8d4e00aa045c6dd04fa022c304814b08ba1c3c38a8a2902a5052e0e6827d01160a0428586090dba09dc58c814b10ba13cc2618917241e475485285ea839b09f4045850b0dba182458c84510296217438b8a288297486c01689ef06ee18d430c85168117244c04587710502142c6c982a90c121b7413b90ab05960b44388871b09e61d0c0e683f90d3222344f2812b052a0c1c1a681ed0c4201640a5855b1dba38b479794071e49156e48c8e3f1d12371c07d855a9233469470d8ebd280e3ada0a5cf151cce052c6fb49179cee416475d9061029240f2489c6dd10ba0b42485c1bd05ce271a484ca55042a084c4e74907975a2eac5da8b9318862eba480c8b9090e4dec22f87cb08210bee32d930327d506360c682fa8d07063434148ff831a324a053c18d014d23f60c68a62889b063422643e9831a0fa20cdc18d03350b660c682d8835b06340d640c7831a031a19cc18d067123b60c68a0e8c5b063431648e5831a28da35ac18d0d6916760c6859c84df063413748db831a25ca46cc18d12911a9e0c686a683ab06340ea48d5831a239231dc18d0c7519360c6864c825b063409645f3831a17ca42ec18d10b91ec60c687b08573063415c42f1831a0bc20a3c18d028d192e0c6864a919f06346004203831a080a020c18d008122d60c689749153063453c48a3831a228a453c18d1261054e0c68152914b0634476467f831a19fa33cc18d0cf1206e0c6881a8d0b06343424063831a018a30fc18d0c3d147e0c6851e84f7063413d420f831a083a44ed26309a62d2a446c18d098622e486b861f13c9221e0c682dd11b521862c1821723de441c8f24849831a23640108a209083063453182a6907b08bc9194773887e4f6a1c3cb2f070d004e009802105bd1d2e009874a8eab18c46724751831a298c09645fb831a087c2fd474b804220f238fc18d032e023409646f784561c7a16fc913107d046e2c1811a856f063431484c311721dc430f82b685630ac428284ff20f613cc31982df161a0f6c9aa42dfa0d60b7c83e42b1831a0f6c26188b90c5218cc304877305be13fc28292530a1619f434c906b05621bdc9f442df87b613fc2798505098622e423482df254a450a16fc3f908d202a428e89ad0c4e1bac16f41cd831a09f431484c311722a4433e88e70ee2) (q (ReplayFast.packedGroup 6 0x48c158871b024619f423481c328ba07740c984f32145077633e831507360e5c1b2803906660fe462a89c683871c5c38887430cfa1834091871b048217f40e1844908d1070e120867d0e2218341b281c30bfa1124322859b0351070e4a985fc8247048c1b281c30e2e1c4433e82410d4223a43a1870d0cd5070e00c81230736121c33e8315072e1c5c38881c30666275a0e1c39b072e0d9415a41b98e2e1c441208415066618ec4f241a99632131a0b4c7890675048e00c867d062e06a422a848705861c5c38881230d421d0c1774123803219f418b81a908aa121c161831302d20074a2e87170e220904303874311c617f401c81230b3622a411584c68353006433e8317090e0b0c1899387048206a4306845911c61f8c1a6827909e106a633e83170e36119438b84750042284c38b87110d42069e34e8152834b166c220879a832719f4120847d27a618342cd414385a60cf4478412da2ae188c36c86a6800300043e140d1800207c201fc0010f7900ee000873880731c5c388827a803300ec01f8359069a064c06881dd00321c4438b821f0cf209ec0968039269504b61ac834d02ce07b201fc19301a2074c0ee80190e221c5c1ce81510b524ddc10f8023117206e40d2827b007e235464f881b025a027404f86450c2e000a096c1630e221c5c13d86790e3e16740f6403f8e221c5c13d86791172081404c87af032a0f0404684ff0b3a00ac1f48121025a069c30b82f1063600b40a1803f25fe00f4751403f9dfe00fc740414383523c247408ecb0286258412e41a9a5fe150c75141a7882a097c35f82e10a5206ba096c3c10e2e04b445441a5832603440e981dd003216a410f8023034a08140ca83c109fe069c45484850915069e32a88c0834b064c02080d182aa16a436c86230d4e455c1ac921b01a2187c7a240d1843e16a436c86230d4e079400c8193004622e44f280d1034e06920c9c5a902a200640c9825304fa07020c9c5a902aa0704058818f043e078c0d381ff003207a4388871706b20d349ea93ab004622e434c829909fe015c37681930faa09bc13482f0832713fc23e8222825b42ac42e403b82a206f200ccc150b520062014c8f909320ada00cc0230032448c4e380231172289a00cc0290b52006401bc155038100660a8803b032616a401480231172448c0238725277204541be8037015e0b941738261040a03a406f801904e214e42638a3529361a3a01bc023117216a409681150e4a087c0aa8f45006d04b610f85a9004622e40d49247073a0a5c09681e5252624120e0c21f03c64f540ff86a722b5064e2d49167280904b63799396822b1dbc20e40a7a2f21c1a014c029022a0e9405381550b52087c0f18277288d00a60118029022a0e9489189c681634f5410f819303c607fc35340298052045401188b928a617cc51340a7822a0e9401d802322465192020c0231172295c46a403b8ee2008c45c8a2712664dfa014c5a922cd002e27a8501226215d2002c6f91285000e30386790bf90006014860700021864001800509fe1b6c3bc8635038602c400540098c321ac42044003800636149a28008801719a426188b9000218640148607007616cc2d785ad08aa12fc855823518e100261f580010052181c30c86db0c6a06746824005800600ec1dc845f1a85000e001827d0009000e0048003028214e40cb400984fe00162b58004800300046ae400583823522001c03b0006010416380038052000c27b8ce8800733a49a2803b0006202c32340038a7216c42d6800319fa00146518035084e15142d785b110ae216c4218813099617741f940058002000c67a803b0096008c0c2806723e2144c45c817f090604b2001c80b007500060058d490076157c22a80050002000c20c8d848007359440e882f0b6616bc00185db0869000601d855f08aa00142d985af0b621c5412c80a7083210041ff8009000217641f9880d103210dc65982791a2109360198248800b00140e18d7a8137026404d864a838713a4014400b800a00a401d845f0799001601d800b000a070c22f83b8838717b4002c0051a9102c6230803a801700142d885ad001621143c3885904b2070468680b10a8907061b9803a81631084256400b800a00ec01485b30b5e16c484e84cd0996003400585e10bbe101c40e882f087a02c428586390ef102c601d804199b6117c40340058b6616bc2d880b10832070426684cb000a01020e0c5b30b6221143c5878710260ffc20085d9273502c6058880d0f0a210c38a8259213a0702058c5af0b6202c426684cb000a17741fa41c1814e09640e08279030e334a0e0c715193a140c01440b1908a1e1c38a8cbb108a1e1c12c82791a2d029e65c82791a25010600585dd12b2100201dc1c10abe114c058803b008207bc058855f097e130425a803b277a16cc2d886d28083157c05884bf098212d401d93bd0b6616bc6138c7305fe28c201dcccb0b5e16b46c5803b014e070c2c28865108642740e0855f1aba01046bd40a78162157c0e084bb19be11ec2a48408807712ec6748ccb014e00ec2d985af0b6216b40e1858510ca21a443387850f6a204c9e585d9273a101a0e0c4df0b2e02c62d785ad0a6a316c2698aad0b6631c425d855f014e332c25c8a4301624bfc0e0847b049a070c6678cdf083615b20e0c1c10a9509362af85af0b5a) (ReplayFast.packedGroup 6 0x53c055804b0cc2036a025c2790c6618bc13b804b013200b404f8979241e055405581410c52130c45c89d1162a2bec1c58a551b2e28cc528876705aa19a43338089126614bc58c842316221d3c2b08b0e8157468406d409f805a026402582730c6618bc13b8629098622e4907815514c22b7413282cb11f60a4414a82b30bfa04dc3b893ad11c90266016800a8113483c044400b8c5e09dc13c8629098622e44bc800b11f6026453f944f29d2235c22584b70fb1026604f8099098622e400588fb029e055c0aa8279241e012c139863301560f6c3c183e50a2e142c2838a27056502ae13c920f0c6609dc4bc91310c52199c0559241020102ae333866904e618cc3178629098622e405f80ab0566240c14a89330f3502ae05585e2817f0b2c34680ab961a08ac64f409f898622e400588fb04f218bc02582730c5202fc05580a9059627246cd8451013d02ae314862f009609e426188b9001623ec05f80ab05420f92055c04b098622e400588fb0c6618bc13b827912f244c40558629241e02640a781570cd2199c06585fd0d0a04dc080c9030bc5032e0aa920f052a190414e83a704f60c341758ff0817f130c45c8a7f289e235c25b8656813309dc7e684c31172002c47d814f02ae055413c920f0c6618bc13b89792262012c13986290132327c0b2822b017e2dfc46b86bd218e0c5c30f88bf076220f205fc2730c6609dc13c8629098622e453f94cd0d920acc28585071266459c4464099898622e4136868d05361954009829711ae0e9c29783751f3d002e13c863304ee130c45c801b00da01c437b800b1f9a1b2427a853119dd002e26188b90c6609dc00d86f700e20994130815504f2483c025827304aa178c1f38a9505a20b2c1be934104b6366c33480990c9a1acc04f845d0016274c328881f12fe2d4a04fcefd25fe286a04cc8f309ea434a025c63304ee012c53f809904c217c40808cef01b609e4869845f013b0aac8274099898622e447d8099013a1a34368809d013e026431784c31172238c8d0804b14fe02fc139827704f218a408085c311da1cec3b8866905de0c2c1d58375059200b41a48adc8097012c31782770c52130c45c80cb03ea07dc0a68133013a027c3468599248242dc86385b90936194c33488ec8267012c26188b9005604cc310862703ba063e25b9188829b02fc025862f04ee09e426188b9003601c49bd8c85133633dc32783db09ea45ec24b846108aa166427b828505860a4c513915106ea174c37f40cb84ee09e488240bf83ae074446784c3117202fc4824063893a1282021c4c3031e13ec28180630086032c04d812d24c9032e021818f00c64544314850309d213ec13c84ff098622e436d85390d1607a401687a708da11ac484928703e2125c33490c900062764394863b0d4a0da2021c06304fe0b4402182c90c5213a427d827909fe130c45c86070196494c232864302564844329874113be0732065c4fb00c627bc36d818c80c718a426188b90c0e06e40f282c300c61dc434c89330e1a2c82031c6070db6130c27481e50136018c35180870086130c45c802b241e032a031c043117207640e9801900c64e840a6802a83cb13ec27f846b09f606e436d84ff04fe0b2c314860722ba1a640f241f188d604ac0e1c4b708d906e630386db0986140c0dc8279031e07c48b68123038507c630386db0986140c31484fb09fe22e40f889e50d3222d432782f083e3130c30386db0a0606e427d84ff03cb063423641c38a0613ec90781c1076106e645c8043013651ac932886b00c60064015817b12ae1a8a0d4d2ff1efa469474641a59dd24bfc7d34193924a0a2ca32416980420c241534153865e0ccc141412382461c6c38882748247048c00a871b02a60dba091c6070246054e01181928247048c01c82410e36005490b836511c60c2438b87110f360ccc1978153003e023404388228247008c0c981bd002a0e6c9c386de802b008c33e8015073606e418b40158cfa1c6c091819308d607940e187170e22090400a860f24724e0c0d2819d12be17342634015835200549ab871b0246064c23581e5038619f4a2e87170e2205940f881f708fe2c9412981690312063c02b425386661b520f8c1470c96015a0f2c19302464b1a0e1c023038506e600a81a8835b14ac13741a98d42090433e87110e2e1c6c091819308d6070c0d2846d035a23a40d441ad8cfa517438d84e92146048c0c9846b04821c4438b81c3034a14740dc846d003200e43cd832f03ca07c426391f30b9a06b41d341f1803e062c86482d883cb1c6c091819308d61c5c0e182410e221e6c2248039065e19f4a2e81a5037211b4184802b0352007c0c580628387064c091871b08da11ac33e907925e20c541b8839b06ca0e5c010847d0072070c23f84b71215070e235802108fa113c2f782f0835b18f442441a79866253461b4193834e19f40c9860d0e2e1c4400c824111d200e418986bb0666090447481ad03862c8422886c705de0afc14141c3a41e0e9a0c9c1930612069c33e860d048223a401c813d026a00741b287170e221a7427f8743000607b40e182ee834f183438b8711034d07764a181c3888218820c9c1dd0cfa183412081c30b3606a40c941c3832619f418a83650c1a09040e141dd832619f418a83650c1a090447481c38072114447141938736))))) (q (q (q (ReplayFast.packedGroup 6 0x367c07f8dff08a237dc27381491c0503d611a80d781ae26fa079c0f309ce18bc31484c301ea15544ff40f58af622e42c1857d136627f437a902481e7130c45c857b09fe289c502405580aa11a2071c54d07750156221805481bf38b470d8e7b1b2601bc73940d78b9e291c2bf8a4c819703ec713408380de03ec739406f83761f3c3d987c7108630c485985812171018607d8e2a80ab139c85487710efe2a0c329925307b61404014862f0c52130c45c84ff00c202bc02a82cb20fa2724037834d01c624fc27c8441099e17f4662868903d22c748dc406f8506020c10f83b103be03d202ac6290c6618bc01484ff00c202bc85487710efe194c92983db0a72130c45c827d04e613e402a906b01c624fc16684410bfa1a24037801d026a0c3c06f83aa80df0f6c19b8b1d06fa42a43b8877f1506194c26188b9062200ac14388c7073205bc037820f0422032c528809f099d032e2618a951fa2194454289aa80c3018493a809b8a9a1baa030d0a90ee21dfc541865324a60f6c28083eb005214e431786330c52130c45c806104fa09cc27c805501c60cdc4d6931b057e16dc60388c707f6026c49380d71b2e258c1c689c481373f0c0e28a6107ce29c421592031179018692983db0412010e4d6915d0c8603ca014c62f0c5209fc13c804300520f6c9298061031605ec04d82cb11fa032c273809104121104908915d01e71c9c34440cb805218bc021808d010e062c0bd827f00c2026c16588fd098622e4015925307b609e431480cb24220b2c233879522ba1c9c11640cb8052062c0bd827f00c2026c16588fd0f2a1e4204dc18b010e023401480430c5e026c07981010cd61df40654101898622e43298655079103ce01483db09ce024422c935505f5032e030802904f2010c140827f0c5e18cc31480ca81af298454a84a707cd032e0618c9b011a021c26188b901360f6c3f1817b0316061c90782a901aa032c22d80e709ca0bec06b810104761204161824501e5040615488a905ca0ef4161843901e70dd441440d7811a021c45c802b02420aa4079813911520b941de82c30d9e018c06b40f3917206bc11d81a900c60eac06bc3751de5032e04680870056062c0c384650a2a136c06540c7827a138406340cb81ce14541f884dd018f04ec2fe915d244e1202051c92d0649018601483db04f21f8c01482790c66018490784c3005a0ddc47b877d2422024a030d20f005218cc0288c61005a2b6c56e85e315ca26f456b4029808609e41408629098622e436386690cce032c0468087241e061c0bd80290136118425b80d7144e1a9c09680f305ca0f549ba916d05e100a60bd818b030e021c04680cb092e010c13c828100ea14e431784c3117204040638a7522da00b401490c9070a028c030814a805345b4907828511fa08bc14f921100520ea43378add15c22b6456f8aeb11362952014c019074e00a2080c27905022d9c063c02d241e032c31985e3018d032e2a686670cd21b1c13c827f0266032c080413382f6062c0c38087011a130c45c85f70cfe1a1415c919111fa00ac09f81ff047642941534101a41e09fc334862f0c6618a426188b90bfa07b4201864d116a0b2c06a84808197062c13c828104fe18bc31484c3117229d43f1916d0d6e18f43a280cb052612dc16c40cb898622e453a863d03160b2c16482ef0136018429240c7a41e0a0436384bf092e09e429c8633005a18bc261808d0196276439481010266028c030864b018e12dc2b786a50e91018623f8060826700b445c846b070a15ec0ae85d703c104060bd818b098622e447e88a30476192c25b8060819718a4319862f250e0a0413c80430d8e19a425f818702f6062c0468539005a0b9490890a5107e07fc30a80cb0a2a1f9c2d1858d0b69032e26188b901ce1854326813f0d0a17f2063c02d098622e40468087241e05ec2fd80db13b21ca44849466817f19a424b8633015609cc317827704f218a40cb80cb0b92114c06387450d4a065c907915b00ae513c943802d098613942a694230446040434286b70266178c05f4133832e14e43d7805705a20df41d5837b23d6064406d82110d3e2624028946706822d4c54a41018e8a130c45c85fd0d7e0bbc12f826502a63294015829511ed031e05582790c6618bc13b81970b9214e4907915b0f5e19a424b9287005a09cc31484c311721e3c13d86f51266508c08080c70596468447b4101a3ea0eac1ba82d10d1d032e05582790c6618bc13b8669250e09cc31484c3117211ac065863b057217f2065c46b241e456c0cb9287098622e406588f70596190c05485ba8197097c17840ab809613f4034c04b0a0600b4025850100d211ac13c863304ee09cc055846d097e199ca27920f098622e451384eb02aa055c0a780cb03be0ec405f89c90bc61e841328cc5088e23ea065c2d105960b7c15993411186147205fc1df15ba0ec415640ab80d2012c28084fd038501a60258183241e05dc139862f0c52130c45c88a500d213f4275850311f6289c13088cf01561bd411a81b511861c8a055c63304f209dc0258501098601a427e850302ee060c45280d5117223ec038920f04ca098406d8a270aaa130c308882d013f19441f38a951106207a034c1770306229445c850d0a1e01a448240998efa12fc1bb408984be036a025c09904ee09e44bc920f02ae) (ReplayFast.packedGroup 6 0x1b1c5a8801f0f95003e00a800d098622e4007809105021b1c3298031a7c612bc249400f801a003c00a84f5280200d2007c00d23aa065c13b803103ea01cc852827d241e00542f884c3117200d491483db08be003c08884bc801f18cc159800e806b00342f88042806300342f892b10085005600685f10029007e26188b902221d6c9fe873d2155005600a808d010e09e4033819d0c5e18a40068633098622e4943801f08221b84088883f0056003c014c0c10d5d007e3199287011a021c13c8281033a483c3178629001a130c45c90ab096e00c43e5873d0ee2008489c88a104ae0f3c0639188802b019c907862f0c52130c45c88d7002a036c00f8d2b096e03c42209188803f18cc943800d0222007c01a8157107d007e13b8028802b0034869802d003e09dc90786330cc60d2c00a401f801a007c005819680cf019c021c633241e003426188b9005a4a1c0218b0d00261bac2b1835511f6021485240678c66483c00684c311720a0413c802d161a010c3a584af2149010e06d80430a7615040d38a4105e62e0202fc045190a205403388a080bb05fc3a8404d83fa07d4102818f0405010e021853f1491010e0d38a3d05e62df201ec323036d00d690791d5214a036a018ca832422003a014c00d04f202ac0cb401580a215041c3400f8986483c2f5400d80520134006801f001e00c423681c3017d0036016803504ee0034026819d00ba003c01886330c5213a497f846d038611ac0c6812b00320b2c52a80e11e5d003e006802d25fe01340ce8035007a18cc94384e91e4a017474080151dba04940148db504ee3b2c02d8031001a3cbc2c98629098622e404c80430cd211540018f1527121574007878b060a025c409831b1daa0fbc32686410bfe294a021cf2f09860f6c9298f1d111a040c212832b0f8100f602e800d009a0674014801f007a36d474080431e3a040c21284b2808736d425b944f14a613ba01ec02d007900d601680690c6600a4026819d001a00f402f928701863ccc6da8f09006a0fd4406881710861f840218f1d084a01ba021c04d033a18a425b8043081a3c5428c85271e4a19c42ae84ca80df198c78e837702061dfc18082d301b501a6014804d033a003401e83fb018636d45298b9680bf01340ce803d00623cba021c62f0c52130c45c8669096e103402f85fe807b4bfc006c031009a0674014862f0c523bfc8088de9005a00cc02e8ea30086030c80a8249007a1f1c8d28543201a0db440c8f85001a535c08180fb0c6e401c72d84552002153405a843a8087013402e8ea3005a06740218efe80bb01340ce803100d201aa021c4e90a86049c806401580622a4400a89ee806301340ce802909fa139427d803100ba01bc061846108a6364c01682490f9e1e8c0218e5b200203ec679406fa68a01760188453005a00c4026819d09f6030c27e802908c2364c77f83f5102e1e947168f1526ba36d2018c04d033a00c477f803109fa0134014805d0066263a02ec029009a13f427284fb005a00c40ce80c300863a8c01682490f9e1ecc3e6884b2006040c11c40439b4637944498dea806300b497f80430c660ddc3bf804d033a00a401880db084a36d2018c09b0061010e026819d1e3900c631983770efe00b4026819d09f6030c27284fd005218bc3148663008601bc06d82d300620fb497f88170fc20c048e38f1c80630ddc3bf80c300de036c16986630062020c8048fff0a1237aa018cdab1cfe3be477d81030062017418087df00f5020e1bb877d0efe01bc943802d098602cc80380db005a030c04989db05be048428492d91b4501be016841725fe01bc047808301673fe44498e9e811f00b434a8ea08107107c6d188931bc901be8048fff083e37aa021c3770efe494c1ed84c327d649d4221845b11ee010c1654055819e015a026c4f9009a12dc02a845901c5015602684b700a9013627c8029009a020c2808e091d7a00b4018806f08be114473c903f012a02cc3ce879300ee016402e9149205d01be026802d09ce416c2808ebd011e3cbc449806e811f18cc04c9053241e18bc314827d04e63f443bb82448107020c70488110206117c829408388c611743eb8dff01fe367a037c4ff09f2419a026c08308be2344079806f01be0404041845f09ce023c06584c3117215ec3458a270f3e15ec22c845f009a41aa065c103209200f478e404d8552483c31786330c52130c13e8273009a0b1411b8777124e09147cf408f8106116422f80e2810703cc03787d701be04040378031098622e42bd868b144e03cc280862f0c52114425f84e7010608d404780cb04fa15ec261920f0382028a047c0f300de037c08084510062023c2ae80fb1ccd040603780f30a02040422f81031d65040603780f30a0203ec70d40df8a02037c27f8ebe81bf01bc07984ff01be117c07d8e7a81bf00a4079806f09fe037c273857b020211a4314862f098622e411a8103209640dc78f855d20d6035416293511fd5040622c84510f55037e12184e709fe01bc07985010052040422f80fb01bd040627f806f01e6040c82b406f81e61404014863309fe040422f845909ce04b201ec03d00dd04b62bd92530ae2130c6d28e0d1bfe37dc701802d06ee19c42ae877f0efa4cc4512884d108e11bc24887d1105e2bbc50481bb1b8203540268db4820303cc28080291b4a)) (q (ReplayFast.packedGroup 6 0x9cc30d82cb01061984304805680db186c13c827302ce01b413b8177013a4b84041860901361e3204ec17704ee07d413c823d018202da04ac27704e607f40fa827902ca0ce400582050c36181c04a863481374a0c36480c4812f43f41e8873f0aa5025630388870d2e050c17340938b0e07ba047c5ef0bce020a045c93d01162fa43b7808f17ae02045f186190226236434d408f95ce022c5f4801914fa008c5008219012a2e6c04d8255011e4a3c04b87eb0fd2197c05787f71002232c1428ba51ed6067c1b183ca811f023c5da809517362b9c04980af051e0d04028808b17d218c416b408f95ce4d9c95a91f3255e014453e8be10a7a023a049c09517362b9c0118a01179e024c5f0872d1785024e5e783d9176a0d04049409ba422025e5e78bc31386024e0498050812b2b9c011893d04be252ca028095168e2ba44ea916d0c7a2f5c3a2874d05162f3c0538a75114e239412881211d2e2f0c1fe85431dc102564ea8097008e28d404a409793aa2f3c8cd8bb515d20a2c5d2894b17ae0a1412f863d168e1f2453e8f6b280a45b453a874d06064f7c17488e506ba01d433a87f9178614e4413835f2345024e0118a01127a0d641a7808b17362fa43b783e317c22f0c3968bd701022f8c089828f0961022e9b38bb506b2008c500893d0e02022c5f0804727f208ac2ac8bf908c2114c17c8ae701260eac14582cb04a2093c1de891f04e20662049c46106b20d9c168828d049e09fc495408b8e024d9c1a78b9b004628040498a7d012e14e42a88bc317ae5194396808b051602bc5e740938d821e649b3802328ca0d640494097a6ce0d3c1ac80231402026c04b922b1749026e3608798812f2ed41c785830ec2008c50091ef005a21b44378ae7032620d443e80af179e037404b870b0d16222c8f582e504f225e204bc7310dce11dc5ee84310df9025619f92b5176a008c500804717c2086c00c8be9012a024c02883411736097c4a58ae922da045c142828b0606272c1a28ba48127035495a8bb500322fa40bc8ba507061ba40238be10eda008c500821b043e24f4049886f10fa025c385868b0133155c445801311d5025e2bd8036812b0cfc95a83c68127011c5f0875f0b8a171c2bd8539151d023e57383a10726022e5f48825174902161f081048107002c31a407f891a1f64390816b050d01ee3048e87238a18d202fc5011172182404888ff08821f1402f89910acd01ce47e84aa80df03a447d867480d30edc1d983b517d9019e0ff893680c710846344059804622e2026c023117217942f7826680971b6c021800b10ba2372021c00b0b1100d6252920080631404971402f83e63fea00fc0231172235c30c86e0802b1b34263400f8c7a1f72006c91b0e1d002e31992870016005422c845f001a00d4048400d898622e40068605003e18a4005801508be494c1ed888d08b217c4007862f005e44d42bb8e07209e418408180d6805f002c00a845f07b611641fc800d0c664a1c007920f0096053c27a89cd2272036c390809c802b0674007800d005a005200fc00b005a003c0068463005d002e016800f001a002c02692ff003e115c807401f8c66010c1bb877124a6002c00685f1250e003c3178629098622e4236806300b20a04048801f0061016602c8d9b01ae4182031c3f900cd0136319804306ee1dc41ed9253001600342f89287001e483c3178629098622e402683f908ae018c033c93f088e0244470844511ae17f426c90f90ba210340ff897b2261018e02c806304fe09f41398d9b1156035c54a8fca80c74c5406b8f2880b30554058404d801e00340ce8f2a8087002c016800f001a1144017c19d002b3cac97f900e8017003c006903d001e003473b802d002a4bfc0078629001a0254021900f096e00b40078629001a1b1c703807f005e002c042404387b6119c23484ed0a0a413c89c823307ba11c41dd840d0c0640b200ac00f001a005413f8f2a806b007c2464015801a17c4007862f0c52130c45c8605002a25744a88669006a3c446fa8e65033a117407d84f52076051407a40358c5e0034007801512a219a44ae84c3117218142f8920f0c5200d4714819d08ba13d40a28235014639d201ac4b7001a012c0078629012a381c017c02d01f600bc657879d0f2601dc02c84111e910056016819704ee09f47638e291e2236c46c9809501f6016c712400f801a130c45c800f043e0554477934a801f005400787710c5e18a431984c311720f6c33593ad1169005600785a3002a003c26188b912661dc401a86c708be00340cb808b0e3900d6283850b0e39003e006862f241e00542f886290c66130c45c800f003e00d422f86690cce114422e84b7009a103469586b50bee1be4021902904fa065c89885b92106489c1d5837500c63e7416a80d680c7027c3d08a94808718cc2618c8f0bd500d6007862f006a194ca748b22806b010c314800f006a103431784c31172235c37c8633002a00341ad83f90be2494c1ed86450a660a1426484ed08d22404149805100c61bfc2a08752808718a40078035081a18bc26188b911ae1be4208801d289e0d6c00a83f9003e003490785f10c66116428e8c5507b614cc27a819704fa0b2c2f54035802a003c00f800d0c5e18a401a84c31172235c45d8657088223ec8ea9188803f18a400684c311724c0c0488087011a) (q (ReplayFast.packedGroup 6 0xcfc2808af7001a09f478c80f104961f3c3cb87c70fa6016c019828100460d6403b80a31b36407426282c30f5a3dc2066c00d004622e4005805309ea140430480b906b205d40c0940106a60334271856311fa23ea066c3e10a0e3de205cc359014502d600580ab80462632054c375077a249204dc0d5025502263b7816e810b4ed497f8db680e311e41724061885210847d640258c561b5c0068043047e23643aa400d801a002c01188b90dba181c04780b5109e040a006c6070dba002c13b80231172010c345808f0106045405a83530b42213c00f861905022c640a6802502ea053c0ab810100c22ae400680ab1315009602186dd00160a0408a80b5029a2c6430380830c32023c00f884f0b420d4c13b827d0d1644d48ea885500c203b4042802480c3008c2398023146a24e44aa834d043a25bc1b4404b8016030a021c5550096010c274800b0db6186c01184fb0c0e213c04784ff02b60ba426381ff10a6119422792d50169012e02b804b23cd009e0058ae68027186c041827718160e843048013001609e403080270586044c066882d0711009e030860b05960b742f48c0b04be098431882790016004c1d0860902a20aa401380710112026a038c37d0a7202a42f980710dde49d40ed40a98de201444a28a7317562e540df8a76804f018430582cb05ba09e430485e91816097c13086310016004c01380a900e203844164071804601c2054ca150113168c07040618152182430580610dc60b2a030c0cd0016302c1d089248027302c1d08013004e18c40448a60802702a4304860b01720b2c009825f0dc5004e30d85e70c1602e406982cb015219cc13c8c0b0c1217a40a8800b0c62018400940d3a60a1aca030c5390742008c165837d055201c403083d302e501860118a9514c2038c24b83e7098e11ac3b482ff044a10c490c843f14e221b442f8bb1034215fc2b285610d72224c03040718e321c4c2f985c9035a0052009c60b01720b2c054867304f208f4038819704c2004c47d40b98016302c1618279074208f423093b901a603041e382e7022e053c3d740a9873602a447c883302a502a61cd87250c16467c013407184ee05e202bc00b078d009e30d800b04e608f40138609010604b4167827908c6046416580df1249009e0bb8027289e124408980570586116c3924057804e097c0058273115e05dc089828f068617a4189944f092202a432f8a7f04ee09e411e807100ae045c46f819722b617e409f407182ee009ca2784910cbe044c054823d02ae053c08b402782ee29fc13b800b0c4a01c41cd87bf0aa20e6c86390a70d7a002c2d09385004e17cc28a407184ee29fc31290c700e241b4139823d02b20b44164808f02d202e44924179801641b41e3417782ee09e4005827720da259c492417784f249d4005802306be4d7a0b9c3d708d505be8b386e482bb03bc0f380eb120901560aa85fb0d4e093c02a415b84c64842051c6090145000e00186d70161054e46580da814302840548494829b169c49181550c45052e98191310f6105263bd820c828b008c0e44025805a0b440128a548287108486d8c68828301f4431413d88b2117c24640ed8926115424a406f8aae04f48f580ed00dd04f632c888b0cba122209dc39306ad04de883813682730e8405d4137842a15fc9a441358d5a1a22099c6490ed220ea096c8e70eea43d2000c19f0dd2000202ec2f71041003e574828d001d0116022817300b900e6169833d122a00e2095c1550b4a0702093cf191fca37ec8269051208a049601982ba82432ed41c18ba4823f39ac139874a822f00ac130883e822b217405a411180160312067c023019d007e2a6801e821f004413541098022082a082c69d0e0501361a6804c8127152404941038c0e1132080c7c9160903d611f862c81e70e7c17640f18c06415a071c10917690386236822108d501860308db28137026c7e640df851e0b5a067c02d0721032e220849481670ec405940a79172029c26340c78d2e166c28f40c586a6030e011946480e71f240ab88fb029e01ca05fc69d0b46045205bc02d132d02d62d0919481670244059845f097212dc140827f04f24abc16889a68167005c05980b5016e02fc1fb804908b2118c2cd83190186144426e84d5050e12a2061c45906321d3427a888926aa04c430e872a817f02dc32f8557004d02de05980b708b202fa05bc0b3016a005c024846308b20c64490848d0f96144426b80b6816b02cc024801709fe142c279860d0a0a116418c80b50cb64c0c9aa874d002e44fc3e58627102a05ac90d92d681670a0405940bf891a153405bc65b260502d6487848f0cf619f408e40b3a35609e4005802328ca043c4c640b18c0e020a055c4c708861252053c287040101f655c8674800f1b0c18e83470fde1fcc08f8797000e01f204ec6030d864b442bc405f8c12014c011809100be22e400587c50139028e30c8082813f23fc47d409d80fe01ea04cc3f913b5025e30d808280db01b4005816502ce008c016946515ae2b844e48add26ce47cc355805111322b9204ac773098d01b604a806d04f208f413b827303fa07d40b28099067101b60fa820504ee09cc0fe827902ca0ce4011816100da027404b81970a72002c0b3815b04aa0144384855516e61b2c44b888f10ea1fa41968b99172a4a444f8409d84f2) (ReplayFast.packedGroup 6 0x9fc78e8017268a401a00bc049050209e4304809104fe002c2689211010e005c04780a30b423a1c00f813d004a027c21f844308ae114443b812b006e042409a80d909ce04743938020804b005c051809100163a1c09e8609011e007c13c921100920a04268827f00f60de425a80a708ba03640758059020201f48a984e7023a1c9c151907d00432b9c08f8a55019e0bdc0988acb15861ee45664017810e002c02482810c1209fc0488557002e18ac9b38021004a01f402e821f0196034c2fb8089006200ac01480b281a7007c076899123f21252065c62b0aae110422180ed01be32c409f40898112034c065414185c6015a022c3e50011008e0118044805f008c017405980b20572006c059001904fe02c887a80070164001405580b2015209ac059028101be02c806e8263008ca2040bf80b202fa03ec05900f9029e01180a6813f016404f406780b2019a00ac023002902560118094825b008c0c940bd80b202f2002c059000904ae02c86f6825301640d8412780460dfa08ec0590239049601185ca823f008c4d8411980461d8a08bc0230d21045602c8a7482130164431410380460c92080c059157103c602c825681db01644a740df80b2122206dc0590365035e02c892a81a701642cd40cd80b223ea063c05911c1030601189f28173008c50240b7804627d2054c02313f5027601189fe80570164015409780462722044c0590bf901fe01189e080ef008c5004063804626ca030c02313f9017e392921b09e614da02ec69d0111014e0058be8808b22e40224033804627da018c01d02d6104a017ca0513fe15f44fe4025802e00940c081830a16014c27a802f00464fe426392551116053c0538a7f0452008c9088924805f005c01193f907d60724003402586b20086019801727f2008c01084c708a20094280850b004622e430484f51572495402f8394804b0084011845108be22e42ab8195032e19d40248061004a247a010c02100a601242ab81968043005c9fc8023117218242ab8021005e1d3439f8747111600c40638091177900be02e80e7005e065c33a88db03f1008601188b9004200742fa403386b200cc0988053002e4fe401185570a1613d4445925500ba029c02fc61902950176285805307d6008c45c800700be28d40cc81630f9500ce00b80330aae0d4402e90e70a2101860ca81971116059c4c8820680bb0d441d640338aae0d6433a401786b2155c22e8507002e065c33a84ed010e115c92a84a8802f02440cb400980460022007c01d010e0b7c4698108801300240058388801b093c128825f001d0026907802d15ba00248f1877523ce47cc1a992b507262334057828503921bfa004d1e323e6479c9b381eb119a28d41a992b50eea0e4c0288759045222e48cd907f14e62f040048bc7042e2e542e3886d0d522eec5e186fb1741002629c88ea800f001c80385011fd2141c004850b00ed00262838fe90a16003482a803300121c9402f828320d6259c3f889e71ce2071c0aa89c4801b142c39280170c12017c27a800d2472259c3f88d9b1409005e285872500660024285801700a6182402f84f500ba002c02883570046055405480b680bb182436086c30146023c6e78fbf1f5a01840cd83a28067142c004850709ea3fa4392818504fa002c0118127005a02e403b8f5100ba37fc078805d006609343e3807f0f0a412c031902280ff30c4824405d9e063c5c152851b145a017463340798c12023c00f407787be414a004c27700110036828904d208a37ec0928f188013142c13984f50a0e01dc00b8053005a016c1ab888b12220cc445b800b00465194192892505be09842b481310ba224b40064007a00e001c2808009209d01de360805a8013002402dc609012d0026285853900be2fe40aa80230012142c29c823d00a60d64898888b0c12186c27a85070112016c47a8a7f0b82035c00593670b7a0eac1d882f705fe01bc40f8b62801309dc004400da0aa091c78d40098a0e0554285823d0c12186c00482cf26ce0eac1d8806f01b500263048082800f401c280860900a613d4006802302aa22e42838f790a16053c02f9131000e01dc05186190012167c445868111ea01fc3b784591bfe414c4dc80d680ef014c28084f5001a0554283850b00be001c4bc814f1ef2002c01188b90c1216fc03b904d00f2420c1b885f70b4202240a483b101ae03046cd40798c12167c026808280ef0034280850b00be25e401188b9029e014c2df84f52802141c7bc800b0c1201dc53a859f00f21d5c1f04077801a1404285805f12f2008c45c814f00a616fc27a940102aa141c0038f790c120c4484183710cda37fc06680df013a108403b409da03e408c04e8f03211e44cc1cd80d31cbd01de005851b00ee3d4c04e8ec5211e047c1c989e881bf412c823809d1e2e423c899839b1cd2034e07d80d6819b3cec7df80611f5a01de28d8613080a050a003cf7922da033406f80071b9e018403b4007800e36ec7a98f371e8e3d3436184210251001e0698df92036412c7c58421000d034e07686c301a637147c384210a8e451403140ed9c023e545aa902281bf008c45c80a300122cac445807f088204d44a740d3863a1b0c3f28aa6819b3d3c7e69045209a3e3418e8305173215fc53640779e763f347df8f7f15423eb202dc16b0815003628080cd1e9e)))) (q (q (ReplayFast.packedGroup 6 0x1cc3248021067e00f45d192b514f641b45f2810d0eba00045cc919b00b90006374819f076a0004193832101a20d82000c6e9076a00ec00087fd063e489201ec94700b90086010835300b1008602e8059005a2b9401e8021045200fc0c880c7049e026201fc02d23c641fc572403d80b200b48f18ae50e7e055c0a782df00b9008601e803f030e02740288073178200fc29c82ff000e01d4011854d17aa232444b87ff085a468c17b83fb179a2d0c93a8015012a00b403a802107d609fc57281a50d2641b459e403f80a23f340fd803f01ce08a402c403f84fe05fc00880cd01ea144c15782cb15c900f6039809d26ce00d617f8006804b00b4572400184260002011ca3b0121007601e82cc803745b4455812322cd004e31f8070801f09e413b800f1ba603ec036802d04e6186c058805b04c2025c00d82cb00260a1416d828b01820154462806307b2227c04e400f805a09cc12f826104ee003c00d80ff01ee03f401480510012186c05882cb05a2004c14282db05160df40298103173a2ea41ec92b504520edc5f28a81004600d40cf890d10f20c7c01f401b8c3602c404b80130171003e016827304be09dc380800f012e0efc16583d9256a251c14280910085003e07d802900a209cc13c861b0162016c04f825f04c20b2c16d828b0626003c6d38dab1b6e4cd43618da1004a36c2007c25f013e09cc13c82cb05160c4c016861b0162020c02d808500a200b497f800f1b85000e02d8273000639149a28e1e8007097c13982cb0516027c189861b051e0b7400182d104c209e4154805b0c36020c16d801b003a4d1471e401d80a2016c16d801d268a19da00ec6c3268a469472c80251c29006e00490911b2a38bc70e89b5266a109473784270dd6513c0708e0f1c5214b40ea801c801f0aa43619345234a379c0078da28023004400d808701ad008e29c8c51220a008c072406580ca014a005c00b0241028600580e2808b002c02240158016005204ac00b0129027e00585a08123002c0a2405980160162047c00b23ad022e0058a7c8113002c5cd408180162e9203ec00b168901ee0058bce80ef002c03b407980162f5a039c00b17c101ae0058bdc807b00f4164406980162212032c2ff017100f601e82c523ce015a02ec00b02e2027201ec27f0582202c13e8273039d0076014801d0596009423f810a803b006c00e80ef0216051c21f803c809f002c096400f8312055c00782db0049010e05c809d00c605b406040219f52005c6e94007800e165c0274007809e001c58c8bb8800f02dc02e8a7100162ed417e8adb004216045d88093000d008605b800b176a0bf456d8069000f019405b800701ba002c5da8bab175e469c41c8891104e128c237853f008600841e34069800e002c5da80b700ba29c404985491762068494f81cb02ce0fec39e8533277e132415e883680cb4fe40284007975a2eac005800700bf12d4468405d808e013e5d5800b000f2ed45d9805d022e046405b80c3078e01cc2e3806510e221b407d8891106a001c1fd8113277e0a2c5d68b9f13aa484403d8b9314e221845dc80bf00a21aa4362868b0025001e5d980c3078e01cc032807500d22ebc0b3804f14e2001c5b8404f816e2ecc06183c700e601940348baf0102017408b81190b8e21b441a8bb5009e03245d68885277e106c03c9006809f2ed405b8bb301860f1c039806500d22ebc0b3856300ba045c08c85c710de1edc436885f106a03ec5cf8861177201ac5d688850fb64efc73784310836401c027805f1762036c459405f97664ec41be846300bd01ae0358bb280d302dc5d980c3078e01cc032805d01f22ed49258bad13aa032403d9275172601a4538809502be22b45d840738a7215042b9805102ce02045bf8113051e03b2032c3c701862ecc02e81170232171c032886d175a217c06480af050a01cc538807b8186001c04d4073973e2ed408b8119176605b45dc80bf00a21eec1fd806ba4ea4f6c04a8431176215fc21940659766017408b81190b8e21cc3d48871104e02dc23780dd020e02b40058bb5110a04cc218846707d610ba02ec7650ebe014405f8bb880b3162c04e40498036043a022c3590115010e48380b680630e3c11340078062002c10f815506b20a0413e8277269644d48ea816102c6001c0a080bd078e01945bd8328806316941ac80310c12028c0058e87008e0554021804501aa012a022c08f043e05540f181e723be11a488593428087221422f845103ce1252018c5a506b205f40058047043e09dc13e808f00622214088921124ae03542ad403188da0354014c00b000f031400580ab0062012c01483d90452002c0de81fd040a05840b382e705d209e40cb81570d061bac0508006806300a40258229037a17540cc808700e500a602581bd005202d4038802b85ce09e413080e9019a1eba014c00b015600ac02583d9005208c49b380430a7200b40058ae700a22b5c04b8ae50d52089443888510a9a049c3758ae1242249d400a815f0a46016ca62402b809600a411892af06d608a40c38e6b028e01ac16d83388053012c8a182850a72478c39d92af06fa1e041ec802d00162b9c1d7809715b22b94112886d0fea068c5678ae2804b055c0aa8147014a04bc06d8129036d008612f853f1192468c19f8075001a0a0a003c49f110a001c1f58044803f) (ReplayFast.packedGroup 5 0x2014018889100c2024c05488c90065000e0238001801602b400180290046001419f800f00ae004c00083bf001a2754024825f129623142078283003e005401b40018026003c02b8005067e00a400b806f0001004e0078057000a002c0568003005202fc19f83bf001a097c16885a30035003e002833f005241b4007400580520014609800f802600a40168001800602e4011800100c6267c0604005801602b400180290046000400380050172046c031821f02aa16448c2802f27460302002c057000e000c01480230002006400e806301820e0480b92350af615fc29c8061020a04944d080050069002e00180010042014401c803b00560f0c0008003001e018c10b80290016008c45e887910124cdc013876a807700ac1e180570042003c001802900460cfc1df9405168e2ba412f8745050a013c14781152366010a01cc541006500d62c7921b1341001600291668057000c01480070056304c05c402b8002000c00780630052008c430802d018100860008003001e018c0118021017221840608001000600a4011813b000e00e408d807f067e01ba010c003001e018c0148023000204e405d8105000e0df403081372761005e01485570b4a03541ac8a8e801f0064000802901e6001c00b8003004600ac1be85a501aa019c010800f202d00ae1768028802f00a40798056801f0cfc04d40038006015c00582f70052000c0078c131691004e0798028801f00a407991e70726000c000800b05ee297c59b8583001d000e00580030069003e88e886f10fa1da49624003802600a49b391e706a6005c161800f0005005e1a991e30e7e00aa009c02924221d2c31e91e706a601c400982c30506005c034879080730b4c02b4027804e0192016c39323cd009e00e83810181002e048800b000e00b401380010072014c01d8393073e02044cf808a8077002c8f380068073002c003802d1826009a005c02d004e0f0c01280570016014c01c833f01422ba40b2825f280a0a3c19a8607078900e61e1800b00a600640168027003a023c0128051000250cc004401d87360072005c3c3005a009c01d808b00720df400e800a80770f0c02b80250002046c4cf833f014202040278ae880730f0c02b8025005a009c0008155043e00e480b833f014231dc4ea8069003d00e62be81ab00d5009601683c3008a015a00ec04f0039001601c86a1000900862bd802f0082477a000c02500b201cc010833f20da2f94114803d14f600ec0008bcd013a478c957839317460bdc5a19211015e00fc1308285242a1fec41580cd1406039c5ed86eb1416470201ec307004100ee04e821301e629ea000c09d01ba)) (q (ReplayFast.packedGroup 2 0x22c1c780510ec2000c10c83c3011202844d2880310fa001403c809300d6160492f4005800608640008b1900a60e3c4d288050fda214429f928f2412095403d82f3242201f2001c003252e0002001c00123e6012c00180070002018c0288077000a0cfc095870520fe0bd403f4005800201dc58c80b92876) (q (ReplayFast.packedGroup 1 0x14026800b00f214fc006807b081a0ff42aa902a801b017c000400b869a08ac2a790b7051214843df801101e202340948c9e800b000458c8053008e) (ReplayFast.packedGroup 0 0x800323e6001a001c00305fe009402880090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33189 : (runProg 6 (evenMask 217) (s33189,get4 s33189 0) p33189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h54 h76 h84 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z7746 u54 54) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R (R Z4823 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,(R Z5616 u100 100),Z1787,Z1787⟩,⟨(R u49 Z2549 49),Z6868,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3829,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5114 u26 26) u90 90),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2009,Z5856,Z2009,Z2009⟩,⟨(R u113 Z2953 113),(R (R Z7051 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z370 24),Z4292,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5368,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u106 Z2177 106),Z6216,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3177,Z7257,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z603 76),(R Z4582 u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,Z5497,Z1503,Z1503⟩,⟨Z2358,(R (R Z6681 u54 54) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3300 127),Z7573,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R (R Z7780 u54 54) u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4860 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,(R Z5715 u100 100),Z1827,Z1827⟩,⟨(R u113 Z2634 113),Z6907,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1071,(R Z5156 u100 100),Z1071,Z1071⟩,⟨Z2039,Z5962,Z2039,Z2039⟩,⟨(R u106 Z3008 106),Z7130,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z406,Z4356,Z406,Z406⟩,⟨Z1345,Z5403,Z1345,Z1345⟩,⟨Z2205,Z6424,Z2205,Z2205⟩,⟨Z3226,Z7278,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),Z4698,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1541,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1541,Z1541⟩,⟨Z2390,Z6731,Z2390,Z2390⟩,⟨Z3376,Z7642,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z7814,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4892,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),Z5747,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z6970,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4006,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1108,(R (R Z5313 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u102 Z2071 102),Z6028,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3071,Z7177,Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4413 u26 26) u90 90),Z459,Z459⟩,⟨Z1401,(R (R Z5426 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2259,Z6548,Z2259,Z2259⟩,⟨(R u127 Z3251 127),(R (R Z7351 u54 54) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z4764,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2475,(R (R Z6791 u54 54) u118 118),Z2475,Z2475⟩,⟨Z3463,Z7668,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7844 u54 54) u118 118),(R u65 Z115 65)⟩,⟨(R u84 Z949 84),Z5089,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1965 102),(R Z5784 u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2855,(R (R Z7007 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,(R (R Z5334 u26 26) u90 90),Z1174,Z1174⟩,⟨Z2125,Z6136,Z2125,Z2125⟩,⟨(R u116 Z3115 116),Z7229,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4514 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,Z5458,Z1470,Z1470⟩,⟨Z2304,Z6598,Z2304,Z2304⟩,⟨(R u63 Z3268 63),(R (R Z7432 u54 54) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,(R (R Z4799 u26 26) u90 90),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5581 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6839,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3551,(R (R Z7703 u54 54) u118 118),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z7753,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R Z4828 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5647,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6879 u54 54) u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u76 Z178 76),Z3848,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1046,Z5134,Z1046,Z1046⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,⟨Z2961,(R (R Z7105 u54 54) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨Z1273,Z5372,Z1273,Z1273⟩,⟨(R u106 Z2181 106),Z6230,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3196,(R (R Z7263 u54 54) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z607 76),Z4636,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1510,Z5504,Z1510,Z1510⟩,⟨(R u102 Z2376 102),Z6688,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3323,Z7608,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7787,(R u65 Z32 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4865 u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1836,Z5728,Z1836,Z1836⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6912,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,Z5180,Z1076,Z1076⟩,⟨Z2049,Z5986,Z2049,Z2049⟩,⟨(R u63 Z3025 63),Z7141,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4372 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,Z5407,Z1355,Z1355⟩,⟨Z2218,Z6474,Z2218,Z2218⟩,⟨(R u63 Z3232 63),Z7283,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4714,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1548 u90 90),(R (R Z5531 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u102 Z2394 102),Z6753,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3395,(R (R Z7650 u54 54) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R (R Z7821 u54 54) u118 118),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z4898,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1907 102),Z5752,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2814 63),Z6977,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z287,Z4020,Z287,Z287⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5317 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨(R Z3095 u52 52),Z7184,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4418 u26 26) u90 90),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u84 Z1425 84),(R (R Z5430 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2269 106),(R (R Z6563 u54 54) u118 118),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3255 127),Z7365,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,(R (R Z4785 u26 26) u90 90),Z693,Z693⟩,⟨(R u24 Z1624 24),(R (R Z5560 u26 26) u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2491,Z6818,Z2491,Z2491⟩,⟨Z3489,(R (R Z7676 u54 54) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z953 84),Z5099,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5788 u100 100),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u116 Z2902 116),Z7016,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4258 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z5338 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z6163 u54 54) u118 118),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3128 63),Z7234,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4530,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5463,Z1480,Z1480⟩,⟨Z2319,Z6631,Z2319,Z2319⟩,⟨(R u63 Z3272 63),(R (R Z7442 u54 54) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,Z4807,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5585 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z6846 u54 54) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3572,(R (R Z7716 u54 54) u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7764 u54 54) u118 118),(R u65 Z19 65)⟩,⟨Z758,(R Z4849 u100 100),Z758,Z758⟩,⟨(R Z1814 u100 100),Z5661,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2577 113),Z6889,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1057,Z5142,Z1057,Z1057⟩,⟨Z2027,Z5868,Z2027,Z2027⟩,⟨(R (R Z2990 u26 26) u42 42),Z7112,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z394,Z4312,Z394,Z394⟩,⟨(R Z1282 u90 90),(R Z5378 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2185 106),Z6263,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3210,Z7267,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z612 76),Z4678,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1520,Z5508,Z1520,Z1520⟩,⟨(R u106 Z2381 106),(R (R Z6712 u54 54) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3351,(R (R Z7625 u54 54) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,Z7793,(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z4878,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6925,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨Z1081,Z5185,Z1081,Z1081⟩,⟨(R Z2053 u38 38),Z5996,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3050 127),Z7154,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5415,Z1381,Z1381⟩,⟨Z2237,(R (R Z6526 u54 54) u118 118),Z2237,Z2237⟩,⟨(R u63 Z3238 63),Z7289,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4752,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1552 u90 90),(R (R Z5537 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6759,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,Z7655,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7826,(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z4903,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1951 102),(R Z5765 u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2837 127),Z6987,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4038,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5324,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2108 u42 42),Z6104,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3100,Z7195,Z3100,Z3100⟩⟩,⟨⟨(R u106 Z492 106),Z4458,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u76 Z1430 76),Z5440,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z6576,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3259 127),(R (R Z7381 u54 54) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R Z4789 u100 100),Z702,Z702⟩,⟨(R Z1653 u88 88),(R (R Z5564 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2502,Z6824,Z2502,Z2502⟩,⟨Z3496,(R (R Z7683 u54 54) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z999 84),(R (R Z5104 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1978,Z5828,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z7021,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4266,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1186 24),Z5344,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2169 106),Z6184,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3153 127),Z7240,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4542,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5470 u100 100),Z1491,Z1491⟩,⟨Z2342,Z6639,Z2342,Z2342⟩,⟨(R u127 Z3292 127),Z7469,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4813 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),Z5600,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2531 113),Z6852,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3582,(R (R Z7725 u54 54) u118 118),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7774 u54 54) u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4855,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1820,(R Z5711 u100 100),Z1820,Z1820⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6896,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,Z5147,Z1064,Z1064⟩,⟨Z2035,Z5872,Z2035,Z2035⟩,⟨(R u106 Z2997 106),Z7121,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z402 u88 88),Z4324,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1287,Z5391,Z1287,Z1287⟩,⟨Z2189,Z6312,Z2189,Z2189⟩,⟨Z3219,Z7273,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z616 76),Z4686,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1534,(R (R Z5517 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u106 Z2386 106),Z6720,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3359,Z7634,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R (R Z7806 u54 54) u118 118),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4882,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z5742,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6941,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z276,(R (R Z3994 u26 26) u90 90),Z276,Z276⟩,⟨(R u24 Z1088 24),Z5189,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z2060 102),Z6011,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3061 127),Z7163,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4406 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5420 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2242,Z6539,Z2242,Z2242⟩,⟨(R u63 Z3247 63),Z7335,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R Z4758 u100 100),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5541 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6768,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,Z7663,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R (R Z7835 u54 54) u118 118),Z88⟩,⟨(R Z939 u20 20),(R Z5078 u100 100),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1957 102),(R Z5778 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2847 127),Z6996,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,⟨(R u24 Z1136 24),(R (R Z5328 u26 26) u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2115 106),Z6124,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3109,Z7220,Z3109,Z3109⟩⟩,⟨⟨(R u106 Z503 106),Z4496,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5448,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u76 Z2287 76),Z6584,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3264,(R (R Z7390 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z711,Z4795,Z711,Z711⟩,⟨(R Z1657 u88 88),(R (R Z5576 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2509 49),Z6832,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3506,Z7692,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3764,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5110 u26 26) u90 90),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2002,Z5834,Z2002,Z2002⟩,⟨(R u113 Z2943 113),(R (R Z7032 u54 54) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4274 u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1196 24),Z5350,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2173 106),Z6207,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3164 127),Z7248,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4568 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1497,Z5486,Z1497,Z1497⟩,⟨Z2347,(R (R Z6665 u54 54) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3296 127),(R (R Z7488 u54 54) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4818 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5606,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2535 113),Z6863,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3593,Z7735,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7748,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R (R Z4824 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,Z5628,Z1788,Z1788⟩,⟨(R u49 Z2550 49),(R (R Z6872 u54 54) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3830,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5116,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2010,Z5857,Z2010,Z2010⟩,⟨(R u113 Z2955 113),Z7064,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4296,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1235,Z5369,Z1235,Z1235⟩,⟨(R u106 Z2178 106),(R (R Z6226 u54 54) u118 118),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3183,Z7258,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z604 76),(R Z4584 u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1504,Z5501,Z1504,Z1504⟩,⟨Z2364,(R (R Z6682 u54 54) u118 118),Z2364,Z2364⟩,⟨Z3317,Z7581,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7781,(R u65 Z29 65)⟩,⟨(R u79 Z787 79),(R Z4862 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1829,(R Z5716 u100 100),Z1829,Z1829⟩,⟨(R u113 Z2635 113),Z6908,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1072,Z5168,Z1072,Z1072⟩,⟨Z2040,Z5963,Z2040,Z2040⟩,⟨(R Z3013 u90 90),(R (R Z7135 u54 54) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4360,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5404,Z1349,Z1349⟩,⟨Z2212,(R (R Z6444 u54 54) u118 118),Z2212,Z2212⟩,⟨(R Z3227 u118 118),Z7279,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4700,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,(R (R Z5528 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6738,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3378,Z7643,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R (R Z7817 u54 54) u118 118),(R u65 Z62 65)⟩,⟨Z864,Z4894,Z864,Z864⟩,⟨(R u102 Z1901 102),Z5748,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),Z6971,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z4008,Z284,Z284⟩,⟨Z1110,Z5314,Z1110,Z1110⟩,⟨(R u102 Z2072 102),Z6064,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3087,Z7180,Z3087,Z3087⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4414 u26 26) u90 90),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z5427 u26 26) u90 90),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R Z2263 u42 42),Z6551,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3252 127),Z7357,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4766,Z689,Z689⟩,⟨Z1606,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1606,Z1606⟩,⟨Z2477,Z6808,Z2477,Z2477⟩,⟨Z3465,(R (R Z7671 u54 54) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7845,(R u65 Z116 65)⟩,⟨(R u84 Z950 84),Z5091,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1968 102),(R Z5785 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,Z7008,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z4172,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R (R Z5335 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6143,Z2135,Z2135⟩,⟨(R u116 Z3117 116),Z7230,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4516 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z5460,Z1471,Z1471⟩,⟨Z2315,Z6600,Z2315,Z2315⟩,⟨(R u63 Z3269 63),Z7434,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z4800,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5582 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6841,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3553,(R (R Z7710 u54 54) u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7754,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4832,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,Z5655,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6880,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u84 Z179 84),Z3849,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1051,Z5136,Z1051,Z1051⟩,⟨Z2019,Z5864,Z2019,Z2019⟩,⟨Z2965,Z7107,Z2965,Z2965⟩⟩,⟨⟨Z383,Z4304,Z383,Z383⟩,⟨Z1274,(R Z5374 u100 100),Z1274,Z1274⟩,⟨(R u106 Z2182 106),Z6232,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3200,Z7264,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z609 76),Z4638,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1514,Z5505,Z1514,Z1514⟩,⟨Z2377,(R (R Z6695 u54 54) u118 118),Z2377,Z2377⟩,⟨Z3324,Z7612,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,(R (R Z7789 u54 54) u118 118),(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4866 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1839 u52 52),Z5729,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6913,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R u24 Z1077 24),Z5182,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2050,Z5990,Z2050,Z2050⟩,⟨(R u63 Z3037 63),(R (R Z7143 u54 54) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z429,(R (R Z4376 u26 26) u90 90),Z429,Z429⟩,⟨Z1364,Z5409,Z1364,Z1364⟩,⟨Z2223,Z6476,Z2223,Z2223⟩,⟨(R u63 Z3233 63),(R (R Z7285 u54 54) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4716,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),(R (R (R Z5532 u26 26) u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2401,Z6754,Z2401,Z2401⟩,⟨Z3403,Z7652,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,Z7822,(R u65 Z66 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4899,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1913,(R Z5762 u100 100),Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R (R Z6980 u54 54) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4028,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5321,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2104 u42 42),(R (R Z6095 u54 54) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3096 u52 52),(R (R Z7186 u54 54) u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z4420 u26 26) u90 90),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u76 Z1426 76),Z5431,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2271 106),(R (R Z6564 u54 54) u118 118),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3256 127),(R (R Z7375 u54 54) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,Z4786,Z694,Z694⟩,⟨Z1629,(R (R Z5561 u26 26) u90 90),Z1629,Z1629⟩,⟨Z2493,Z6819,Z2493,Z2493⟩,⟨Z3491,Z7678,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z5100,Z960,Z960⟩,⟨(R (R u102 Z1975 102) u118 118),Z5823,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7017,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4260 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R (R Z5339 u26 26) u90 90),Z1181,Z1181⟩,⟨(R u106 Z2166 106),(R (R Z6164 u54 54) u118 118),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3140 63),(R (R Z7236 u54 54) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z5465 u100 100),Z1481,Z1481⟩,⟨Z2326,Z6632,Z2326,Z2326⟩,⟨(R u63 Z3273 63),(R (R Z7451 u54 54) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z723,Z4809,Z723,Z723⟩,⟨Z1712,(R (R Z5586 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2528 113),Z6847,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3574,Z7717,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7765,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4851,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),Z5704,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),Z6890,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1058,Z5143,Z1058,Z1058⟩,⟨Z2028,Z5869,Z2028,Z2028⟩,⟨(R (R Z2991 u26 26) u42 42),Z7113,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z397,(R (R Z4314 u26 26) u90 90),Z397,Z397⟩,⟨(R Z1283 u90 90),(R Z5379 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2186 106),Z6275,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3213,Z7268,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z613 76),Z4680,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1528,(R (R Z5510 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u102 Z2382 102),Z6713,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3352,(R (R Z7628 u54 54) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R (R Z7796 u54 54) u118 118),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4879,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z5739,Z1886,Z1886⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6931,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3986,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨(R Z2056 u38 38),Z5999,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z3051 127),(R (R Z7156 u54 54) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4392 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5416,Z1382,Z1382⟩,⟨Z2238,(R (R Z6528 u54 54) u118 118),Z2238,Z2238⟩,⟨(R u63 Z3239 63),(R (R Z7292 u54 54) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4754 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5538 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6760,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R (R Z7658 u54 54) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R (R Z7828 u54 54) u118 118),(R u65 Z70 65)⟩,⟨(R Z915 u90 90),Z5073,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1952 102),(R Z5766 u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2840 127),Z6988,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4040,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨(R u106 Z2110 106),Z6107,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u116 Z3105 116),Z7197,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z496 76),Z4460,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5441,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u106 Z2280 106),Z6580,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3260 127),Z7382,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z705,Z4791,Z705,Z705⟩,⟨(R Z1654 u88 88),(R (R Z5565 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2503,(R (R Z6827 u54 54) u118 118),Z2503,Z2503⟩,⟨Z3498,(R (R Z7687 u54 54) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1989,Z5829,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R (R Z7025 u54 54) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z4268,Z349,Z349⟩,⟨(R u24 Z1190 24),Z5346,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2170 106),Z6196,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3154 127),Z7241,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4544,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1494,(R Z5471 u100 100),Z1494,Z1494⟩,⟨Z2343,(R (R Z6647 u54 54) u118 118),Z2343,Z2343⟩,⟨(R u127 Z3293 127),(R (R Z7472 u54 54) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4814 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),Z5602,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2532 113),(R (R Z6854 u54 54) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3586,(R (R Z7728 u54 54) u118 118),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7776,(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4856,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,(R Z5712 u100 100),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6899 u54 54) u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1065,(R Z5152 u100 100),Z1065,Z1065⟩,⟨Z2036,(R (R Z5947 u54 54) u118 118),Z2036,Z2036⟩,⟨Z3002,Z7123,Z3002,Z3002⟩⟩,⟨⟨(R Z403 u88 88),Z4326,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨Z2191,(R (R Z6343 u54 54) u118 118),Z2191,Z2191⟩,⟨Z3222,Z7274,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z617 76),Z4688,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1535,(R (R Z5518 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u106 Z2387 106),Z6726,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3372,Z7638,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,Z7808,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4889,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1896 u38 38),Z5743,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z6944 u54 54) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z3996 u26 26) u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1090 24),Z5190,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2064,(R (R Z6023 u54 54) u118 118),Z2064,Z2064⟩,⟨(R u127 Z3062 127),(R (R Z7165 u54 54) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4408 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1392,Z1392⟩,⟨Z2247,Z6540,Z2247,Z2247⟩,⟨(R u127 Z3248 127),Z7336,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z680,Z4760,Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6772,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,(R (R Z7665 u54 54) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R (R Z7838 u54 54) u118 118),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),Z5080,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1959 102),(R Z5779 u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),(R (R Z6999 u54 54) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4134 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,(R (R Z5329 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u106 Z2116 106),Z6131,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u116 Z3111 116),Z7223,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨Z2295,Z6587,Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R (R Z7393 u54 54) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z713,Z4796,Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5577 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6834,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3517,(R (R Z7695 u54 54) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3765,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z5111 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2004,Z5835,Z2004,Z2004⟩,⟨(R u113 Z2946 113),(R (R Z7036 u54 54) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4276 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1197 24),(R Z5363 u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2174 106),Z6208,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3165 127),Z7250,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4576 u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨Z2348,(R (R Z6667 u54 54) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3297 127),Z7567,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4820 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6864,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,Z7736,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7749,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R Z4825 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨(R u49 Z2551 49),Z6874,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3842,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1023,(R Z5117 u100 100),Z1023,Z1023⟩,⟨Z2013,Z5859,Z2013,Z2013⟩,⟨(R u113 Z2956 113),(R (R Z7066 u54 54) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z373 24),Z4298,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R Z1259 u26 26),Z5370,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2179 106),(R (R Z6227 u54 54) u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3184,Z7260,Z3184,Z3184⟩⟩,⟨⟨(R u76 Z605 76),Z4628,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1508,Z5502,Z1508,Z1508⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6683 u54 54) u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3318,(R (R Z7595 u54 54) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,Z7782,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R Z4863 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1831,Z5726,Z1831,Z1831⟩,⟨(R u113 Z2636 113),Z6910,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1074,Z5169,Z1074,Z1074⟩,⟨Z2047,Z5964,Z2047,Z2047⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z5405,Z1350,Z1350⟩,⟨Z2214,Z6448,Z2214,Z2214⟩,⟨(R Z3228 u118 118),(R (R Z7281 u54 54) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4710,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,(R (R Z5529 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6746 u54 54) u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3380,Z7647,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,Z7818,(R u65 Z63 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4896,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1905 102),Z5749,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2750 u118 118),Z6972,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z285,(R Z4012 u100 100),Z285,Z285⟩,⟨Z1119,Z5315,Z1119,Z1119⟩,⟨Z2076,Z6068,Z2076,Z2076⟩,⟨(R Z3092 u52 52),Z7181,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z4415 u26 26) u90 90),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5428 u26 26) u90 90),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6552,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3253 127),(R (R Z7360 u54 54) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4767,Z690,Z690⟩,⟨(R u24 Z1617 24),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2478,Z6811,Z2478,Z2478⟩,⟨Z3467,Z7672,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R (R Z7848 u54 54) u118 118),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),(R Z5092 u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5786 u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R Z2880 u52 52) u54 54),Z7011,(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩⟩,⟨⟨(R u79 Z334 79),Z4176,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R (R Z5336 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2163 106),Z6144,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3120,Z7232,Z3120,Z3120⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4522,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,Z5461,Z1478,Z1478⟩,⟨Z2317,(R (R Z6623 u54 54) u118 118),Z2317,Z2317⟩,⟨(R u63 Z3270 63),Z7437,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,Z4802,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5583 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z6842,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3555,Z7713,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z7757 u54 54) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z4835,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),Z5657,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),(R (R Z6883 u54 54) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3854,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1052,(R Z5138 u100 100),Z1052,Z1052⟩,⟨Z2024,Z5865,Z2024,Z2024⟩,⟨(R Z2986 u42 42),Z7108,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z390,Z4306,Z390,Z390⟩,⟨Z1277,(R Z5376 u100 100),Z1277,Z1277⟩,⟨(R u106 Z2183 106),Z6255,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3201 u54 54),Z7265,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u76 Z610 76),Z4640,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1515,Z5506,Z1515,Z1515⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6696 u54 54) u118 118),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3326,Z7613,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7790,Z35⟩,⟨(R u79 Z792 79),(R Z4867 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1843 u52 52),Z5730,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2684 116),(R (R Z6915 u54 54) u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u24 Z1078 24),Z5183,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2051 u38 38),Z5991,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3045 127),Z7144,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4378 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5412,Z1366,Z1366⟩,⟨Z2224,(R (R Z6488 u54 54) u118 118),Z2224,Z2224⟩,⟨(R u63 Z3234 63),Z7286,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4722,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1550,(R (R Z5534 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6755,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3412,Z7653,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,Z7823,(R u65 Z67 65)⟩,⟨(R Z889 u26 26),Z4900,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1917,(R Z5763 u100 100),Z1917,Z1917⟩,⟨(R u63 Z2826 63),Z6982,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4034,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5322,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2105 u42 42),(R (R Z6096 u54 54) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3097 u52 52),Z7190,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u76 Z486 76),Z4426,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5432,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6566,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u127 Z3257 127),Z7377,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4787,Z695,Z695⟩,⟨Z1644,(R (R Z5562 u26 26) u90 90),Z1644,Z1644⟩,⟨Z2498,Z6820,Z2498,Z2498⟩,⟨Z3493,(R (R Z7680 u54 54) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R (R Z5102 u26 26) u90 90),Z969,Z969⟩,⟨(R (R u102 Z1976 102) u118 118),Z5824,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2912,Z7018,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4262,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1184 24),Z5341,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2167 106),Z6168,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3151 127),Z7238,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4538,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5467 u100 100),Z1482,Z1482⟩,⟨Z2339,Z6635,Z2339,Z2339⟩,⟨(R u63 Z3274 63),(R (R Z7459 u54 54) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4810,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5587,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2529 113),Z6849,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,(R (R Z7721 u54 54) u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z7768 u54 54) u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4853,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6891,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3862,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1059,Z5144,Z1059,Z1059⟩,⟨Z2029,Z5870,Z2029,Z2029⟩,⟨Z2992,Z7114,Z2992,Z2992⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4316 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1285 u90 90),(R Z5380 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2187 106),(R (R Z6286 u54 54) u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3215,(R (R Z7270 u54 54) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z614 76),Z4682,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1529,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1529,Z1529⟩,⟨(R u102 Z2383 102),Z6714,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3353,(R (R Z7632 u54 54) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R Z7801 u54 54) u118 118),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4880,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z5740,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6934,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3988,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1084,Z5187,Z1084,Z1084⟩,⟨(R u102 Z2058 102),Z6004,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3056 127),Z7159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4400 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5418 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2240,Z6535,Z2240,Z2240⟩,⟨(R u63 Z3242 63),Z7296,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4755,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5539 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6762 u54 54) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3420,Z7661,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7829,(R u65 Z71 65)⟩,⟨Z917,(R (R Z5074 u26 26) u90 90),Z917,Z917⟩,⟨(R u102 Z1954 102),(R Z5774 u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2841 127),(R (R Z6990 u54 54) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4042,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1130 24),Z5326,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2112 106),Z6108,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u116 Z3106 116),(R (R Z7200 u54 54) u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4462,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u84 Z1438 84),Z5442,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6582,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3261 127),Z7383,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z707,Z4793,Z707,Z707⟩,⟨Z1655,(R (R Z5573 u26 26) u90 90),Z1655,Z1655⟩,⟨Z2504,Z6829,Z2504,Z2504⟩,⟨Z3500,Z7688,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u84 Z1004 84),(R (R Z5107 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1990,Z5832,Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z7027,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4270,Z353,Z353⟩,⟨(R u24 Z1191 24),Z5348,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2171 106),Z6199,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3162 127),Z7243,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4548,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1495,(R Z5472 u100 100),Z1495,Z1495⟩,⟨Z2344,(R (R Z6648 u54 54) u118 118),Z2344,Z2344⟩,⟨(R u127 Z3294 127),Z7474,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4815 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5604,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2533 113),Z6858,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3589,(R (R Z7732 u54 54) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7777,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4857,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1823,(R Z5713 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2632 113),Z6904,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1069,(R Z5153 u100 100),Z1069,Z1069⟩,⟨Z2037,Z5959,Z2037,Z2037⟩,⟨(R u106 Z3003 106),(R (R Z7126 u54 54) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z404 u88 88),Z4328,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1343,Z5394,Z1343,Z1343⟩,⟨Z2203,(R (R Z6344 u54 54) u118 118),Z2203,Z2203⟩,⟨(R Z3224 u118 118),(R (R Z7276 u54 54) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z618,Z4694,Z618,Z618⟩,⟨Z1536,(R (R Z5520 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u102 Z2388 102),Z6727,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3373,Z7639,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z7810 u54 54) u118 118),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4890,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6961,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z281,Z4000,Z281,Z281⟩,⟨Z1093,Z5191,Z1093,Z1093⟩,⟨Z2066,(R (R Z6024 u54 54) u118 118),Z2066,Z2066⟩,⟨(R u127 Z3063 127),(R (R Z7168 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4410 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5423 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2248,Z6543,Z2248,Z2248⟩,⟨(R u127 Z3249 127),(R (R Z7341 u54 54) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z681,Z4762,Z681,Z681⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R (R Z6777 u54 54) u118 118),Z2454,Z2454⟩,⟨Z3460,Z7666,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,Z7839,(R u1 Z92 1)⟩,⟨(R Z941 u20 20),Z5085,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1961 102),(R Z5782 u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2850 127),Z7000,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4136 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1168,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1168,Z1168⟩,⟨(R u106 Z2119 106),Z6132,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u116 Z3112 116),(R (R Z7225 u54 54) u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z529 15),Z4504,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1468,(R Z5454 u100 100),Z1468,Z1468⟩,⟨Z2300,(R (R Z6595 u54 54) u118 118),Z2300,Z2300⟩,⟨(R u63 Z3266 63),(R (R Z7397 u54 54) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z714,Z4797,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5578 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6835,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,Z7698,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3823,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5112 u26 26) u90 90),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2006,Z5853,Z2006,Z2006⟩,⟨(R u113 Z2947 113),Z7041,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z367 24),Z4282,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u24 Z1198 24),Z5365,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2175 106),Z6211,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3166 127),Z7252,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4578 u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨Z2351,(R (R Z6668 u54 54) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3298 127),Z7568,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4821 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R Z5609 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2540 113),Z6865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3596,(R (R Z7739 u54 54) u118 118),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R (R Z7752 u54 54) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),Z4827,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,Z5640,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6876 u54 54) u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3847,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1025,Z5124,Z1025,Z1025⟩,⟨Z2015,Z5862,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R (R Z7080 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,Z4300,Z375,Z375⟩,⟨(R Z1260 u26 26),Z5371,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2180 106),(R (R Z6228 u54 54) u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3189,Z7261,Z3189,Z3189⟩⟩,⟨⟨(R u76 Z606 76),Z4634,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1509,Z5503,Z1509,Z1509⟩,⟨(R u106 Z2375 106),(R (R Z6684 u54 54) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3320,Z7598,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R (R Z7785 u54 54) u118 118),(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4864 u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1833,Z5727,Z1833,Z1833⟩,⟨(R u116 Z2678 116),Z6911,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,Z5178,Z1075,Z1075⟩,⟨Z2048,Z5980,Z2048,Z2048⟩,⟨(R u63 Z3024 63),Z7140,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1351,Z5406,Z1351,Z1351⟩,⟨Z2217,Z6456,Z2217,Z2217⟩,⟨(R Z3229 u118 118),Z7282,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4712,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1547 u90 90),(R (R Z5530 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u106 Z2393 106),Z6751,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3394,Z7648,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,Z7819,(R u65 Z64 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4897,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u102 Z1906 102),Z5750,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z6975,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z286 102),Z4018,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1123 u88 88),Z5316,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2081 u100 100),Z6072,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3094,Z7183,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z4416 u26 26) u90 90),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z5429 u26 26) u90 90),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6562 u54 54) u118 118),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3254 127),Z7363,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z4784,Z691,Z691⟩,⟨(R u24 Z1623 24),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2479,(R (R Z6816 u54 54) u118 118),Z2479,Z2479⟩,⟨Z3488,Z7673,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R (R Z7851 u54 54) u118 118),(R u65 Z118 65)⟩,⟨(R u84 Z952 84),Z5098,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5787 u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u116 Z2891 116),(R (R Z7014 u54 54) u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4178,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R (R Z5337 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2164 106),(R (R Z6161 u54 54) u118 118),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3127 63),Z7233,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4524,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,Z5462,Z1479,Z1479⟩,⟨Z2318,(R (R Z6624 u54 54) u118 118),Z2318,Z2318⟩,⟨(R u63 Z3271 63),Z7439,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,(R Z4803 u100 100),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5584 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),Z6843,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3560,Z7714,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7761 u54 54) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4847,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),Z5659,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2576 113),Z6884,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3858,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1053,Z5140,Z1053,Z1053⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨(R (R Z2989 u26 26) u42 42),Z7109,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z392,Z4308,Z392,Z392⟩,⟨Z1280,(R Z5377 u100 100),Z1280,Z1280⟩,⟨(R u106 Z2184 106),Z6256,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3209,Z7266,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z611 76),Z4642,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1516,Z5507,Z1516,Z1516⟩,⟨(R u106 Z2380 106),(R (R Z6711 u54 54) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3328,(R (R Z7621 u54 54) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z7792 u54 54) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4877,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1844 u52 52),Z5731,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6916,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨(R u24 Z1079 24),Z5184,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2052 u38 38),Z5992,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3049 127),(R (R Z7150 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5413,Z1371,Z1371⟩,⟨Z2236,Z6518,Z2236,Z2236⟩,⟨(R u63 Z3235 63),(R (R Z7288 u54 54) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4728,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1551 u90 90),(R (R Z5536 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6757,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3413,Z7654,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7825 u54 54) u118 118),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z4901,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1923,(R Z5764 u100 100),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6985,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z4036,Z290,Z290⟩,⟨(R Z1127 u118 118),Z5323,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2107 u42 42),Z6103,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u116 Z3099 116),Z7191,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4428,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u84 Z1429 84),Z5439,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u76 Z2275 76),Z6568,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3258 127),Z7378,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,Z4788,Z697,Z697⟩,⟨Z1648,(R (R Z5563 u26 26) u90 90),Z1648,Z1648⟩,⟨Z2501,Z6822,Z2501,Z2501⟩,⟨Z3495,Z7681,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z998 84),(R (R Z5103 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨(R u49 Z2917 49),(R (R Z7020 u54 54) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4264,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1185 24),(R Z5342 u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2168 106),Z6172,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3152 127),Z7239,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4540,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5469 u100 100),Z1490,Z1490⟩,⟨Z2341,Z6636,Z2341,Z2341⟩,⟨(R u127 Z3291 127),Z7468,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4811,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5598 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2530 113),Z6851,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3581,Z7723,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7771,(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4854,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1819,(R Z5709 u100 100),Z1819,Z1819⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6894,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z5146,Z1063,Z1063⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R u106 Z2994 106),(R (R Z7116 u54 54) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z401,Z4320,Z401,Z401⟩,⟨(R Z1286 u90 90),(R Z5381 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2188 106),(R (R Z6287 u54 54) u118 118),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3216,Z7272,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z615 76),Z4684,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1530,(R (R Z5515 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6719,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3357,Z7633,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7802,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4881,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z5741,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6939,Z2700,Z2700⟩⟩,⟨⟨Z275,Z3992,Z275,Z275⟩,⟨(R u24 Z1087 24),Z5188,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2059 102),Z6008,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3057 127),(R (R Z7161 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4404 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5419 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2241,Z6536,Z2241,Z2241⟩,⟨(R u63 Z3244 63),Z7325,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,Z4757,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5540 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6763,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7662,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3725,(R (R Z7832 u54 54) u118 118),Z87⟩,⟨(R Z938 u20 20),Z5077,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1955 102),(R Z5775 u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2846 127),Z6994,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z294,Z4044,Z294,Z294⟩,⟨(R u24 Z1135 24),(R (R Z5327 u26 26) u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2113 106),Z6120,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u116 Z3108 116),Z7219,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4470,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u76 Z1439 76),Z5443,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6583,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u127 Z3263 127),(R (R Z7386 u54 54) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4794,Z708,Z708⟩,⟨(R Z1656 u88 88),(R (R Z5574 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2505,Z6830,Z2505,Z2505⟩,⟨Z3505,Z7690,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3763,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5109 u26 26) u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2001,Z5833,Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R (R Z7029 u54 54) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4272,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),Z5349,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2172 106),Z6200,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3163 127),(R (R Z7246 u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4550,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1496,Z5484,Z1496,Z1496⟩,⟨Z2345,Z6652,Z2345,Z2345⟩,⟨(R u127 Z3295 127),(R (R Z7481 u54 54) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5605,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2534 113),(R (R Z6861 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3591,Z7734,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7778,(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4858,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1825,(R Z5714 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2633 113),Z6905,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1070,(R Z5154 u100 100),Z1070,Z1070⟩,⟨Z2038,Z5960,Z2038,Z2038⟩,⟨(R u106 Z3005 106),Z7128,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4332 u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1344,Z5395,Z1344,Z1344⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨(R Z3225 u118 118),Z7277,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4696,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1540,(R (R Z5521 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u102 Z2389 102),(R (R Z6729 u54 54) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3375,(R (R Z7641 u54 54) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R (R Z7813 u54 54) u118 118),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4891,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5746,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),(R (R Z6969 u54 54) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4002,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1107,Z5192,Z1107,Z1107⟩,⟨(R u102 Z2070 102),Z6026,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3068,(R (R Z7172 u54 54) u118 118),Z3068,Z3068⟩⟩,⟨⟨Z455,(R (R Z4412 u26 26) u90 90),Z455,Z455⟩,⟨Z1394,(R (R Z5425 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2250,Z6544,Z2250,Z2250⟩,⟨(R u127 Z3250 127),Z7346,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z686,Z4763,Z686,Z686⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2465,Z6782,Z2465,Z2465⟩,⟨Z3462,Z7667,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R Z7842 u54 54) u118 118),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),(R (R Z5088 u26 26) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1963 102),(R Z5783 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2852 127),Z7002,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,(R (R Z5332 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2121,Z6135,Z2121,Z2121⟩,⟨(R u116 Z3114 116),Z7227,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5456,Z1469,Z1469⟩,⟨Z2303,(R (R Z6596 u54 54) u118 118),Z2303,Z2303⟩,⟨(R u63 Z3267 63),Z7412,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,Z4798,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5579 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6837 u54 54) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3550,Z7700,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3827,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5113 u26 26) u90 90),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2007,Z5854,Z2007,Z2007⟩,⟨(R u113 Z2952 113),Z7043,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4284,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1202 24),Z5367,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2176 106),Z6212,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3175,(R (R Z7255 u54 54) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z602 76),(R Z4580 u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1502,Z5496,Z1502,Z1502⟩,⟨Z2352,Z6675,Z2352,Z2352⟩,⟨(R u127 Z3299 127),Z7571,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4822 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R Z5613 u100 100),Z1786,Z1786⟩,⟨Z2541,(R (R Z6867 u54 54) u118 118),Z2541,Z2541⟩,⟨Z3613,Z7740,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33189 ok33189)
