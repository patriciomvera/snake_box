import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s20737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889885857513496) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 122607895085112) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12987084341976450695248) (lf 3162419)) (node (node (lf 2885804043) (lf 16107044908) (lf 2885804043) (lf 2885804043)) (node (lf 12685058227) (lf 8560136001704948105224) (lf 12685058227) (lf 12685058227)) (lf 1117024664621465800) (lf 3375481)) (node (node (lf 1482905) (lf 109962840096812) (lf 1482905) (lf 1482905)) (node (lf 16980091061) (lf 7305712384087305895972) (lf 16980091061) (lf 16980091061)) (lf 16712130743) (lf 12483584058)) (node (node (lf 270363) (lf 1004379691844468744) (lf 270363) (lf 270363)) (node (lf 999912930287337614) (lf 828760194145517618) (lf 999912930287337614) (lf 999912930287337614)) (lf 8658067577) (lf 5756068777307456864272))) (node (node (node (lf 1204363) (lf 8855446045267516456984) (lf 1204363) (lf 1204363)) (node (lf 1351112876580225060) (lf 122609103093828) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1876163) (lf 3293509)) (node (node (lf 9887652990688889487364) (lf 119858847760436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986675685179542) (lf 6936723446222775697420) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 2072817) (lf 107212047671312)) (node (node (lf 7896026202252887867526) (lf 1135017068938100782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 680003) (lf 846766895268331556) (lf 680003) (lf 680003)) (lf 16712130793) (lf 16913031292)) (node (node (lf 999887088542466190) (lf 122604942295052) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 47834326425623) (lf 846777891189915704) (lf 47834326425623) (lf 47834326425623)) (lf 3187075) (lf 117657408552976))) (node (node (node (lf 1155205) (lf 136349911810076) (lf 1155205) (lf 1155205)) (node (lf 1433745) (lf 14966227024) (lf 1433745) (lf 1433745)) (lf 7852564517) (lf 3424599)) (node (node (lf 13892706443) (lf 123157785346106) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 8560117989505461846028) (lf 1531963) (lf 1531963)) (lf 1974385) (lf 89620398571544)) (node (node (lf 1253513) (lf 9298140900131284402234) (lf 1253513) (lf 1253513)) (node (lf 118211393151111) (lf 6789203551122010554406) (lf 118211393151111) (lf 118211393151111)) (lf 16846315707) (lf 1008913530592428078)) (node (node (lf 1335331) (lf 122606553104420) (lf 1335331) (lf 1335331)) (node (lf 1646745) (lf 103359462277180) (lf 1646745) (lf 1646745)) (lf 3522833) (lf 1117002668415320080))) (node (node (node (lf 13356032135) (lf 1117002669220626460) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 738665110243147784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16040911015) (lf 3178857)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 6272640672762163413028) (lf 1548349) (lf 1548349)) (lf 16846315699) (lf 878297595318222876)) (node (node (lf 8043618171440365453450) (lf 9298167932724164952142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698537163) (lf 828755795293700138) (lf 14698537163) (lf 14698537163)) (lf 1056879) (lf 123158725681248)) (node (node (lf 125356406513826) (lf 122606955561002) (lf 125356406513826) (lf 125356406513826)) (node (lf 68725718605853) (lf 6174687312) (lf 68725718605853) (lf 68725718605853)) (lf 3227941) (lf 9150287705672744402968)))) (node (node (node (node (lf 155655) (lf 7600869289869380583448) (lf 155655) (lf 155655)) (node (lf 58827026571307) (lf 122607895281720) (lf 58827026571307) (lf 58827026571307)) (lf 140752589668512) (lf 3506487)) (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (node (lf 846777897163571364) (lf 74774576070664) (lf 846777897163571364) (lf 846777897163571364)) (lf 1958123) (lf 3187075)) (node (node (lf 1482885) (lf 927840484519739436) (lf 1482885) (lf 1482885)) (node (lf 516151) (lf 801730899799851044) (lf 516151) (lf 516151)) (lf 16577781943) (lf 13825761358)) (node (node (lf 516111) (lf 1004403881100640264) (lf 516111) (lf 516111)) (node (lf 62128917192783) (lf 846774594265645106) (lf 62128917192783) (lf 62128917192783)) (lf 8658034785) (lf 8855121781696298680336))) (node (node (node (lf 1597587) (lf 9298275989428408090648) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 14966030404) (lf 25841409253391) (lf 25841409253391)) (lf 1892547) (lf 3227975)) (node (node (lf 9731940485) (lf 138550545711156) (lf 9731940485) (lf 9731940485)) (node (lf 66524279136309) (lf 6936741460621285212172) (lf 66524279136309) (lf 66524279136309)) (lf 7584211023) (lf 10939924496)) (node (node (lf 1261025489527685128) (lf 1008916279774150708) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 178125514752004) (lf 90165322743844) (lf 178125514752004) (lf 178125514752004)) (lf 141303956185273) (lf 107214866432044)) (node (node (lf 2214797329) (lf 1044957718492545036) (lf 2214797329) (lf 2214797329)) (node (lf 14430036119) (lf 909828284765208632) (lf 14430036119) (lf 14430036119)) (lf 3350935) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 981870486713892892) (lf 2617319431) (lf 2617319431)) (node (lf 16107552912) (lf 14966227036) (lf 16107552912) (lf 16107552912)) (lf 1876133) (lf 3293533)) (node (node (lf 7600842263877932630150) (lf 13826064462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 846753701934104588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1657395039200723024) (lf 109964250251288)) (node (node (lf 3959660571) (lf 1080977173689270350) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 828753596270444582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298289549712696230074) (lf 109964250480692)) (node (node (lf 417827) (lf 1004400584578973734) (lf 417827) (lf 417827)) (node (lf 51133398278219) (lf 103360267681852) (lf 51133398278219) (lf 51133398278219)) (lf 3490073) (lf 9150566924451595370512))) (node (node (node (lf 1188963496369373188) (lf 8855446047466539712540) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482805) (lf 6936723444023752441864) (lf 1482805) (lf 1482805)) (lf 9076870068535266164902) (lf 3342697)) (node (node (lf 1237139) (lf 123159932829786) (lf 1237139) (lf 1237139)) (node (lf 68723570860077) (lf 747687703466000420) (lf 68723570860077) (lf 68723570860077)) (lf 112434676557187077582389300) (lf 109964250284060)) (node (node (lf 10478164982626875817996) (lf 9298167937122211463254) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 846770193803214890) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105595) (lf 1135020368882270286)) (node (node (lf 1368103) (lf 122606955675690) (lf 1368103) (lf 1368103)) (lf 1567320846287716380) (lf 3162407) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 9150395792063801491480) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422562) (lf 1004411581171810364) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 876647) (lf 3391803)) (node (node (lf 11476885643) (lf 123156980039726) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 6936714439023520940044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040943819) (lf 3416479)) (node (node (lf 5838675991) (lf 1135006070465789996) (lf 5838675991) (lf 5838675991)) (node (lf 2105533) (lf 828752495953510436) (lf 2105533) (lf 2105533)) (lf 66528440393833) (lf 14631067738)) (node (node (lf 1319055) (lf 1044957718224109576) (lf 1319055) (lf 1319055)) (node (lf 1513262256791076880) (lf 891810590539431986) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 17249050849) (lf 9150287701274697891856))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 122608834723910) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1925283) (lf 3244363)) (node (node (lf 1171471) (lf 117659958689846) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 8560054939110678544396) (lf 12416639157) (lf 12416639157)) (lf 16175194343) (lf 109964250185744)) (node (node (lf 1261038684137005064) (lf 8855364995867386429492) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1630279) (lf 891802891542118436) (lf 1630279) (lf 1630279)) (lf 8389615707) (lf 136350381572140)) (node (node (lf 10805813393) (lf 1004400584444756004) (lf 10805813393) (lf 10805813393)) (node (lf 1761481) (lf 891813886658396216) (lf 1761481) (lf 1761481)) (lf 3293449) (lf 900818891184701456))) (node (node (node (lf 9597689991) (lf 8043591149838238384156) (lf 9597689991) (lf 9597689991)) (node (lf 63225610018867) (lf 6789032397843495747592) (lf 63225610018867) (lf 63225610018867)) (lf 7047274567) (lf 3440993)) (node (node (lf 44531361882121) (lf 16644636792) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001394393267) (lf 76971988516876) (lf 138001394393267) (lf 138001394393267)) (lf 1974511) (lf 981891931351760920)) (node (node (lf 10537361547) (lf 1117015866312949856) (lf 10537361547) (lf 10537361547)) (node (lf 128106595147913) (lf 846767994779959334) (lf 128106595147913) (lf 128106595147913)) (lf 68727329235005) (lf 109964250497078)) (node (node (lf 1466531) (lf 1004411579695415334) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 103361878392892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522845) (lf 9298239956233342550032))) (node (node (node (lf 684626317392527492) (lf 11677319212) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538661834789) (lf 801715508247674888) (lf 33538661834789) (lf 33538661834789)) (lf 1621361844068098150) (lf 3482023)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810909) (lf 765702101170208804) (lf 68723570810909) (lf 68723570810909)) (lf 13724936103172250566708) (lf 1080971123422527516)) (node (node (lf 10478164998020239958028) (lf 9298239996915272777818) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 44535523106831) (lf 93463857627178) (lf 44535523106831) (lf 44535523106831)) (lf 2056439) (lf 1008926176385433690)) (node (node (lf 10847144907794593103878) (lf 1004403883919212594) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 778331) (lf 3162411) (lf 113259898847256)))) (node (node (node (node (lf 1138823) (lf 8855364980474223640600) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 122608163717180) (lf 33538124898341) (lf 33538124898341)) (lf 106994141370981130044981282) (lf 3547567)) (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (node (lf 135801968418967) (lf 8560027917512914272268) (lf 135801968418967) (lf 135801968418967)) (lf 15772246187) (lf 3383707)) (node (node (lf 14429642899) (lf 138551887888428) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 828752497564123172) (lf 1597507) (lf 1597507)) (lf 70926621122617) (lf 16107462768)) (node (node (lf 1826971) (lf 1004396184787566604) (lf 1826971) (lf 1826971)) (node (lf 12470512451469747699730) (lf 1044932977870307378) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 17248952545) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 1044957722653294666) (lf 11745419407) (lf 11745419407)) (lf 7852597349) (lf 3162451)) (node (node (lf 9731956875) (lf 138550679928886) (lf 9731956875) (lf 9731956875)) (node (lf 12416622745) (lf 828739301813977100) (lf 12416622745) (lf 12416622745)) (lf 16040911055) (lf 1116999919636250640)) (node (node (lf 10805780617) (lf 8855446060660679245876) (lf 10805780617) (lf 10805780617)) (node (lf 127007486189767) (lf 90167738859556) (lf 127007486189767) (lf 127007486189767)) (lf 16980599019) (lf 878301994572759086)) (node (node (lf 1319065) (lf 1004411579561197604) (lf 1319065) (lf 1319065)) (node (lf 1843401) (lf 101162855039032) (lf 1843401) (lf 1843401)) (lf 3326221) (lf 927851484065415184))) (node (node (node (lf 11208351879) (lf 9297996768450533867548) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 6272631650169745866760) (lf 100617462112403) (lf 100617462112403)) (lf 16577798375) (lf 3539297)) (node (node (lf 9731940489) (lf 123159127523406) (lf 9731940489) (lf 9731940489)) (node (lf 1126003273486450858) (lf 76971317526540) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7852679251) (lf 1135014318682636312)) (node (node (lf 14698111123) (lf 8265105228598277226574) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 801734199945347114) (lf 58829979639883) (lf 58829979639883)) (lf 14020102025498824769596) (lf 1135014320964337722)) (node (node (lf 10773348923200854310916) (lf 1044957720237375526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 137453853434010) (lf 127550328799300) (lf 137453853434010) (lf 137453853434010)) (lf 3490079) (lf 6641530511643681980440))) (node (node (node (lf 900803498022609028) (lf 1638444) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325524332597) (lf 8560117987306438590472) (lf 64325524332597) (lf 64325524332597)) (lf 9150666052579048063176) (lf 3277173)) (node (node (lf 1286291) (lf 138554572243056) (lf 1286291) (lf 1286291)) (node (lf 16980091067) (lf 765702104391434276) (lf 16980091067) (lf 16980091067)) (lf 7986667575) (lf 12080930868)) (node (node (lf 10805813389) (lf 9298276029010826690656) (lf 10805813389) (lf 10805813389)) (node (lf 100949364644900102929432590) (lf 6936804531906789441586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023647) (lf 1117015865977405536)) (node (node (lf 127005338427527) (lf 122607492628530) (lf 127005338427527) (lf 127005338427527)) (lf 1827035) (lf 3391789) (lf 136349643374616))))) (node (node (node (node (node (lf 90117) (lf 1134990677302935576) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1004411580903374904) (lf 1400875) (lf 1400875)) (lf 12987084341976450695200) (lf 3227955)) (node (node (lf 5033517067) (lf 16643981356) (lf 5033517067) (lf 5033517067)) (node (lf 12685090997) (lf 74772159954952) (lf 12685090997) (lf 12685090997)) (lf 1117024664621449416) (lf 3424633)) (node (node (lf 12147990661) (lf 1008901980485435436) (lf 12147990661) (lf 12147990661)) (node (lf 16980091037) (lf 7453286336677250744356) (lf 16980091037) (lf 16980091037)) (lf 16577880279) (lf 13087752250)) (node (node (lf 270359) (lf 1004392885984198664) (lf 270359) (lf 270359)) (node (lf 1071978770998050958) (lf 8560118010396182773810) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8658067569) (lf 83572547584016))) (node (node (node (lf 1335435) (lf 9150593950447406153752) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 5369266239) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1876131) (lf 3342661)) (node (node (lf 9887652997285959254020) (lf 123157382692916) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107986125593821334) (lf 747674509326467084) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2072805) (lf 1335363)) (node (node (lf 1253401) (lf 927851486481334324) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 846766896073637924) (lf 1630403) (lf 1630403)) (lf 136905775456441) (lf 107214061027372)) (node (node (lf 2214830105) (lf 1004411577950584844) (lf 2214830105) (lf 2214830105)) (node (lf 12618104422856248672278) (lf 8560136028093227171896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3219847) (lf 119856431841296))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (node (lf 1974447) (lf 127558314950738) (lf 1974447) (lf 1974447)) (lf 6778560549) (lf 3359067)) (node (node (lf 11745222791) (lf 131953878499386) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 828739305035202572) (lf 33539064487979) (lf 33539064487979)) (lf 70926084153425) (lf 107212584615960)) (node (node (lf 1515673) (lf 9298167921729048674362) (lf 1515673) (lf 1515673)) (node (lf 8486466157489772093634) (lf 801732000922091558) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846250203) (lf 1116999921649516590)) (node (node (lf 303139) (lf 1044957720103157796) (lf 303139) (lf 303139)) (node (lf 2039961) (lf 103360267583548) (lf 2039961) (lf 2039961)) (lf 3375385) (lf 1135017066924834832))) (node (node (node (lf 7305658333200028598407) (lf 1135017067730141212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 738665111048454152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577781959) (lf 3211625)) (node (node (lf 5570224147) (lf 131955757547606) (lf 5570224147) (lf 5570224147)) (node (lf 33539064504365) (lf 6567788577942053109796) (lf 33539064504365) (lf 33539064504365)) (lf 137455464243378) (lf 878300893853155356)) (node (node (lf 1286173) (lf 9150666037728258162766) (lf 1286173) (lf 1286173)) (node (lf 15772278987) (lf 8560118005998136262698) (lf 15772278987) (lf 15772278987)) (lf 1007735) (lf 131954818703472)) (node (node (lf 125355399856260) (lf 1004411579963850794) (lf 125355399856260) (lf 125355399856260)) (node (lf 68725987057693) (lf 127550328897616) (lf 68725987057693) (lf 68725987057693)) (lf 3260709) (lf 9297861658262689251352)))) (node (node (node (node (lf 155659) (lf 8043591147639215128600) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1044957721445335096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 843877) (lf 3522871)) (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 6125057699778824273932) (lf 1499191) (lf 1499191)) (lf 2056427) (lf 3219847)) (node (node (lf 810733705035399300) (lf 963869282075574316) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 516143) (lf 8560090981101837107236) (lf 516143) (lf 516143)) (lf 16577650871) (lf 13826023502)) (node (node (lf 86441664369572614215221262) (lf 122604673859592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53331750412305) (lf 97861904138290) (lf 53331750412305) (lf 53331750412305)) (lf 8657969249) (lf 85771570872336))) (node (node (node (lf 7158066364012550996100) (lf 10469343260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 127558314950724) (lf 61026049810471) (lf 61026049810471)) (lf 1892515) (lf 3342663)) (node (node (lf 10537279629) (lf 102266795671606) (lf 10537279629) (lf 10537279629)) (node (lf 66524279136281) (lf 765688907030675468) (lf 66524279136281) (lf 66524279136281)) (lf 7584210991) (lf 13087408144)) (node (node (lf 1261038684137005078) (lf 1080973873812209716) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1459221259480481796) (lf 90166128050212) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712016057) (lf 13423370284)) (node (node (lf 6509830169) (lf 122604942688268) (lf 6509830169) (lf 6509830169)) (node (lf 135804116066455) (lf 101160439021624) (lf 135804116066455) (lf 135804116066455)) (lf 3482023) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 1008892084880769052) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 127558315049064) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 3318163)) (node (node (lf 1187857) (lf 14631370842) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 8560136003903971360780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13577380161132323209296) (lf 927848735823216664)) (node (node (lf 6107144219) (lf 1008926176720978010) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 828753597075750950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2072701) (lf 981891933230809140)) (node (node (lf 1351843) (lf 1004403883113906214) (lf 1351843) (lf 1351843)) (node (lf 51133398278171) (lf 1044938474622943292) (lf 51133398278171) (lf 51133398278171)) (lf 3375389) (lf 9150593946049359642640))) (node (node (node (lf 1188963496839159812) (lf 9150593952646429409308) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 33538930286643) (lf 6936741458422261956616) (lf 33538930286643) (lf 33538930286643)) (lf 1908841) (lf 3285391)) (node (node (lf 1269907) (lf 131956025983066) (lf 1269907) (lf 1269907)) (node (lf 68723570860061) (lf 6567806592340562624548) (lf 68723570860061) (lf 68723570860061)) (lf 13724936103172250681396) (lf 927848736091652124)) (node (node (lf 10478164998020239958042) (lf 8855446081551400173658) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663117) (lf 846770194608521258) (lf 1663117) (lf 1663117)) (lf 2105591) (lf 1008923977362178134)) (node (node (lf 30239724199943) (lf 122606955757610) (lf 30239724199943) (lf 30239724199943)) (lf 1567320846489067548) (lf 3211559) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 9297969744653746339864) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 1004413780195098684) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 942183) (lf 3506491)) (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 738667309266403340) (lf 101717107957927) (lf 101717107957927)) (lf 16040943787) (lf 3506557)) (node (node (lf 5838921751) (lf 963870381587218476) (lf 5838921751) (lf 5838921751)) (node (lf 1515681) (lf 7305739405685070168100) (lf 1515681) (lf 1515681)) (lf 66528440393785) (lf 14631329882)) (node (node (lf 1826977) (lf 122604674252808) (lf 1826977) (lf 1826977)) (node (lf 1513271052884099088) (lf 909824989048946738) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2105597) (lf 9664036880))) (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 1044957722384859206) (lf 11745452199) (lf 11745452199)) (lf 1990851) (lf 3359055)) (node (node (lf 3154255887) (lf 123157516910646) (lf 3154255887) (lf 3154255887)) (node (lf 101717107974297) (lf 6789203536828359393292) (lf 101717107974297) (lf 101717107974297)) (lf 16175194319) (lf 927848735286345744)) (node (node (lf 10268893321) (lf 9298086853637220974644) (lf 10268893321) (lf 10268893321)) (node (lf 12027736546106338197510) (lf 90166128148516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8389615675) (lf 136352529055788)) (node (node (lf 1319069) (lf 1004403882979688484) (lf 1319069) (lf 1319069)) (node (lf 2040023) (lf 891813889074315320) (lf 2040023) (lf 2040023)) (lf 3326217) (lf 7600869285471334072336))) (node (node (node (lf 10134560903) (lf 8264952078723155656732) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 6936606350433440595976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7047274535) (lf 3473761)) (node (node (lf 10035389081661512728588) (lf 16913072252) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 103916399583387) (lf 1044912086343778316) (lf 103916399583387) (lf 103916399583387)) (lf 1974505) (lf 1008913529116033048)) (node (node (lf 12550643867) (lf 1135030264822464608) (lf 12550643867) (lf 12550643867)) (node (lf 15638012041) (lf 846767997195878438) (lf 15638012041) (lf 15638012041)) (lf 14020102025499227619388) (lf 1008913531129298998)) (node (node (lf 55528894341157) (lf 1004413778718703654) (lf 55528894341157) (lf 55528894341157)) (node (lf 138003407790235) (lf 111056043720772) (lf 138003407790235) (lf 138003407790235)) (lf 3359007) (lf 9298275985030361579536))) (node (node (node (lf 900799099506311300) (lf 12080021548) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299827) (lf 828737102790721544) (lf 64325524299827) (lf 64325524299827)) (lf 1621361844068098148) (lf 3506545)) (node (node (lf 10537345171) (lf 136354475212896) (lf 10537345171) (lf 10537345171)) (node (lf 68723570745373) (lf 765702101975515172) (lf 68723570745373) (lf 68723570745373)) (lf 8121147495) (lf 1135014318951071772)) (node (node (lf 10537361549) (lf 9298276025712291807322) (lf 10537361549) (lf 10537361549)) (node (lf 61028197556295) (lf 93464663031850) (lf 61028197556295) (lf 61028197556295)) (lf 2056431) (lf 1117012567442522202)) (node (node (lf 10847144912192639614982) (lf 1004406082942500914) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 778327) (lf 3195179) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 8265123213309972791320) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1044957721713770556) (lf 24741897609229) (lf 24741897609229)) (lf 1892581) (lf 3178821)) (node (node (lf 24740957888523) (lf 102266661453876) (lf 24740957888523) (lf 24740957888523)) (node (lf 828762948696850582) (lf 738667312487628812) (lf 828762948696850582) (lf 828762948696850582)) (lf 1974507) (lf 3441023)) (node (node (lf 12282159239) (lf 1008919572671741996) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 8560118002699601379364) (lf 565315) (lf 565315)) (lf 66528306077753) (lf 16644333688)) (node (node (lf 1237135) (lf 1004400582834143244) (lf 1237135) (lf 1237135)) (node (lf 12470512453668770955282) (lf 846777889579302968) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105585) (lf 102264245534736))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 122609103437898) (lf 16040452263) (lf 16040452263)) (lf 7047258181) (lf 3293523)) (node (node (lf 9731956871) (lf 13423296570) (lf 9731956871) (lf 9731956871)) (node (lf 16711622837) (lf 7305739392490930634764) (lf 16711622837) (lf 16711622837)) (lf 16040911023) (lf 1135014318145765392)) (node (node (lf 12416458905) (lf 8265105215404137693238) (lf 12416458905) (lf 12416458905)) (node (lf 113812943986823) (lf 1044925281288912932) (lf 113812943986823) (lf 113812943986823)) (lf 16980599003) (lf 878304193596047406)) (node (node (lf 1319057) (lf 1004413778584485924) (lf 1319057) (lf 1319057)) (node (lf 2040033) (lf 1044936275599786040) (lf 2040033) (lf 2040033)) (lf 3375377) (lf 981894679593959440))) (node (node (node (lf 13355835527) (lf 981894680399265820) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 6567779555349635563528) (lf 133602945179827) (lf 133602945179827)) (lf 15638257863) (lf 3162467)) (node (node (lf 10805715085) (lf 131955220676686) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486450842) (lf 76971988615180) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7852679219) (lf 10940022812)) (node (node (lf 12550627467) (lf 9150566958536455831630) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 6936804527508742930474) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980598973) (lf 113263121031246)) (node (node (lf 10773348927598900822020) (lf 122606687518758) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1126021967331803290) (lf 7785283652) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522847) (lf 8043483061248158040088))) (node (node (node (lf 1138699) (lf 13825065004) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 846751501300236296) (lf 64325255864357) (lf 64325255864357)) (lf 1117024664621465828) (lf 3309941)) (node (node (lf 1482899) (lf 138555109113976) (lf 1482899) (lf 1482899)) (node (lf 139100906021045) (lf 6789203550022498926628) (lf 139100906021045) (lf 139100906021045)) (lf 16712130803) (lf 13087703092)) (node (node (lf 12684894365) (lf 9298276037806919712880) (lf 12684894365) (lf 12684894365)) (node (lf 131405532717255) (lf 7305739413381651562546) (lf 131405532717255) (lf 131405532717255)) (lf 1958111) (lf 1135030264486920288)) (node (node (lf 819750800901554310) (lf 1044957721042681906) (lf 819750800901554310) (lf 819750800901554310)) (lf 1827031) (lf 3506477) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 6862999526919656341528) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 122607895183416) (lf 32438747504683) (lf 32438747504683)) (lf 106390194929471084095471648) (lf 3359031)) (node (node (lf 9597722763) (lf 16912449580) (lf 9597722763) (lf 9597722763)) (node (lf 12416622757) (lf 74772965261320) (lf 12416622757) (lf 12416622757)) (lf 1925227) (lf 3449251)) (node (node (lf 1286277) (lf 1135002771930857516) (lf 1286277) (lf 1286277)) (node (lf 1135011022429913244) (lf 801730898994544676) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16577880247) (lf 1638563)) (node (node (lf 221207) (lf 1004393985495842824) (lf 221207) (lf 221207)) (node (lf 1071978770998018190) (lf 828760195756130354) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8658067553) (lf 7600743184681767469072))) (node (node (node (lf 1597579) (lf 9298167903037351002136) (lf 1597579) (lf 1597579)) (node (lf 1351112876580225036) (lf 14965932100) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 1925351) (lf 3162439)) (node (node (lf 9731940491) (lf 131953475846196) (lf 9731940491) (lf 9731940491)) (node (lf 1515577) (lf 6567806579146423091212) (lf 1515577) (lf 1515577)) (lf 138554573144292) (lf 878285499884830736)) (node (node (lf 31338296188937) (lf 963880283500363828) (lf 31338296188937) (lf 31338296188937)) (node (lf 1663171) (lf 8560136017098110894116) (lf 1663171) (lf 1663171)) (lf 16712130745) (lf 107214463729708)) (node (node (lf 2214830097) (lf 122604942409740) (lf 2214830097) (lf 2214830097)) (node (lf 12618104422856248573974) (lf 846777892800528440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293443) (lf 123154966773776))) (node (node (node (lf 1351813) (lf 783712100156801052) (lf 1351813) (lf 1351813)) (node (lf 16174669969) (lf 14966227026) (lf 16174669969) (lf 16174669969)) (lf 1908965) (lf 3490139)) (node (node (lf 13892706439) (lf 136351925076026) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232299) (lf 846753700323491852) (lf 67624059232299) (lf 67624059232299)) (lf 1657395039200723048) (lf 878300893584719896)) (node (node (lf 12416393353) (lf 963883583377424462) (lf 12416393353) (lf 12416393353)) (node (lf 7896134315035445444742) (lf 6936804525309719674918) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846250171) (lf 1135014320159031342)) (node (node (lf 319523) (lf 122606553301028) (lf 319523) (lf 319523)) (node (lf 1117015867253129368) (lf 103361878196284) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3408153) (lf 9150512881256066826256))) (node (node (node (lf 1122313) (lf 8855419025868775440412) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 738665111853760520) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 16577781927) (lf 3260777)) (node (node (lf 5570256915) (lf 136353804124246) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860085) (lf 6789149506826970382372) (lf 68723570860085) (lf 68723570860085)) (lf 68727597867061) (lf 878301993364799516)) (node (node (lf 51131384569869) (lf 9298239990318203011150) (lf 51131384569869) (lf 51131384569869)) (node (lf 13893197963) (lf 828755797709619242) (lf 13893197963) (lf 13893197963)) (lf 1007727) (lf 963883583041880142)) (node (node (lf 1026919682161262724) (lf 1004413778987139114) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1567320846489067610) (lf 7785381968) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3309861) (lf 10200907800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952076524132401176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 122607895478328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 876645) (lf 3277113)) (node (node (lf 11476787339) (lf 13423198254) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 6567779557548658819084) (lf 31339772796967) (lf 31339772796967)) (lf 1925323) (lf 3375485)) (node (node (lf 1237015) (lf 1008905279020367916) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 801730901410463780) (lf 1548473) (lf 1548473)) (lf 9150697582724241866934) (lf 14362632278)) (node (node (lf 1319067) (lf 1004411577682149384) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 97862709444658) (lf 62127843434513) (lf 62127843434513)) (lf 17249050873) (lf 702640709660016656))) (node (node (node (lf 1089541) (lf 95667980976156) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852390) (lf 14966227012) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1990891) (lf 3162443)) (node (node (lf 10537246853) (lf 13423263798) (lf 10537246853) (lf 10537246853)) (node (lf 66524279119897) (lf 765688907835981836) (lf 66524279119897) (lf 66524279119897)) (lf 7449731119) (lf 107212047745040)) (node (node (lf 1261038683667218440) (lf 1135017069340753972) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1459221259480481796) (lf 1044925280483311652) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1153058410315186360) (lf 117660831105068)) (node (node (lf 6509830161) (lf 1004393987374891044) (lf 6509830161) (lf 6509830161)) (node (lf 1108007568553853078) (lf 101161244327992) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178761) (lf 927820693310373904))) (node (node (node (lf 4764852231) (lf 1134992876326191132) (lf 4764852231) (lf 4764852231)) (node (lf 32439284441139) (lf 6051162634893771505672) (lf 32439284441139) (lf 32439284441139)) (lf 7449944167) (lf 3375457)) (node (node (lf 9346855575561) (lf 15034024032) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648939) (lf 846753703544717324) (lf 103916399648939) (lf 103916399648939)) (lf 1657395039200673872) (lf 963859940656201752)) (node (node (lf 6107389979) (lf 1135026966287581274) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 828753598686363686) (lf 15638012103) (lf 15638012103)) (lf 68727732084829) (lf 1008913530995081268)) (node (node (lf 1368227) (lf 1004406082137194534) (lf 1368227) (lf 1368227)) (node (lf 50033349713947) (lf 103361878294588) (lf 50033349713947) (lf 50033349713947)) (lf 3391773) (lf 9298167898639304491024))) (node (node (node (lf 110510650499207) (lf 9298239962830412316700) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638579237) (lf 765686708812726280) (lf 31339638579237) (lf 31339638579237)) (lf 1621357445551800420) (lf 3375473)) (node (node (lf 1466515) (lf 136354072559706) (lf 1466515) (lf 1466515)) (node (lf 33538661785629) (lf 6789167521225479897124) (lf 33538661785629) (lf 33538661785629)) (lf 13724918087124272316468) (lf 981891931620196380)) (node (node (lf 85837127663781805736280076) (lf 9150593986731289870426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1654924) (lf 8560136020396645777450) (lf 1654924) (lf 1654924)) (lf 2105583) (lf 1080981571400237142)) (node (node (lf 56628540203047) (lf 1044957720505810986) (lf 56628540203047) (lf 56628540203047)) (lf 1826911) (lf 3309863) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 900819991233216536) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 122608163618876) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 843843) (lf 3522875)) (node (node (lf 13624500363) (lf 136351119769646) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 738667310071709708) (lf 101717107957911) (lf 101717107957911)) (lf 16846250187) (lf 3539325)) (node (node (lf 12282175639) (lf 109963645501484) (lf 12282175639) (lf 12282175639)) (node (lf 2105529) (lf 7453313358275015016484) (lf 2105529) (lf 2105529)) (lf 66528440295481) (lf 15033720928)) (node (node (lf 1269911) (lf 1004392886252634124) (lf 1269911) (lf 1269911)) (node (lf 50033618214931) (lf 97862709542962) (lf 50033618214931) (lf 50033618214931)) (lf 17249018097) (lf 95667175669776))) (node (node (node (lf 2483134469) (lf 13423050780) (lf 2483134469) (lf 2483134469)) (node (lf 11745452175) (lf 122608835002438) (lf 11745452175) (lf 11745452175)) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 5301739535) (lf 131953610063926) (lf 5301739535) (lf 5301739535)) (node (lf 12416639129) (lf 6936777489418304241676) (lf 12416639129) (lf 12416639129)) (lf 16040943823) (lf 963877532305375248)) (node (node (lf 12416393367) (lf 8265123228703135580212) (lf 12416393367) (lf 12416393367)) (node (lf 12027736550504384708614) (lf 1044925280483409956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8255135803) (lf 138551552344108)) (node (node (lf 15100813469) (lf 1004406082002976804) (lf 15100813469) (lf 15100813469)) (node (lf 1761433) (lf 8560199078488010473528) (lf 1761433) (lf 1761433)) (lf 3244301) (lf 8264952072126085890064))) (node (node (node (lf 11208302727) (lf 8855247889082935050268) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 630578719186059272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6912794663) (lf 3490145)) (node (node (lf 9731956877) (lf 117661569302606) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393259) (lf 76973599129612) (lf 138001394393259) (lf 138001394393259)) (lf 2105585) (lf 1080971123154092056)) (node (node (lf 14698127515) (lf 1117024662405972080) (lf 14698127515) (lf 14698127515)) (node (lf 127556839325832) (lf 6789203553321033809962) (lf 127556839325832) (lf 127556839325832)) (lf 114852675792889672658288700) (lf 109964250529850)) (node (node (lf 10773132750418740527108) (lf 122606687240230) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 137453853434058) (lf 5503582276) (lf 137453853434058) (lf 137453853434058)) (lf 3408159) (lf 85772107743256))) (node (node (node (lf 900803497552822404) (lf 12214255660) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412517) (lf 828737103596027912) (lf 64324987412517) (lf 64324987412517)) (lf 136904835915977) (lf 3539313)) (node (node (lf 1253523) (lf 138553498501216) (lf 1253523) (lf 1253523)) (node (lf 12685107381) (lf 765702102780821540) (lf 12685107381) (lf 12685107381)) (lf 8121147479) (lf 1335340)) (node (node (lf 12684861595) (lf 9150666047623862812768) (lf 12684861595) (lf 12684861595)) (node (lf 43435743043599) (lf 1044928579018293290) (lf 43435743043599) (lf 43435743043599)) (lf 2056415) (lf 1135026965952036954)) (node (node (lf 88859811120685952352403462) (lf 122607492431922) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 778319) (lf 3244331) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 9150566928849641881624) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 122608163913788) (lf 33538124898317) (lf 33538124898317)) (lf 1925349) (lf 3195205)) (node (node (lf 24740957921293) (lf 13423247412) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685277862) (lf 6272640659568023879692) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2072811) (lf 3506559)) (node (node (lf 14429642887) (lf 1135026961187029036) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 828752499174735908) (lf 581699) (lf 581699)) (lf 13872528070710259515448) (lf 16644595832)) (node (node (lf 1826967) (lf 1004403881369075724) (lf 1826967) (lf 1826967)) (node (lf 1761367) (lf 7453331383668640809016) (lf 1761367) (lf 1761367)) (lf 2105569) (lf 13422952464))) (node (node (node (lf 1122437) (lf 123155772080156) (lf 1122437) (lf 1122437)) (node (lf 131403384971407) (lf 14966030416) (lf 131403384971407) (lf 131403384971407)) (lf 7047258149) (lf 3359063)) (node (node (lf 13892722831) (lf 113262180548666) (lf 13892722831) (lf 13892722831)) (node (lf 16711622809) (lf 7453313345080875483148) (lf 16711622809) (lf 16711622809)) (lf 16040714415) (lf 878287699444989976)) (node (node (lf 1319065) (lf 981894682412531770) (lf 1319065) (lf 1319065)) (node (lf 127007083520135) (lf 6789167522324991524902) (lf 127007083520135) (lf 127007083520135)) (lf 16980598971) (lf 109964250431534)) (node (node (lf 15100813457) (lf 122606553006116) (lf 15100813457) (lf 15100813457)) (node (lf 1843353) (lf 101162855137336) (lf 1843353) (lf 1843353)) (lf 3408145) (lf 1008916277358231568))) (node (node (node (lf 11208417415) (lf 1008916278163537948) (lf 11208417415) (lf 11208417415)) (node (lf 133603213615283) (lf 6789140484234552836104) (lf 133603213615283) (lf 133603213615283)) (lf 15638257831) (lf 3309923)) (node (node (lf 10805715081) (lf 136353267253326) (lf 10805715081) (lf 10805715081)) (node (lf 1126003273486385306) (lf 1044912086343876620) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7718199347) (lf 13087506460)) (node (node (lf 14698111115) (lf 9298140911126400680014) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 828755794488393770) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17249050813) (lf 117661167542358)) (node (node (lf 88255274414894044026257412) (lf 1004403883382341674) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68725987057755) (lf 7785381956) (lf 68725987057755) (lf 68725987057755)) (lf 3178789) (lf 8264843990133075312664))) (node (node (node (lf 2885787659) (lf 14362001452) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299813) (lf 846751502105542664) (lf 64325524299813) (lf 64325524299813)) (lf 1080992019110461640) (lf 3342709)) (node (node (lf 1286297) (lf 819750793317302316) (lf 1286297) (lf 1286297)) (node (lf 139100906021021) (lf 6936777502612443775012) (lf 139100906021021) (lf 139100906021021)) (lf 16712130791) (lf 12215148598)) (node (node (lf 12684861581) (lf 122606687084582) (lf 12684861581) (lf 12684861581)) (node (lf 113813078204559) (lf 7453313365971596410930) (lf 113813078204559) (lf 113813078204559)) (lf 1153058960071049438) (lf 1135039060579942512)) (node (node (lf 1035927981531652258) (lf 122607492825138) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1827023) (lf 3359023) (lf 810731499300421656))))) (node (node (node (node (node (lf 286725) (lf 900818891721572376) (lf 286725) (lf 286725)) (node (lf 25841543503883) (lf 122607895199800) (lf 25841543503883) (lf 25841543503883)) (lf 12987084341976450596896) (lf 3424567)) (node (node (lf 10403029131) (lf 98967723868206) (lf 10403029131) (lf 10403029131)) (node (lf 12685058213) (lf 74772965359624) (lf 12685058213) (lf 12685058213)) (lf 7181262891) (lf 3506553)) (node (node (lf 1482909) (lf 109963242799148) (lf 1482909) (lf 1482909)) (node (lf 516155) (lf 801730899128762404) (lf 516155) (lf 516155)) (lf 16577781975) (lf 1638595)) (node (node (lf 221199) (lf 1004396184519131144) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 846774591849726002) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8658034801) (lf 8264825971336519286800))) (node (node (node (lf 1335443) (lf 9298239960631389061144) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 14965948484) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3211591)) (node (node (lf 10537246859) (lf 136351522422836) (lf 10537246859) (lf 10537246859)) (node (lf 31339772813337) (lf 6789167508031340363788) (lf 31339772813337) (lf 31339772813337)) (lf 1957999) (lf 878287698908119056)) (node (node (lf 10330428900450345598984) (lf 981894682009878580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 178127595151426) (lf 846766897684250660) (lf 178127595151426) (lf 178127595151426)) (lf 17249018089) (lf 107214597963820)) (node (node (lf 6509830173) (lf 122604942491660) (lf 6509830173) (lf 6509830173)) (node (lf 16577650887) (lf 891813885987291192) (lf 16577650887) (lf 16577650887)) (lf 3326211) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 109961632120860) (lf 1105927) (lf 1105927)) (node (lf 1974417) (lf 127558314950748) (lf 1974417) (lf 1974417)) (lf 15638241445) (lf 3277149)) (node (node (lf 13892968591) (lf 138550948364346) (lf 13892968591) (lf 13892968591)) (node (lf 94902964506261946789871642) (lf 846753701128798220) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1657386792662138960) (lf 878304192119652376)) (node (node (lf 1269787) (lf 1008919579651211342) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 828753595465138214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846119099) (lf 878304193998700596)) (node (node (lf 352291) (lf 1004396186532397094) (lf 352291) (lf 352291)) (node (lf 1794139) (lf 909830484996472892) (lf 1794139) (lf 1794139)) (lf 3424537) (lf 9298086833846011674640))) (node (node (node (lf 1188959098322862084) (lf 9150566931048665137180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929061901273685835922) (lf 6789149491433807593480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15503777959) (lf 3309929)) (node (node (lf 5570453523) (lf 138552827412566) (lf 5570453523) (lf 5570453523)) (node (lf 33539064438813) (lf 6936723459416915230756) (lf 33539064438813) (lf 33539064438813)) (lf 13724936103172250681444) (lf 878304192388087836)) (node (node (lf 10478020867438799962124) (lf 9298140915524447191126) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14698504331) (lf 846770192997908522) (lf 14698504331) (lf 14698504331)) (lf 115457138689183988937637950) (lf 1008919579315667022)) (node (node (lf 1026919682161262724) (lf 122606955659306) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1567305453124927516) (lf 3326245) (lf 95667712540696)))) (node (node (node (node (lf 1106053) (lf 8855247886883911794712) (lf 1106053) (lf 1106053)) (node (lf 837765199679471754) (lf 122608163520572) (lf 837765199679471754) (lf 837765199679471754)) (lf 942181) (lf 3359035)) (node (node (lf 13624270987) (lf 113261375242286) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 6789140486433576091660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925291) (lf 3391869)) (node (node (lf 3691192343) (lf 1080962874132037676) (lf 3691192343) (lf 3691192343)) (node (lf 1548449) (lf 6936804524210208047140) (lf 1548449) (lf 1548449)) (lf 2039929) (lf 14362894422)) (node (node (lf 1319063) (lf 122604674056200) (lf 1319063) (lf 1319063)) (node (lf 62128917192721) (lf 97864320057394) (lf 62128917192721) (lf 62128917192721)) (lf 17249050865) (lf 900805697044971536))) (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1004413780866187334) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925315) (lf 3195211)) (node (node (lf 702640716170477700) (lf 113261912113206) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11511308765289750364184) (lf 765688908641288204) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 16175194347) (lf 878300893047848976)) (node (node (lf 10330428900450345598984) (lf 8265069185507607035956) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221259480481796) (lf 90167738662948) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2056315) (lf 131954482479148)) (node (node (lf 10805813401) (lf 1004396186398179364) (lf 10805813401) (lf 10805813401)) (node (lf 1843415) (lf 1044936275599589432) (lf 1843415) (lf 1843415)) (lf 3211529) (lf 900815592649768976))) (node (node (node (lf 4765048839) (lf 900815593455075356) (lf 4765048839) (lf 4765048839)) (node (lf 30240126951443) (lf 6272523563778688778248) (lf 30240126951443) (lf 30240126951443)) (lf 7986815079) (lf 3408225)) (node (node (lf 44531361898509) (lf 16107765872) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916399648923) (lf 76971183210508) (lf 103916399648923) (lf 103916399648923)) (lf 16175194345) (lf 963877532842246168)) (node (node (lf 10537361555) (lf 1080987069293920352) (lf 10537361555) (lf 10537361555)) (node (lf 13490512009) (lf 846767993974652966) (lf 13490512009) (lf 13490512009)) (lf 70926889558109) (lf 1080971125033140276)) (node (node (lf 1400995) (lf 122606687125542) (lf 1400995) (lf 1400995)) (node (lf 67626072629275) (lf 103360267698236) (lf 67626072629275) (lf 67626072629275)) (lf 3490077) (lf 9150666003643397701648))) (node (node (node (lf 110510650499205) (lf 9298275991627431346204) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864371) (lf 801715506637062152) (lf 64325255864371) (lf 64325255864371)) (lf 1621361843598311524) (lf 3457393)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 6936741473815424745508) (lf 68723570810925) (lf 68723570810925)) (lf 13724936101522781798452) (lf 1008913529384468508)) (node (node (lf 10478164998020038606860) (lf 9298167939321234718810) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535523139655) (lf 846770196219133994) (lf 44535523139655) (lf 44535523139655)) (lf 2105567) (lf 1135024766928781398)) (node (node (lf 10847144912193109418018) (lf 122606955954218) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 794719) (lf 3326247) (lf 13423018008)))) (node (node (node (node (lf 1597573) (lf 8265069170114444247064) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 122608163635260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 942147) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 138550143057966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 738667310877016076) (lf 101717107859607) (lf 101717107859607)) (lf 16846250155) (lf 3359103)) (node (node (lf 12282159251) (lf 136352864600108) (lf 12282159251) (lf 12282159251)) (node (lf 140750106329248) (lf 828752496758816804) (lf 140750106329248) (lf 140750106329248)) (lf 70926621122665) (lf 15033983072)) (node (node (lf 1269903) (lf 1004393985764278284) (lf 1269903) (lf 1269903)) (node (lf 12470512453668972421186) (lf 97864320155698) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105593) (lf 98965710602256))) (node (node (node (lf 4630618117) (lf 113260167282716) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 122609103241290) (lf 16040452267) (lf 16040452267)) (lf 1876069) (lf 3244369)) (node (node (lf 5301985295) (lf 136351656640566) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 801717707270930444) (lf 16711622839) (lf 16711622839)) (lf 16040943791) (lf 1008913528579162128)) (node (node (lf 1253527) (lf 9298140896832749518900) (lf 1253527) (lf 1253527)) (node (lf 118211393167559) (lf 90167738761252) (lf 118211393167559) (lf 118211393167559)) (lf 16980599027) (lf 878300895061114926)) (node (node (lf 10805780625) (lf 122606552907812) (lf 10805780625) (lf 10805780625)) (node (lf 16711950551) (lf 1044936275599687736) (lf 16711950551) (lf 16711950551)) (lf 3293453) (lf 8855247882485865283600))) (node (node (node (lf 13355786375) (lf 900822190524940316) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 630578719991365640) (lf 102816619602099) (lf 102816619602099)) (lf 16040927463) (lf 3514795)) (node (node (lf 9731956873) (lf 119860592590926) (lf 9731956873) (lf 9731956873)) (node (lf 846779546229620890) (lf 891789697402585100) (lf 846779546229620890) (lf 846779546229620890)) (lf 1990771) (lf 1116999920173121560)) (node (node (lf 12550627475) (lf 1135043458961997944) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 6936777505910978658346) (lf 1663051) (lf 1663051)) (lf 14020102025499227422780) (lf 963877535123947578)) (node (node (lf 10773348927599370608674) (lf 122606687322150) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 122060489179290) (lf 6174670916) (lf 122060489179290) (lf 122060489179290)) (lf 3440927) (lf 702645107706527768))) (node (node (node (lf 900803498022609030) (lf 12482723884) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538930286629) (lf 828737104401334280) (lf 33538930286629) (lf 33538930286629)) (lf 136905372803273) (lf 3178869)) (node (node (lf 12147990675) (lf 136355548954736) (lf 12147990675) (lf 12147990675)) (node (lf 12685107357) (lf 8560054952304818077732) (lf 12685107357) (lf 12685107357)) (lf 8121147447) (lf 11678277678)) (node (node (lf 103914386186381) (lf 9298240000213807661152) (lf 103914386186381) (lf 103914386186381)) (node (lf 100949364644900102929465358) (lf 93466273644586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023663) (lf 1080987068958376032)) (node (node (lf 127005875364007) (lf 1004411580500721714) (lf 127005875364007) (lf 127005875364007)) (lf 1843423) (lf 3326251) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 9298140881439586730008) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 122608834625604) (lf 33538124849165) (lf 33538124849165)) (lf 1990885) (lf 3260741)) (node (node (lf 9887580933094851559428) (lf 113261777895476) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1107986675685277846) (lf 6789149493632830849036) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1974501) (lf 3539327)) (node (node (lf 14429905047) (lf 1008916279371497518) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 846766894463025188) (lf 614467) (lf 614467)) (lf 13872528070710259417144) (lf 16912769148)) (node (node (lf 1826959) (lf 1004406080392364044) (lf 1826959) (lf 1826959)) (node (lf 65426781003847) (lf 846777890384609336) (lf 65426781003847) (lf 65426781003847)) (lf 3162371) (lf 113259361976336))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (node (lf 1071952929991475342) (lf 127558314950736) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7852564549) (lf 3408215)) (node (node (lf 11745222795) (lf 119859250413626) (lf 11745222795) (lf 11745222795)) (node (lf 1116994424628740248) (lf 828739302619283468) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 8855513644349823500462) (lf 10939990040)) (node (node (lf 12416393353) (lf 1135017069743407162) (lf 12416393353) (lf 12416393353)) (node (lf 127008023109831) (lf 6936741474914936373286) (lf 127008023109831) (lf 127008023109831)) (lf 16846315739) (lf 963877534318641198)) (node (node (lf 1843361) (lf 122606553022500) (lf 1843361) (lf 1843361)) (node (lf 2040009) (lf 1044936276405190712) (lf 2040009) (lf 2040009)) (lf 3457297) (lf 1080973871396290576))) (node (node (node (lf 13355901063) (lf 1080973872201596956) (lf 13355901063) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 6936714436824497684488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040911047) (lf 3342691)) (node (node (lf 720655664502898824) (lf 138552290541646) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126002723126591642) (lf 76973599227916) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16577880243) (lf 107212853051420)) (node (node (lf 14698373275) (lf 9150593980134220103758) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 7305739408983605051434) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 140754468946108) (lf 119860190797914)) (node (node (lf 98967120789636) (lf 1004406082405629994) (lf 98967120789636) (lf 98967120789636)) (node (lf 53332555816989) (lf 127551134302276) (lf 53332555816989) (lf 53332555816989)) (lf 3195173) (lf 8855139800492854706200))) (node (node (node (lf 5033271307) (lf 15033172012) (lf 5033271307) (lf 5033271307)) (node (lf 12416622771) (lf 846751502910849032) (lf 12416622771) (lf 12416622771)) (lf 1117020816129425608) (lf 3252619)) (node (node (lf 1253509) (lf 837765192095219756) (lf 1253509) (lf 1253509)) (node (lf 12685058205) (lf 801730898189238308) (lf 12685058205) (lf 12685058205)) (lf 16712130775) (lf 13087719478)) (node (node (lf 846764701413228684) (lf 127558314950719) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1071978770998051014) (lf 828760193340211250) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105473) (lf 1135043458626453624)) (node (node (lf 1035923583015338118) (lf 1004406083345154104) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1843297) (lf 3408175) (lf 837753097467297816))))))
set_option maxRecDepth 524288 in
private def p20737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e4610467187ee30fa32bc1cd18890cae18d832a8c97121c61a464587e2309a317c1c3183918662c6855e880b073c31741d583860752117c30b045d08360e3820c8417071c105435d87de101219ac31d06690a46184829083e707140f941ef838a07ba0f8c1c503e107d60e281f484630c2c1184255863e0d72116c30b0459076e0e181da83af070c0eb41dd838607720e4c1c904a90e66190839886670c74199439786420e5a1e8c3f107a10dde1fa83768baf18642eb46158c321852305c6190c15170630c85c08317195c0c545cf8cae173a30bc6570c89172632b85c8801b185c00645e78c2e179a2dcc6170b7116ce30b85b28b4b192c2d246498c9619222dbc64b0b6d18ee325863a8cdf19c433746358ce218d2320c6850c8119e6348868e8c231a4430845f98d2217e232dc6990cb5169e34c85a68c871a64321463d8d3218f2319c6990c65183e34c860e8cd719ac33c46478cd6191a306c66b0c1918de33f86368c6319fc31845b58cfe16d220cc6890831167e344859e8c731a2431c45678d3e159a32fc69d0acd197634d85668cb71a5c2b344198cb610622edc65f0831176632e8418831717640c545d78bb6062a2e9c5d70315169e2e9818a801b169c00645a58b4a00322cfc59f00190b1e18382c685930c1c16442cb860e0b2a1d1c3f307450e961f983a486f30fd41bc435b863e0d6a1afc31f06bd0e6e190839a88070fbc201440187de1002631c1cf18f530161fc8c0498a307346314c49857231420efc1cb03bd30e60d68c3883f3121c62440c3818607e2601c1cb1805306e18e8c1a97ff01145ff41e1839607821c3c3fd070d083e0e7820e8427073c1094211839e08421eac3f907a90da6192836897d707445f5438187fa0e021bfc3fd06fd0e161fe83848403073410041fd839a07f210ac1cf0429097e0e8825e84c7074413141fb839a07ea1a4c32306910eb61fd83ac84cf0744133426183a20982132c1d104c9085e0e7821686970c8c1a5434786460d1a1a1c32306850d16191834487b30fe41ec43d787f20f5a1edc3f907b510261fb840898f30c8c63c4c898892308a3e9c1cf0fa5321e01e8c65021532160958c838ca2171e34285c683ff119c0ff45d58baa062a303c6850c0d32062768c7f865e31f6310867a98f708d4046821298f30184233834a98ef074429e853704cd02fe06180bf005531d6214801f185131ce08a829e88ff111423f4c71834e19640b585d18c321742258c53d05b1101e1f78406895f12c4257843498df045414d4c6d8ca21a0e342868298d7015401e807098d3010403c45f78c2e17da633c017003e01c2632c01b00e1318e02a820098c31194230857c84a707241294c5f8a7a0b6a610c58f184131762c9831698b711245fb4c5988a2012c237806918af199c2d8c64b0b61315601e8c53828201d2628c1b906020c5a627c53d05b931360a9817e8fa7126404a82148f9316042728554897710ec23744b7897612dc21a432d88760cb23c8c7c90f220f843e94c4b808a042a624c1c701060832310c64b0c41077e02181de988f1094213854897df119c5f74c45888a11746154c438ae615c40fb82a31883066c11f41f98ae607e411f459d8b3a06fc18b4c3f8b3a10222d5c4ab0b5530f6255830b016608ba61dc4ab099130e61f7858b071e101261bcc2b0b1a15f2294c32307fa0fec1a545238a4614a42be4c358106082a300c6890c0107960e58285008a0792619c0bd01bd0a3e184828e8b5f16bc30e432b80660caa0ffc1cd00c208ec0ff45fd8d3217f2618c3ef080a30be0b48c2d8c9e173634885cc985714e429b8434985307340ff4bef839a2fba613c14b07a10e0e1fe80c70705195632b8654984b111c611c04317ed15162a28c21895e15f260fc3f90a8e15f260ec43d03b5306e22a804f066930665668c1780ce1a2e2ef85af8d1616ba60ac12300d1304e30d832c982314f42be4c0f800e186a193c31b064d0cbe18d832e981b02bc0b981790341302e285811f053d076601b81c70436110c0ec4139827204cc0d04c09834e062c20185d30d321932603c11109ea04bc28f85c90cae1a1a340c35300ed181630286990d01301629d83d89807111c0f04079811202ba03bc079001e01da600c5210a4e15f2317c0890466084a316c10b004203a406d80ae81d303ac07481a08003114c000846f0bd318bc2f441e3839600b422481e2870712f41c145ef87fa0e0a2d4c5a90bdd18962b384cb0d2e1a6433645a18d1218b2003c5a10c490006003800108a607c2317c6890cc117c634485f08c4f189c317466388de168e2d186628c4f168c3134bff83960a140ef4bfd888e2fda2f9c1cb03bd17ae2f5868b0be52fee5888283163d2fe60a1810a97ef072c0f146038d1217a22fac6030cfe17d20f3c1cb03cd2fd6229846e97e7194c2dfc6710b7d046608c811d00552fc608d811700552fbe0308200831306240c385330596155c5f6c60f0d321a322d5c6530b5619bc2644beb84fe03b41314be7831e06540bf4ba58322065c0bf4b79977a09f458c4acd83860762135c26b174a2de255acab5152209d45664ba597ce2c9c1368b8884d72e9413c826b04ee2c325f4c56902a60b6a5f3c26f04f62bf25bccb79174b2e94139827d15f52e9658e827117092de65878b7904ea2e92194c31b0651) (ReplayFast.packedGroup 6 0x30462c285588fc7018465842fb85f6317a3edc7db0fc61f722c7c58f1821367e680846c995f06346574d9d809e07c26cac48f1b29366e6a383689b3315cc1ea4d9784fa087c0ee4d95859a08526c9c53b07a936461198d309b1f10f45664d6189b2039c6b08d669b1b0a4c1004d8b88a6348a6c4c45108dd33de2858cf69b0f00e40ee4a55806a00c452a4d638882136c0ed82530c0217724a1c0e709ba0e6a4a0cd630cbd072600581c890b325044a183df10b136161a9814100ed360e2d486229b03180c0f84d7f8a3613b26bec451009611b4033838d0665315e0338c5708d9000e16180028c4f114423642558c4e09526bdc27b03b535e6019832f0b5e019a2fbc4870bee07e26bbc0330c4618742d985a300d20aac25d4d7581da099a6b7c0391ade076a6b9c04b00d135c628d88a69adf177c2d18d5a9adb00e4675cceb03b535ae03e80a09ad3126404a82169ac335841cc4d67806209d43174cdb99b611b266ec43d19ba18ba6b2c44104ea076a345c68b1599358e1fa80b70315358631d85e49abf015c1a4435f8106121c1af46098522043c0d185f58c12172409541d583aa16d62da80a08007000c002820d0bea07222f0c07d014516d62da85e09abb114402583349ab7114425d4d3f807234fa409c80d10160f74409494f8cd6178a4a4c05503f51efe18385330cb51ee63df87b9128e0e343de47b9871e0e243dc47bf8f7e25241c5894e9ab300e41938cc11599338e2708ce29aaf16646514d5589ea04441d24635835a02d431a84069aa702ac6a8c1b102fd353e018844104f63536034868b03b5352e024803300d216bc1944d4989ea04442c481ab0256170c2e4863d0d0e0e9428f833108d60d526a3c15f0a8e0f6268cc5851a31351605c80bb005533b60d6838b19d93346179820519a1350e1f1816c8747044427a83a29a83106434c4d3f88860cba61acbf10056096414f4c2d834e052c1ef8c2d08050b2e0d382ca909b069c1f18c3485230aac08784f705212126424891d07be2132424c3dd07c6212267bc11f07591f8e1ee87e299e314c461a497589ea1472489c10f0222244a097c1ab025d258e0a981a092bf03142598cf09053054c16e47cf90520f7440e47cb842612d467b47c58f8a25d43e7838b12c51f163e2838f071a257a3e2c7cb07121f1269ec4bd018e0e1269dcc7d09cd32b60a880c1195913e608984f89a73029c1b2836c9a6f0e3c4a84d3584d2346c1354d33811234c62478212989f0bf462745cf82a6317a165c1490a6a0f7c16585cf02d934be29d848386c20f52240c4810836120a696c0b5034a0e2c695ccd317e6034a694c58b035a33a2693c0f501fe00aa692c03b015d049e2e985c7024d348e02481f29a43066c1514d1f834605aa68ec117053518d61bb86350ca5346e076825e9a33100c64a85549a2f08140c44c358b0a30d268ac32507ad13e627c828e9a270d9c0ae83da9a23006c08545c58b8a059a60cc1a5013a3062687c159034134361ed8d0b832e17ba684c5d102d9173e2e786129a0f171c2e94ca9871e32a230bc041015d0f4616583d10c2e184a682c19707b5340e05085b90c4534062d1861c99ff2e940bf80df007a01b40a74cfd807a31ec0154cfb827e00f467ccc7b00e133de24c85ee99eb0cec1c046718cde13122c8c1bf0ce110262c8840899e702c42d341bd837a19c2678c33b070933be56d8bc9043e2cca66ac1bf081133365f98cd4836b06d46664ced816a034a675ccc1065d33a625480b51831339e31e864d080d333e0a48cce829f053c0a8802a999f0bac6674ce582aa05fa627c153189d140e281857c99c7137c2be4ce1895a08ba66fc1b3189933762378cdb8b46177a66cc5dd03b9335e05984ab1831335605980d299a70f8c2c2835c99a30524667c533059533362cc84089997123c1084cc9840a0b2a663c36107ad33162c88c9e825f101c641812e987b027461e4cc38b22328a660c5e70c4530f6059820501a630f465fc5fd0b7532f65f882a086f302dc1bc4cbb87c6329e0d3838f013a30e46538653030e16fc069469589f2044c1d245d18ba21a5265cc115054132de02a8c28996b0dac2f74cb388ba30a2658c467069132be0cb80de994f069c6534cad86ca025a655c3610705328665084c89953160c6548c388d0b14cc34284ab040a327633685fd0c1e327411741898a66155c0c4868d0bfa08ba349c3610ac3057c2a383da899b1a4c32a8402898f13342b084c69953193c32986790cde155c2b284c8994f30e4616cc2d02d932960a4816c994706f42044c91807e32422e2c5cd0b89328664b8406993f06d42044c35986a0d7264ec1870595326e299855699330d7464bc6550ce508c625682308b83117462844cb8b82132a64ac6790c9d324e29885568bef17dc2ed4c91888e079a647c44903c1323632d864c9917023404a85ee98f7014402981a0984f02ac61380df017202ec622c10501f200aa61fc585080630d632786790aad30c62d285d8984f0364036806f06da03e41b3802a9843111423d4c1d8316197a60cc0d3099217062e08674982700ec0578c0d803201c2604c43f19011a7e01f85f28d3b161434dc3e30805185630a86588d3310fc609462d808218b234bc04118191a461f78c088d1f069c618468980623062342c58318750cb6019832c8cff)) (q (ReplayFast.packedGroup 6 0x260c0a080708bc326dc5148da3141e08740b285e10b72188c005893d101d1e3604c800b033e064c0cc806501be1e442dc862312b626dc5148a251b460344507817f043a05943c6479187f20ff4246836900f61e4406889bd147a368c50a80a3843a059405147918132067c0c9806501be0fe41fe848d06d201ec00583fb1ad6027c10e8163127a1e444de89b7065e186c311861d000e16cc2d18d7d00ce26e40248c7913591e4600585750ade15e41fc8da3191e287450c855f050a14b44ff851b0f21279e68084ba93870a8468d49a989b213b24cfc02102151a2602486889337188c2dc8d6a930f05fc085497192e20f7c4bb40a1806a002c21e832907420fe41fe848d06d2004403d80190142086c10f89e113ce0cbc31185b90bce267c0b1809f019603444c38943087a266a4cfc00b087a0e844f0832f0c46179c4ef8991133727740ed827b13dd26461fc83fd091a0da4010801105062fe2050c035001610f44c88623065e02845124991806a002c21e85e7159902861fc832907fa12341b4807b006a002c21e80a1123716dc2f28acc81430e6401a843d0142246c66d8acc92370fdc1fe838d071e246a4bfc0ed021501361b7804c92d3114c02481f092b710ec1974943827e01c249ec43b087228b240dc02d006e316c4db4813891e0852408c28d139d203e197880d936e1f660228c5a8a9f121c20c454d88a61144279c9ad18f226e21f3c5cd0c9e100a1f2c3fb07fa114c22889d318f228ba1d2cd0702510e7e1fd83fd13350e661fd83fd08a611441cbc9cf18f2287a1bac05500e90cd61fd83fd13b631e451a433381da0992194c09906d90b2624784a48453162c65041dd887a00d40ee41f58792250a070c01318c902062468368809b013c22a8332801728ac525800b1486136401b89a9000a10fc52383270c3618e41cd83c906d628e2005ca4b14861364005843f065e187c33586230b72013416484ee809b0dd45258a4309b2002c21f832f0c3e191c30d86390c06001c18d8329024625fc1fb83fb07da0fe41fe8269055a139452383c9079628e41d089ed03ea0fac0b181a3009a0e644b480e1093a1f64085404d838e044427a83950256170c31e85a7074a0204026859e83eb143c194812307ee0fec0d58589078a07d44068c0683eb0fec1948589035625fc1f683fd07320024071812b0b8617242d386870a3e13cc27b8335146631e44ec822903e90dd65258a4309b2002c21f832f0c3e19ac31185b909ce0b2652383f907fa0f241f08a3907420dac246836913da26a403d839f0145002e521800b148d04be08881ab0b0a3214201400b8652292c21f832f0c3e19ac26c861b0c720e5c1cd80e501c2002c08886470c46179c2dc812312fe0fb41648065007a0f941348375021604b40b185c307d20f9c2a78551035604bc50d85a702fa26a4067809e859310fc19784d90c3e19ac31185e705920f9627785511436368c0ed89c2859310fc197861b0c7213641cd80e500160ca41cb81111286187c31185b912fe0fdc1f683f907fa0dd41f2854d0aa2139450d82c9077e25b44ad81ab07c604ac43385c302fa169c4d480b5013d0b2650d832907ee0fe44a581ab07c604ac2e1860f059224f417b885a87cb191c335843f02460fdc1fd83e509ce352428783c4901b01946a447cf80ae14a2194ca47149620344d487cf145610fc08081df138600e4197861f0cd60ca41ba881086531f3c08080fd065228e41fb83f9148613641e484ef10a20f8c49a480d901a291a1bac27b04f20dd2406c80f101920460a18a0a901f00dc515480d9486292c515843f065e188c2d9861b0c720ca451c87cf09b20f241cd894301c227ec080814302820f044c8880d1ae628ca406c19d07f615e41fe8c7906860a84213826290170cbc6608d8686530ca41b589a886530ca43e743a187f20ff404a849906d10ca61fc83fd091a28fc1b48a2b00f6025401b89ed0652188c2dc839f014203440a08990873f087410d83759436368c4e1437387420e7c1ba83731839202600c80ae8f9f1f3c1868a47101220344058a4b0f9e286c13e8bff1385203652383f707f2202440d480b87ee0fe440948098f9e0c342ba856f0abd201615182be8fb300441b447cf8aea15bc3e7855f060215d42b787cf0abe15e42968a4b1416291c4bf83f7133e2044289880d0b120fb41fc83fd101620241ef87d905fa1284402880f0a6a12a41c486248f9f15bc2bc852d1496291c1fb83f9189633843e787fb07ba13944054ce1904a203427288229897291c1fb83f91037041c3edc7db1896206c1f1881e98970f7c1f08824934b02dc670499f84f6323c4e1499b869e36824c0cceb135236944cf843b032606644d3817f135626942a884d91ab60cbc311861f0b6619ac4c084ef04fa09cc4ca899b01da312a6adcceb0072323c4ca4ceb935236942b7819319d600e44ca8285062d33ae4d4843b19d62674197861d0b46356c28d89aa99d709a421d828519d626526d3c03f18b536966d2843b065e18742d18d5b1356369c28d82831339369e6d2843b065e188c4d585e7191e26540ed827b061a26724d1cda7134526061fd83fd024605044c08d7300d2268c0248da798f2265a6d2c039132a368e224828703c1368602b83449ab710ec1fd83fd1ab6268c63c8bf5132d32c6252848d06d9) (q (ReplayFast.packedGroup 6 0x119c61544b587be100a228c6cd0d9e10d2227c4b5086911362c184c8889700e44054417811208521f6c3f91a1d0f960d880ab18650e6e0d983168733069c0b543598b1225d2196c5890356339c1d1432184660b3465b842504210a4e41b8389107907d621684a483871624616413f88d602844cb87d9135a275421e81c3008e0c7407289db09b20a4c4e7813f065e186c31c841913ae121440789d3000a07d44e4429393b611ac05089970fb226b4149843d008e272c28d8d6f139d0a4e020826913b609d413e827b139227344e580ed1415088e0108013015d04fe01c87d91359011e02387d9027d067e28784ba827f0fec1fe84f2808f088c23580a1008e0e640cf8031087a070c0728321066a136419689d1073610642ee81db1ace09f41498359084e04fa1cdc485101e105c517432d866a1364190846b0142011c21e81c30732067c07283fb07fa31e41b589d307ca10642428487138e022410a839b0bca1884196439b8732067c018843d03b6359c13e8359059a0e6a1f2c399033e186c196c32d072f0fec1fe839687370fec1fe839a873f05f430b4399866a0f941cf839887cb1364111439987ca26e40e189d1066a10e41cc842501ca11ac1f680a1008e203c1118a2f0642106420bc487080a278a1f6c5dd13a210e41cc84270526076c01c8a1e852709d413d835901c60a4c5f543e58732106c01f8bf687331f3c1cc87d913710e661f283590732038c1f6827b06690fb621e87cf1ada287a1f2c7cf13a201540ce857904960f9414f820087cb1f3c4e8846b014221b402343998f9e0f92072c39904d21144229844b08d60fb419a80a10fb2011c2a68143008209d413e835901da042c0be80e514210d661fd83fd06b10fb6228845301c60cd41cc827b07d90e661cc840b0fb235b42a64415929e076a1f6c7d90a990f964e880551b190e6e5088c7913990d664fb8c791391088e1fd83fd13aa31e451841ef807601d20cfc3fb07fa263463c8984832700e4640413f81da0284023826904f6038c072830d1421039602083fb07fa31e41a189cd02fa0f0408540e387f60ff45018c791395011e1fd83fd13450016050800b07f60ff4002845308a2268c005800508a6114419a844f089a104c20a844b0822088c13f80ed00820dac1f2813f141610f40e1827f0aea06641f682dd1a360a4c4be89d513a2271c4e685290106086413e804700ae26140eb80310bba17942f185a50be216c433580e301ca07e4105806900ce0b1405981a90bae159c28b84ec827f002c2298451066a1054225843d091e0d6404489d1042a14a41668057139a261413e803103b61794310832d073100160058223087a09fc07680a10aea15bc0c989ab148a01041b58a3b033e276c09f810b02fa29242af83c9000a123c699822707362fac14581ef0bda18841938a2c8737107c12184a4800b28745228321038615d40cc89ef05ba121c10c826509ae10642ec85dd0c762b34002839a827f0dac51d8a45064210f40e18123027e264c018804900d216b430181f11b16089c1458beb1a66135c2a789ee833f0dac51d8a4506420104005843d038609fc0768575033207a41498359066a2fac68d89ef05ba109c26b848702fa314420c810b132616b409180311ae5064e0cf814305262fac216842704fe346c076857503260664100800f02160bdc16e840502fd0d661498beb085a10120cfc143044609fc152819f01da17ec005843d0142105c2ed83588bf7028449e45db81da15d42b7819900820dac085817d05ba157c13284d70bb6285c19085fa8bb70fdc1fd827d0432176c3fe890b121a154409745fb887a070c5098a0f090e00e46a045db84fa08644884359838615d42b7899913d2010426c810b02fa27ac2af89df04fa15441b5835913c9105e07681930332123c699821104260b340088986833f088c13f80ed014215ec2ba819f0ade0fe411f82030742105c4cb89d513a60104085817d13ae157c4e683c904fa154449b4417844e088c050800b127a09fc07682a50aea15bc020810b02fa157c2ed841709ae13645f5828b03de289c30180390d31176e21e85db0bf60c7c40f8a19142e0f2450780390d32180c31c81f100120e6a40fc27d0aa235b451445fb946e154450945db8bb6284c13e8a2109de00e463f45db83860fdc1fd83f906b209f450c8a17079224744b3896f103e17ec1124359863e0fe41fe84ef126e24cc33b83590831088e15287d90142002c2ba856f07ee0fec1fc8995138a26fc1b589bb0a9a176c101848f0112085416689b5028627042af83c90aa224744b3896f103e088c2fdc111035604ac2e485fa8a9b0fec1fe854c8bb70dac4dd89af090e071c21c89bf09b20c84020827f01da176c2d489fb141705f45fc49fb84fe03b42ba819905ba346c132828b0526109c4d681f3008e013c29489b893db02241094991891e10124c0c22703dd25c62d9862a92b701246a6493d93022682436c13f10370364635480f87f20ff404583688f23001c60d478d92e221b22f0c04517ed02861fc83fd06520e84050848d06d2004440d85e118b626ba2f0c78d07f20ff42468369003201ec008800b0bc2256c31185b90f2235ac04f821d02c6316c21d83f907fa12341b480210022260c4da81411322042c4d98269050226c44e284db0a3632023c8c0cb18b6) (ReplayFast.packedGroup 6 0x5640154d0b86fe0e042bb819b075934161bf83810ae634122a1c3d507ae15cc685453f8a7e150c21a4de3896617ba6f0c4410aa209f46a04ddf87e60fbc4704ddd817a0e126edc45b07093766245848d07a9375e31b86289a1305f40a18d08928b0fd41f983ef128a0ee44ac4dd5844e09226e9c085011617ba6e8c4431331137626e82529b9f00bc0334d7788a6012430d8d770c06348a645c4b3191634c2497c38f071a24ba6b4cca11ad217ba6e5c0611b95373627f852c9b97119c1a349079232241c27289169b93338c130416d834a0bcc04e816c890714fc2414dc781f2041405f4231816e08c26e2c44508f1370e27e84fb0869370624784169b7f0bfc1cd4dbd8b260aec2964db98b1636e26ddc3371a7936e60d6838f080d36de231857c9b6b176c23c4db3839a08fa1a2c05b068936c62178421094936be20d8425094901ce039805100ae0e126d6c1a505e602740b8496b891612920b7c4d302dd148e22284250916148c23d486992d625dc1f088689b5723d41f0883c947b0aac51e4379895a0de250bc0310c5d173e2858a168b5f119c2d742fd85fa173a1b9c3f506e534a62678d288f23186c5af8791167936a62c4840283ab00d40ea4da5957e2d8410d8b1680eb004c00d80749b43005400e80749b3b2c94565821b16d936363e9836c9b0f15cc2b68d429b0301546ac4af184362da2570c4431ad9060e0c1888095172a2c10e8ae095572bc410c821f155535fe21f832688c311840fe493b821e044449d4c998b1632642644d6f887a012c60b4183830621ea6b1c8c9119a0e244674af195e208745494d5d843e086454e4a4f8432293a6adc1bb0602317252cc21d14b12cee21f8b3a9ab311846144d4d88c208ec6144d438602157a6a0c4d909dd34a622b8d25888a11f268dc049182f00c460b81da80d70cac019806a8af707442bd44e989b213a20eac07d043607521ccc14b07be0e6264bc43d030118fe2218d5888031004263cc97098d08b6102822c844b18fc2fc822498ff02940548bf08303086c0c04c5f896231fc62f4987831e066c06f45d18ba2155a1acc589130e0d62687c04f03e51a6e2c0869a983b0fcc27a8c1c999f0ab43984bed97da333a2bdc57b0055342607689389977095c65d82da80c70d04031468b8d1601a2683c33b00c528ae0c782a0899b0f8c266457b8af603bc5154d01821a0a8267fcb9704e22cda5c3cb21170e09d45e649ad860e26b2678c45f069533ae05e838099cf02ec0314927925a24a41ee892699c3117c1a14cdb810e02140d04cd381e20b3c12f4cc18122068265dc195053d2fb65f68c9a935b0fbc4d684b48a3b13942c4851c994b0f7c0a586909217351c3ba43e787c60f9c4854ca18926084264ac5730ada157a649c1ad0716101a642c427085a12fa640c29f053a046c6144c7f82b6084a398c58507c61cc2396c581034e1cb2638cc83080531b60a585d1192524e6020810a8f9312242524733839a074414e472d85e21cb2398c1a30806194432785c70b9a24e4095472d87c6139428ec51d0805113e22b847a879f12e42274377879e0dda393c25d05b51b06191872d19ee1c9a341c6c10d8610d22b1c7310e6610d2064c0c903411476328864f0d0619e428e85630f91319604682128aab14c40a585550ba317440b54c4b99a205242eac6110ba913362668c9a9097068c4254c498b12101a608c11f0545301e0df840897f3068c2c083e317ef1334608491d85da139448e435d98e20d7252ac10f022222c2525c2b70a59291e0d581a90f4929162c488f692e3012c6ae897100cd290e56e851b15bd28fe12b82fa947b043c1474a3b834e0b9c6524a39821e04aa200c58b080117160d185c5025528de01c832e946703a40904a2f9a0e04aa515c0f10341286e018880b0096305a50bc11f054128566c085dc93c711546ce491b81e2278a0c1c38910fd060601a891b1ad505c60a58d09192505be2958480826305bc0c08170825b04c40c1812c927306140b5491d87c61b3c64a891c926324c43db838b12711e7e3d3879f14270e243d24a0b8b220f120bbc08702ed27ee0af82de8b5f0184614406b8b5e01aa4e7c05d139d27de22989690bd211b24f4c15f02aa0c124f2c05f07520d224f1c2cf04c9277e0d5810f0b12272a4edc5c702552766008801900e9275627b810f1839274e2c481ab080d2026007880893a32cdc1378b0493470ab4439417782ee02ba2f5c041134507c62f581f0939f0a5c10049cd85a608524e5cc85080d27260768262938f21d444182ab0fc926ee074810a935b14d464649a382fa042c01080ae933301246bc451f89ee147a4cbc5af0655261e6368406930b180c4b4497d9b3e0cba4b7cd83065d17de00c8212863f0c7c2fb4967887235fa051c07d014524de13a8d6292670f746784635871618d248ec5830ab124461c68d289217069c6a1468585d21a122d2c4570b4912d60d384b490db0364692481f806e0cba407c2f31975202e0188d8e8f9f00e452a46cf834e334a325c1c70c9500fe01f8bfc8d9b164c624413f827e276234cc43b0655112e221844a8c7706c467f463980ae0d3c62a45db88ae11642be428f89ee0a3a2ecc05f0689169624484450869159e02d81a08a9f06c405d81a08a9b114c0f8452999c6099228bc3fd017a0682279c1cd0646)))) (q (q (ReplayFast.packedGroup 6 0x5ac0c584e51bf21dcc36b80ab0d720a542c88778852b319c3a180b303520fc4192858507ba100c5e78bc7025e19641e685d70dfd062e2178421094a16440558e0d179a1c5c355838b0e1503262198029004a10bc1708c670426062c39282e905e61d1c3718153105206cc16b85690aea098c1cd829512c605fc00f80c8831700942178c6704260b842198029003e0bc417782e50dbe1ca40d98153105205fc16b85690aea098c1cd829512c6032606a8e250191059e0b3816b87821c1a0b3c167031605ac08386ee831705ac0c58db087330c2c711418b877206d4374416b82ce062c3bd816b1c0236c20c5c16707321b4c3bc85630d6e319c3a08e1b0ece02dc256818a8ac7158c0c58e310eee38343b384ad1c65062e2c081a31c2e38d4191832503161dc468a83d5028e06542b8852f075a30743b5418b8b02068c70b8e3506460fc4298814b0316275432f875309ea38522b1c0b5016638ba1ccc163004a005c70580af02d7355c6d841678732059c35d85630e260f8c2c281a70806193c2e68323064a158468a83d5028e06340ca85710ad205ac1d682e105d61d5c18b82a5025d158e29883e30b0a069c201864f0cf2158c17985568ac7319c1f185310b0a052c2b1869107c616140d384030caa0fbc63386ad0d861b1a2b1c433084210bc21485628d23069c201865907de1c8c18580b30d22175c08886c08d8f091c39746c38e460c2c2558e3d0cbd0e660b386bb07c616140d384030c9e173436386d107320bcc36146c7864a158436382eb029205aa35dc1070db9059e36c877f020e1bcc35d864f0b9a382c37986ed035602640b381688ddb051c0a58d150ee9059e04c86f307fe0f7c376890b1a2a1d640a3873505ce059a35dc58903560fbc1918325096a274c3ba890b1a2a0f543ac8d05028e06542b8852f060e1da41d68c9307121dbc35d877d022213d412289410e8938fe0c682dc9c7b13d427b86c08dff0c8c3878cf70dfd38ee2b483169c73319c3704941895a250271bc323064a0e24675875a9c6b0c2c719cc670e8138c625484ab1c5f1d9c6fe87409c5b2c745b2821b158538ae280829c9c53180c6874e2782a60b5a712ce0d04910f9e2c283e69c47319c39e4c3d84ae0a7414d8571187938862218acc9c3f10fc6bc4997932e01a21afc3c906bd343e22a8d0e8e730c241858738989f00942178213189d38767038025015627aa70dc323064a33aa70cc1ad01a5345e1748d169c1b0c8c1928dfa8ddb1bb470686f2999f0bcc6674c678482319a70bc323021e04443a98e1599ee1daa709c18d062d37fe0d5851c98cf1aac6ff8e1301fa090c6fe8e0b0132319c2c887630eb624443b04c6798ce263e4c7832306a9384e1df87069c2306cc1818c5c9c1b38343bd4e0f813a34b25f6c2eb17d938361ef87749c170c941b64a4f94a6293c5264e0996722c241378b189c0f0c946c94e05895208a2376c6ed07c20f8c3b846ed8dde0f743764e038ca616fc6764e01836a37fe0128017064a02bc1b64dfd897a0c8c19280c7070d32fe1028cbe9bf712cc1bf4df982aa345265fcced197e26926a6c53d0abd046e15b8501053e0a740ce811b1a9a15f26fbcbb9166e09dc5e64d5f88c6142c6af4df5856a31ba6f9c389119137c62c6852c89ff118c27f8d5e9bdf1224245857c8193336c0644ded8c8235526f5c2f1199d2fb62c283e317d9236e46d838b11e137a647b82ad114936ce27f850b057d365e109820f092e0b6a6b4c17d1271340e01b8d02977f10fc21d8bbe9a1300dc106c43b08a625f20e4c2c30392083240cc38b103133c62598cf099832b1c5788b20989306b4624400989b609bc0044c118a1630424f3c9e70d31126604a84990425156617884e50ab105c61f08170857b165c15e4ca9841e03046b4450387f6140a133cce304cd16f62de85cd02cd326e11c8c2887570eac1a54c7d8882365a2ebc309021e175a61ec19505b51c9e2a08726987336bc6104bfd8b06326a26ec20f0422008426e4405809210122fbc1fd03f610942fb4b3b81a2297a524c2ef195119d604c89108c17182c33a44c7871e131c61c4a33841e023466045ab8b1636e41c785aa9453069461e44dd884a10b41328c8081cf039c26e4a19887a075a49bc0e7126d28262bb8d81054127e651981a093d702041b649d7888610f45d749c188762cea4d3c425083a11ea4c7c429084211ea436c1cf1b65096612c829a84a70c9c63e89668013114c146846f0cc2180c30081f30012094a000c0010fb22702202c43b1af101160228bfc8003000451443a1871e2362000c63f149200044f58219043628644d383a104d209d413d89f91a1228221d0cae1145100065248441000210141d0836c882b110420a8d40880b123c044817d080a21b430b89d71452263c06589988003292422085750ade066450c855f043e09f44d380891a66123c6c88215044e275c16d8bf7001603940028a090a36000466e4bf7888a134c252440d8b0a2fda0f8cde9081a102c0f8820a9bd32b3450a85dd082217c41054a15942a2b3268cc3e3034e34624a3c591128d377e22d834282b305740ac494787de377c1fa894707de377c1fa83f3076225626efc5911bbe150c1f883ef0762252a2a1c3610a85377e2c88dde9bcf057c2a382da857b0af40dc83169bcb12e419f838482b3) (ReplayFast.packedGroup 6 0xdc43284027804e1bd20e9cdd50489009e0138245040a059a013c6f5004e059e0e881cf003a12c438040278db6094400e81bb18ba074c01380150dfa059c158810a83a7073c0e582e715de07445ab824d03a5094600e8207848a089c250824883db0f8468f401d884610c41e5801c8383063c18b41898366339200ec245044e092437a8189038200720b3c1d1039a37d200ec5910e2a074400e81cd002a1aa438f81ad0b0a059c38084cb03da01c46fa86fc82cf1aa40e881cf05be059c38886db013a05c20f6c24503a200740e78015040a132c5ab8071049a040437c41c1896a1c7a0c4c6a90b221c540e881cf0dea1c7c25a81c104d210bc38d81ed0e020b7c0b3871103121b6a0f6c2450396073c1028aef03a72b845b341c18b361bd438f84b503821afc2c887150b0a06b438284c1048a07440e581cd039e1be40f6850f08ee081c3808205167e2d5c5778b6d049a074c6c585e908e5081e25a81d1039e0b7c0b382d905ae1c4436d852f028e0f842e841ed8df21c7c12281d1039e1c6c66784e50db62dbc0b381eb840a1c020e0c71f0d4609140e881cb038207340e781b9057a040418b871b0df20ad427286fd164e2e245a98b6f03d607b401881d3049e094410482071861155e5f9851f8b0a101a265c245039e0ba41028a6a896b07440e786f505e60ba438081670db511460dc8c5c88671afc63786fc885f07440e582bb051110262c584a9099633b2122c6f7085e10cc122845107161aa2122c409048a1c241c4871888671bdc21982410d5110ce21786f7096a102438482430dea10cc38c44b5885e1bdc20481cb039e1c2405a82430dea1c642c584a9084212d41818b691642086c48844b58dea306436d445188121c22219c9110396073c10e821f15e510be2c88714885302744884421884610c42524409818e12f443643f182aa27aa1e6caf1158d0f2e12384a48747160c2a942df82be0b7a1ccc3611a190e561588dbe870f08142558c9d09890dde2b8856b05ea384c16d43738b12147a1b8c10f13b50cb616d82d7092e27b2194cc0f065d0c964a9885d07c2252a191c453087a11ba16fc1d1039e151c16f431987c6155a17dc43f065d0b960d6838f19ad085e2c58294802f1c1c1df801683cf1404150418b8b0a100a0b5c2f7073503260dc82b50137164c17c8316805300cc4cb40258ae2157a00fcd5d1515005e38e8017003e0ed4387401f81921284191802919ee007c38b80c91c0e0c9404d8d0b02d600942c486c90ea2043c155829482d716241f787b902d61ac432681ad0d921d8c3af83990ea21d6c319810f09ee12a405a85a706ee196a0b5c9d318921a9204dc3b10053005c014876d003e1c5c2178429084210cc22881ab01361d940b4c3891c09026e19183251bfa33ac39f85ab0d6900a625080c8803f005c1d783b90eb9005e00b83bd003e0f043b0401f803e032401486b118ce1cf42d584a10ec500a61e08016803f032400b83bd0782007c2508761004b38dc3b1401f803e005c1de8716803f005c06486cd0b120f0470380250e921d7c00f86e90e560bb461680991c3627aa00fc3c10d9a1d24012842f18ce313c39e83030eaa085c395820505c62da200bc0c91c0e062c00b86d10d7a052c01486d30b120f7c00f809b064a0ca4347409b86460c9467586cb09420e2436a401f9c0e1b4435e801f0c9e17340d383df02961a940b48433084210bc21481e68053005c1dc86c8803f162425a40178192005c7038712802f032400b818b013600a4172816b0222007c2e1812885cb026c06481bb08121c5a014c09b002e062c1ce80c900ca0bec2e182e5003f05ac08883f3073a381c014801f004a319c2c983010e2e0fdc0df859d0abe0ac429e873902c21c0c4fc814d19e50bee032809b0192005c088818b05f605ac18087170b3a0a9409542fb873a0b960648247131e330c1e2409b8192005c088818b0356026c70d82e502560a946ad42e58356162408883f30b86171c31e8651074635546d489d3096a0f2c17286eb06e2174a066cc831b51026e00b818b019206ac2c4811107e60c8c192809b13a60cb44e586510c9a0bec15285c70c82190c0a583df0d1e0d7463381291aaa0b842c98c5d0322157c6a6852f0ae619141c38319194a0dcc06686b286330c1c185873a8137026c353838f09421bc204dc1ab0b12044418c814b096a0f7c328864f0b8e19042e68129074635540b4804b072a03440178dcf0d4216b42cf809b0d590bee32886070c9a1a9c17282fb0b4e02d405986eb1bfa1b8217dc147029a1b9c17d8a3f049628f437242e5861638e200bc0170317062c06481070d8a0a3c1728cc50e9a0f34357838f09421d3a1e6c323064a33ac70e42e58192041c1728cc50e990b960888589052b06ac4e5428f854a38420f3c09d0d05070e4ba8605051d062e064818b18ce070c25080ab0491070e06482690316319c2c983030abe14f4219802904ca15c47088be718ea20120c5c269002f00a400b810a82d7068c0d486a682cf0bdc71340c98e42032400b816702d600a40854189813a070a064c025085e319c10981670192108400b81e7086600a46fc81b303160a5418b859d0afe15a42cd882904ca09ac39287370e961d1c3a6874f040a0f74255818883170a94186818a852b05f4705418b82ce1bec70581670192)) (q (ReplayFast.packedGroup 6 0x7d41a98141007a0dd4190819303ea0c6c01f8417087e0fdc0a083fb06a60f142878005033a15e4150832b09da139c134826f0a9626c4076813f04c50cae21f867b0c420c9a01fc03f03eb0c840fa8045138907d622383210326010c21f8045137e105c4c1804b00660cac6bc8c090c36188c30f86010b6619ac6b981f51a82048c0738551136226d414084ca888f0c84134844709de300c4c144ef832609bc13c843f04d20c84021804b00660cac6bc86230b6635cc0918c03136226d4265c1ed132a03444de444784d20c8460189c48643064c0218005088600e451b86230b66179c6b684cb04d209ec136827713fa28741908993009635cc033812303da26ac0688a40864306742bc814103da26ac10d89ef059a0c844e141d987f20ff41a9814113b227aa0c9c00507ee0fec5038a0d09b210fc0c98269088e26241a9814119220f144d9850f04ea28dc13e89f10c46187c4ff85e70cd607b4273899d0a96076435489dc888f064c1348005088e300c4d94447800a283421f832b0c3e19ac31185b30066064c0028a07141a37844ff827513e209a4021804b1ae6019c09181ed133a03445024193800a283421f8a0709b2064c4c480330656302430f850f0cd635042a586ae832700145068a0709b20fdc1fd835302820f142878193007e26ca18dc03f138907d61558d728087010c0fa89b9143e28d421f8447008628c418d84ef065e187c3358da31a82154450844ef808600cc01f898c863709a40f041f58086287c0028a03088635b413d8a3483df107c0fa413f885a2fda023c45d08f90016002813f008e0efc1fd83fd18f20d5422e81c789a6308209fc0470782001409f8c6b0142036449e419f884a32da023c00507f20ff40238055028a27640f789ea808f011c0e3800b08760c9c30e85a301ca0fdc1fd8143033e0f12023c1c7001600140f48047145a262c025880d00160c6c134827504fa27d40508a0f028607b44d0431b806203941fb83fb0c5e33742f2850f0b6230541e241c7800a14ac22e847e83330f7441d4005800a134c2ba856f0a560c34610855f1b5d04fe1a9814507ee0fec29583c480870fec1fe834d1bbd0016005813f008617ec16f8199000a0c3450e40058086002c16f85fb027e06640e38275000a0c344f941c79ada0c345074199801603941b5831b04fa35b4510800505c215d40cc89f505b6136c6e089e104320b0c0e3431b945a35b4138800513f904fe02185fb00160b7c4e289b7027e05f44da8551082e0c9c002861f136219ac13984ee827f010c005813f0bf6071416f80e50d62271435985750ade0b842af831a882f13644df431b808226dc18d89c5137e050c20b89b104fe25fa20bc4d9136a15d41fb819907f2092c13982db1a82216433b82c3083226bc24284168d671544358c30d13691abe2698c3880870fe41fe8c5b0022010c4f546ad9aee1a620c9c43f03251aa62478bf68bab0c1c05b85d519910dde1e084808223044414a431991ea139447942df887210f44e2401f803e2cfc550821b15cd0ae62c182f306310706158837719760a7c2b481c08567126c24f8434851b12742518656845f0aec6ad42078182031430241ed81da35a20f5c85307c224d20e9c22f0aca33220e7c09d1a55008e103871f03d6074c37c801d03da074c37c82b30dfa1bd4354801d048a074401181cd039e00540b1809d015e0bd415c8701040a2a9454e828d154d07ae35f81d30df200740f581ed85fe1b6a0f5c6a903520b7c37a82450166074c37c830b003a251c17a8c4b0e01074e0e982a503a207340f582ad054e1c6c71586fc83d7074c15286bf08660aa41e1871a83a71ab40e9801d048a166c186816b0dea07ac0f646ad80460054057801d03a2072c35486f50db602741868a8f158609d4559443383a2073421946ab83a2072c0e78b5904da2be20f6c1d10396073c5aa8aed04ea2d920a5c14b03d905b62e6816c8d4f111425246a5814e0d9c1b6456780be159a351c3e11b591a862c98d428d370314015469191c60e2446a468f87ba232a341c5af0706372a32fc38d142511ce2bb856d0a59075e13b81d688e3029406f440b88e6102c238465b88be36da29fc155198d005e00b853e82b3005c0ac4659802e371a0a7c017029d195e00b8dc28c8b005c65e457b802e15ea321c01718fd0f3e00b83ce8c77005c31d45a5802e169231ec0171a89181e00b8c348c0b005c69345e9802e311225bc017096d175e00b8cfc8ba7005c61344af802e12ba2e8c0170cad170e00b8c368b57005c61545a7802e2fc208cc017023100ae00b802a886b005c21a459f86c20b922bfc3f309ea32341ca42b383a207341598c6e8ac70f644f5442f834e10ba1f3c1a707cd15561748bfc8237165c08d44cd887a35ea265c0391c410eae23183aa896b00d463e44778886270212cc11704b102fe00b8227048a02fa1aec1a706b910be2c284cc87970f842aa431f85e21cc20e3c1c7063d0e560d1869a82cf03146834027855a277a00ec167085e009c12281d1039e007437a820516ae09341e5401d82ce091400e82050de90076013801d0b261bf41ca81d1085e072c0e78b5715de1be413a8b6e885f009c00e86f503a2073c258870105c60f2e08386f885cb02f42f742df83a2073408781110dfa304438642bd8b160b92128c9d30556) (q (ReplayFast.packedGroup 6 0x86c535471d952e087457a4717843e08645574715958a2c7c10d8b66812f065404b85a68e272dac564821b16451bb641a87ef11a6227418f88cc864302ac0d88987195e037c19086ec8dc332bc61986e08cfb07b433e471196e6086c59946438c86261a387c66515c2114c57246658cee199401c8a8e8e172d8c560821b16351c265ae8ab904362c422f9cadf04362dda127cd0f049e18ba243c039041900160f085f3083600121c9c26915c10956026836f0725020e243808306de09540264497892e0842383c4350d8a09bc6404703841e1b0c1f446ff91521fec15688fa8dfb138414446fb891a17ba37cc2ab0f311bde362829e8beb1b146394291821e17d4148454989161522379c09113991b9e22286e68c5b18b461046f1918214cc47a46ef8b1216044bb4397888a37146d7855d0ab60e5a376c0b90bd1141e3c683e307ba21920c9c0e50326141a375c0fb00551aee35d83e88dd32eac28d8bda8dcf0fec25246df892e1b7a372c54713f51b8e251849d0d891b0e00c86c28dc300041a546df85aa084236ec3650bdd1b6604e885489df165c27746d78af207ea36ac3b106951b4e36280e48da315c4168829e8d97233c46988d1113a20d448e88cc8d930f8c09746c7834e06943d2420181ca068436282008a0f150421a45038a06141c21a46c58a12141421a4495892a0392361c02102411b061378bea8d7b0b4c04888128d770b4c07146b98ab6157407246b78326084a35ac6570a591ace09b813d01c51ac65218abe8013146c21c8008815f0224196820e810f021c05746a987661f8a34bc5710ad214b233fc4c10c4d0e4e6eb83928cfb0484071467b81da0f4a0cec657033919de21d897c8ccb10ec6cf881e8cb701242298c5686530ca4026464981da00aa31ac0db01aa038a256c4ad0c6918b62ad831a88f3079c150845908f1023e049808f02710f4e137826286d30f4c24a83688bf71e741c588c88bb714ec0b045d782b20d9c04b45c386ce0f5a2e0c3c30901056e1f183dd10b5055e0ad8157005516d631e80de8b1f0454071422d895608b2039cddd00e50e96467879d119a37746f942578612043c1d241c184ae0bd40e040bf817e08fa2bec233093115e602e805901c515d61c487868adf10e45fa405180a601b402881ea8acf00f41fe454f8a7a0be42af4545820a0462294c4b30bde0e0c63245238122038a277c501149513b629982eb1a31132e22285d112d512d646b83dd11bd00060008566888f000467c44178002196a20ac0011b910ff600089ba87f700046f743f9800227e21fbc00118010fa60008a3284cf000413343c9800214a21cbc0011b690cd60008cda865700042914139800204e2190c0010a9d0c6e00085da85bf00042c7426f8002338a129c0010bad07d60008cfa83db000463d41eb80021a5a0ecc0010cfd06860008c60833b00042e1419380021512074c00101d1039e000862c81cb00042be40e380020682050c03d128501a62da81dc808700c44ad403f80620124034400b801e3442002c00f18510006000803f0fb2002c16f8043000a02844db89bf138a136412940a1800a010c01f87d900160b7c0728d6d145a289c28d84d901c611ba002c043007e1f6400582df000a26cc6b68a00808700fc05087d90086048c002826901ce26cc4ce8a0d04ea09f44f881ed13fd039e021803f0fb2002c16f80e5055a11bc3338621064e26dc13d8a2c81c700fc3ec800b05be199c33286210cd60c9c4b38a2c8087039c0718043007e02840c9826904f609dc1368993135627f450e814103d9064e01f800b01c6039c2bc80050ade14b421e83f707f235b4516851b114e040408387e1103a0f7c41140e7807e002c071843d008600145008989141a00e451b86230bce039c4ce81931aca27c20c9c03f001610f40028a01146e187c3358a0d140e05046f089ff027f0a040f640e7807e0282071c7d9136e00fc3ec800b08760c9c00289b30c3a168c01f800b08760394237851b1389010e3ec8043136e00cc0714043808600c4071813f0092039a09fc3970096039e6a78a2c81c700fc005804301ca1a644f38d4b0c46146c0734043807e002c0028a010d3200cc6a586230086038a073c335008716cc6b9403f800a0fdc1fd803f1402289c51684d9027e0d4c0a0803d078a143c0218c91136e110413d84ed0cee1804073897f03261544507817d03b1064e09f8141007a010c002803f144e28045168c91136e09ec26c83f707f60d4c1e2850f088213b433b860101ce25fc0b1867b0c920fe41fe83e9079228844ec808080870fdc09f814107f60d4c1e2850f007e28b451384d9008600142ba856f07f20ff41348045136e110427686770cfa18042f380e70502157c5078551096a26841b58a2514420f241b7895c81cf28040ce8579053e27d42e0881101cd04fe01f8a2d144e13640028a0107ee0fe44c5813f032609a40838045136e00c422081eb03b6152c2a885e30fb6283c335828109da27d41558936832700fc51680051402064c13d81f4832700fc4c58a2d144e064c0f581f5980626da0f5c0310829064e021803f1316012c51683f707f215440c98a0f1b4605f44db89a10882305c0688a24827f00fc4c58a2d144e001450083f707f203f4080813f136e00c413d8415032707ac1f183dd10a104fe0808c02807f) (ReplayFast.packedGroup 6 0x2cec66044b581ce134c1aa84b50762091c25082e1013213541218dbf05ea20243a2881106620d2c4a288510f6a118c20b8a470a5e16ec2df87cd1a0221622dfc379187e0f8c41b45bb8f2a1e6c3d2878b040a2fb225ac4d301ce0d541d884a101320cc426a84d1048e090c18b839b031e0644404836b0bde0d2c46d84630f6a0a843e686f906f2237415588ae86f30e2c67685bb0b7e18cc329882906f2170c44b4487906e0bcc46f43ab8756121c0688a731a12299a243ca51157200cc3328a9e875729e40688ac081cf1284243830f09a2135425a84d301ce0d54123802309360eac2f082f7076203e40ba8105000200ac3528d390ed117862f086778022267a2f0c24700460d5424f8305191e13041b685e11a8e020419c836306fa064c26f83fd005a19dc424887e8cef38b438587b30cee188c22985e714ce2b946b38b408cef1c2c33b870887570c3c12184d11916318c36f83ab0d7512d62438301096a368c243466588a6199225ac4d301ce121c13484d50982090c6df82f519961d14385870f0e11121e2698355096a128464784d509a20c5c1cd818f0982121c393826b04de0acc23182a10cf51c9e4398855115112d625084d109aa134c073824307360c5c0c687d9096919965608677157112d625a84c1090e332c3a2801f15561c2c2298664896b130424388b706aa091c39382b30672118c60f836d0bc20d5c25a88d7095917865d68bbb14ee21b45a540e78486039c0be8247191234cc25085eb04d20bd439d87450f0e178444b8205118d1e1e5ae8ae115d917862f083e30f0e22422f0c82d040a20ca073c4d3013213542688247062e0e6c0c884a106d617bc46d85e101cd236e43f879310f620ac69688848bc3091c26a839b191209a439d84d1062e06441b585ef093e128426084870c2e057446b84b50bc1235e41e82f311e912d625a819907161eaa46ac30105ea2142256c88310e221fc3c984ad10f522de5db8bab1692342455f46f98df21ea244cc0f902e60004015486d80660832243cb0f17462e6c2438b4490cb02741f34781835a069c3c0485b85e60ba4419485991221bc442c43e187c225b242cc8c1107a23640a485d490ab0bcc417458997562b8458b44ad8b1212b2429cb1315da2c5c5728083162906661f1819890a3225c46387ab11be32fc47a483b958a2b2c55086ad14a520a641b83791059208e70c8ced0166223a3b0cd7505111d6e3ad8760903b1e7404e88348e6f068439b43439b960d0a3c2c78516fd20660dc859b062d17ee2fd88cc902312cc1238dd30c2d1b7e18886df01c9203646888ad05522272402c0e5063612fa2ecc6c505410d0e2e783430bb2118c15047eb9c0a20da3f0ca471c091f6e3fc87f50f061f543f88c49013a380a3e8c4bd0fa11f1e3e387ee8fa3031c11f47cd91660aac47947c7915a0aac46847b58fea1e0c3ea87fb1c1e1fc22fbc2330bed1d2e63b86a08a1b039420b850c8e2b00640b0857889e334f41244267891e165c18b874b1c7e099a275caab0e29103e278840f09d51ece3848d7f1c5912be2578c788f3f160c35145e197562b842f08b168dd704243754799848616ba13ec27d173d1e3606a80e68f130be444d4671835616241f1839505e62fe461f86530a361594338475b8eb61fe415487ea8eb70ab43ad4787840a23023c2cbb904ea2c5a3bfc57919651de63bc889c8efb0bdc12087ed0d0a1f9a3bdc4ab04511d763ae88d088fb116c23e47798fde0a9c45647498e921a9a3bbc59b07351dd607882648e7306ec2cb831687971ce41e547738ede0e3c3d587831bd61e2a3b8c3cf06fd1dbe479838f0f511db63e9838287e30fc40bf475f8ebe1db43e6838d12c11db61c4838f0f8d1dae5958bdd04ea2e320eacae116ce075456247698696311c20b436386720d8c21a4767870631e23b2c575071e20623b1c0f11a391d86453889905561fa23afc7d112ee0e2c4b2475391361d4c45143cb8fea23c447a883d11d2160c0d183ca8ebb227415687ee81e303c407780e28eb70a9c45b47599106268c3f2472f8222239a24ac5930e5d124624884948eaf1e5c452838f11451d566c08ddc8ea722a4217882e8ea324c449787b307121ed2139c27304fa2c12096c12d035631c23a7cd03103d1d36451889f071222922bac7890aea1e123a5c50107f516362c686b48a13142465b44ed91a622ec46684ed10691d26212841d08f9138e2bb857309c60f3a3a3c38909691d16415887f110a10bc43b4743907e23e4478842f1185197e6a389ea87431e7c46d879f0cbe0e823a0c3cf07091cfe62381a08e671b14322450787fe141a028c01900a110261c4840888e302e4238425d8a820972377c5870ddd170e0d3869c82bb05742e1454f8b26153a159c73305650eae02f83aa8e67091c01145598b021562195c489065518ee00e863a8c0f1ccc30344af870616ba234c4af08d11cf60088c0c8def1bdc0e6829a8e63276439846458e66191239dcb1915c22eb212ec25d05b11ce645188f505e220f2281c50301c910be175842e8e6f15e4614473599ee0f12398c07504a51cbe29d80e4846317f411841b1836202ac06f472b94be112c53d47298b1e246c6374069806a01a22e9c1b10ba50c960d081fc82b70c940ad886307be2532392c8d3119a0f8c41a4723803a05fc01e814e8e43))))) (q (q (q (ReplayFast.packedGroup 6 0x9223b9cd3d06760e0c1b286ea8e3b220c44087e510fe1e4c38e8db91a7a36ec32883311bda21f23abc83d0fd620fa243c48711ae38141288743038222d238ec8810fca21fc3f0887a8e2f2f5c5708b328e271c5c38e8712895b12b43ea473f8762202407d81210a191cbe64a87c88e5b296452f45a79836303c40f4319820e09961dc826510aa0c62132c265057e0c640538023015a169c0f5865904910c663ab8265057e008c1d8836d0632128c64a854f0b26157c27e87d30f450c66643800b06da36bc61c835506960d843b98c870e7e0a9408e83190dde1cbc39681990f0e2f223d1c5ab188609223abc1b3004604140c4885b10b227ac19d84f084cb099442a8e11187206cc13283d7814e02b401181730fbe111c1aa42658b3a323c01182650eae0db43b984a3192a00942a7859318ba1f4c0728249032208fc1eb85bf03ee16aa3b9c87311521e5c45288a3101e20ba3abc59d191e09ac64380ed053e07bc1998d4704fa1cfe3d183190eae1cfc40c47578f460c643ee87570ee637a214fcc950a9e164c1e44265974a2f9c66f81b31c220e6c07c88591b5e30e40f782490ad615b41328813053e08fc6288bef06a921b65e08ae11641216e0a7817e810302041b6485982a205fa42ac223127102063e980950932351c040802b067634f2352c4e50d490f861f083e307be25ca428c48d0d4d0f5e3a883cd07ad21262478c62908f1fe446e88f70fc223ca41dc8f311660aac3fa4829891e317c66544b18962123c62f47fd879a21ca3c0c1ab0f010f363fe8829079920e655c8ae1151d08f611e8c648e2f1c5c3894829843e086455647fd952a2bcc10e8b2087af1ff4487890d07ae24222b7c51b0add209e591827b17a1176e2b585da84fb09f46fb827904f62c8213ecdf704fa2c5a412cb7917411ba63748bd8904303c412f481d948e1e0240ccac901a229fa25cc33909720dfa40bc5ef070212e41a446fd8dfa24aa3cac3830b5e1e5223bcbe517c22e545f18a871ac22cca103c2070bdd07b60bd817503d9105620a8477165e10e4596480d97862b8459147ff8d360e1236ec02b0d361b723efc17911311f763ee82f10ffd1e8e3c187ab0f4a1e5c3c587a3148e06642c282f118d91d5e3ab838f0fbd20061378d210bdd1cb627281ad0e5a0d641d888388eaf1d5c47c883f0e5a23da3efc7570f161ea439687aa8fbb1f741c787de8fff20941c78826823b04743c143e187c225e2203c1a7080d1f5e3eb883c8e5f1cbc3fd47d7907235243ea47cd91f623cc1f188408f6b06ac128472f8e5e23d23d9c58709911d9e3b383548f3712f4369479587020dfc0628d5889f705942a884fa8f0f23ec17888408eeb0ec463c47698f3a233c1c788cc8ebf0f141a083ac8aeb15d440b838d10410d8e1b189ea8e7f0e3c283472b8ebe13943e243cb86f60d5218cc31907951bbe37785850b1625ea25fc4bf01c91a6e060869a8e4f253c207470f866609ca385ca9915c22b4a012c56b00491c1e25584a9111d1bf63d8838f12511aee17d843f1a7509ce1398b8688fb111423e46a585e21a9225fc1a1097d075635d872b03aa19945738b25080a2c7a0ffcbef03fe1b4a37cc45314291b7e18d8c20889716ac2af441588ee110421e8bde83ab112c20a81d48d772c842258bc08d4b2c9c31f8bc48cf71cfc614466595220344590463394ca034454b43d7835638120aac15507ad10560688ac484c3098464284148bc300dc54a427384e633fa2edc5710aee140a2dfcd3d17de1f42291c1fd034214f40fe81fb0dae068400c801b0bb506e617382f3127d009e0dc83c3004d06e60dc80fd004d06e625081b884bb03445408a691a1229ea0dcc027077a091c0118027093e126c29181b910320f044698835101a233417a842f117506e60dc84d3004e091c260825d07821e720e7c1ad039d16ee40e88788373009c0dc82470b31148e3628cb8811b02342914599826e143619a861689fb03b41e443a7874e143227dca9b08962b52013c0270b323352275c8b311460a9c3fa402789a6009c2ca852d09f613f415944b5908e0bac48a411d8f2e1eac3d2831f0f15018e08e806287571bf43b0437990021f5c21787fe81cf1e943c587ab085e1e6a031c0c500c5009e07383ab01ce009c2698c89048e13041bc402781ce009c1d5c3c50b9e1f1a013c0e7048e1304269802706f31e7412ec3ab116d009e07383c50b9e13443f788cd11a222b412e837917562c5c0138ae086f3091c2fd8dd3073d097607384d509a20264123824304ba0c5c2fd8191196909763f788cd0f3a23444468a47199a3122073c0e704ba0de426a84d1048e008c3ad849b093e090c18786c50da61c1c14e82a1084e0b440cd877486f3097407384d5048e008c3ad849b093e0c5c3628a2a84bb134c12e84b501ce13541218dbf06020bd43a28dbf06aa0cc412380230936127c2758379067603ec084836d06ca00aa1bcc30106f21ed2275c6c505020a721bcc2f506021f3437c84ad013a23541bc842f1179025e0cd809684bb1f6412e44ad90820aac418425d896a134c0738107048612841348247093e0db424c825d0e8a007c2758ae1095a216c42182e7118d12b66ce86ad14bd097624c835704d20d541988023038209741b184ad09d61ed457087cd0df216ec243838b06f2087457945bb9076) (ReplayFast.packedGroup 6 0x23341f780cd0cba1c94297855e80bb041c141801d050a090413f82bb0562004c0dd82a500c2164425a809901aa036407483b1014a00ac00a80e3028e017445987f5107a043c1a385c480bb091c2c884b100c204843ea81a700ba30bc201405d87be0f8c3f9805d0ff504861238591096229540d582950256171c32884030242352445884bf052207a40b341218f9a07d402ec0251b0e125200ac01d00c20294015824709620904065810d032a017c02e832d06aa00542358121042e0a7c0d58295025613ec2e385c90eae19443438d8708060dcc3e644fb89f623dc1c488dc89f71ed46a484be853f20f414f88c0897f1a4447044b5850600741588013076206ec03080fb0c7a16d41b6867d00da024c37544b18962162c52244b191e2161c4794347907a0a7c460887f0962235a14fc2e710fd03360d580cd0255085e3ea87ed05ce1f92090c87510620b9c455401584d2005452f8b2715ce2fec064c0491c3d00565708bc508820482009c31519460054030800f0026010401e830d0192091c10b82bf048206ec1e284bf0a16047c2d782a3053e30cc6d78346842f0a9415b83bb09be018412387ef119e22b446488cd021e0e2410b40c9819200f402081bb186612d2064c03d0082004400781bb048e30cc36a846308be03246d744df837630ca00ac0150022003c37544bf82121cd415f44b586aa10c601e8041195e0044123852b134e158c4f5853b17ed0d46123843106a211f21fcc0e901420fe2248c491100910c603080d9048e10c41a9848113b212d469483f70a7627aa25ac24706a61d22243c32b0d4d10c61a980d71a520e12211cae5163a2c4c58889e3087e25ba20ac04100c202ac08543f5806a2b321f8c0310d150f5e3e0809d10c10ef63da88ac875322b43f788d10c1220d21bcca4f0e5a087c390437790ea220c3f287b510fd0da61d483c486c701843c6412f900e24a44968927025e24921a4cbe7189a0fa2090c121163d022604487ca82432d3c68d8a7a80bf017c09042cf85361424639427984e61ff2128c2511139097620b834883eb1e8c42041e58eda16fa0eac36b192a17ba0dbcbc1179629f45a886ad173d057e1c488ae826f0fec07fc55d0ab61ae411d84be81eb00742d58618819312544f5406b8bb60eb2030c0fd03ca03641e1824706ee04dc08a80610862108c0e8801d061a1bda030c137036e03d407f863d022a079419a860502020ef41e082b50786057c030806b062e31742b6824701960e9412e406b83ca04dc08a81b7066a181408080f501fe18f40ef858f02be10541e083bd0246032c0ea871501920b3c035415f856a31bc65c856b09be1ca418b41378202323c0fa801d01fe03d431e813702860ef41e081b701c6317444e8d3504f2057c0ad425d8d9621e2128c87905da20d20fac1e501b203d408081e5036e048c12383c1077a0f0c09b83351b46120420a80cb0c6a334c0ea816105f201ae0ad806b113907561b581d480d71834035876a837307d40dc886305d2215a0fac4b5123107961e081e501fe03d435987050c7907960a08cae83ab0f542ad89e883531f8c11f87d119c1067e637819f0ded064e46688cb07be20d2093c81d148e1fd208ec19309f902de21d832681030efc04040a182ea042a040c081061a1f6a040c4a10102051439e8313061a02dc0508c8712be01441f840b781020514121873d061a0c4c6d38065054a0ac4050827f03ea257c02881470b220ec408380b71bce27aa05bcd31016e0f3407381d50fea1bc446b88d903522244460893b0ba902de1fa811d016e049c1bc8802824f049c3c0884a816f02cc05b87ac81030f042698080823b241442288ff085e240a040c30d0102047415f859b09a206cc011849b093e1b4c1eb80f9020a05fc1b6875706d10476040859b057e323c1aa84c1054a008c00586770b220ec46788617061a090c2d78d310936127c1b686d3023a351c2a08362823b19dc30b84fd023a1a943a983cd05c6097455a41d5871620dc45e842f11bd0206186810703ca0ac415284870b220d545f782690982008c1d8810901f6020412886c903aa1f5c42041d5882a075400f809d149e1c2c229846d0cce19a431085e70d32285c5558b1e83ab22140ea84fb0c651b263d287ab0f061e84364878a824f244c12b8127061623f20f2c49f03c909461e682508d4b1a9443942e385da0b8c41946c7801e006c363460d94ca2a2413a8a6e87eb0fbc1f983f512b109e6412882704f209dc59c433986721d02157c60d055d18ce433863f0c65219e54280d115a121661df87da908f0ccc13547dd8b061f7240cc2ad1bfd1fae0628cf48fc3029c65646ef85ee337a249c3ff0ddd08f6249823c86d3024c1b4464983a2192238cc023048e1c621b8c2ab06e117561fa85d48fbb0e3467447db878209923d1c8ed07be23ca128c82b04a2220a3c3ccdf02fe054440946a5910a20ac35288828ee712f43abc6c70db91cfe5b3821b15891c765b7821b164d0f861f0886b10de0f7443344b7939209aa132c3b904c9096e12d86c5054212dc62046c786761ffa18cc7811b5109963ec826484a321d443f87e50d8e0942132c3190046099412487730741121e189873e8633092418c826500461dcc38e8269108e1f6c4368a47090e1d5c1738c950e2e153c012849511820f7c45f471d8e3a)) (q (ReplayFast.packedGroup 6 0x2e6401d8a710fb22c3402e8b43087a019c4fb82270175019e0148b99007629c401f81230fb22c345cb805d168600c416b8b890092044c21e836b0176089c1c1854d0df217b430182190b6217745ac8067142e3704634838d071e0bbc17e8be9193e258205dc113049100fe3ec8b0d00522e6402e8b4308a600ec5388049087a00fc1f880430b5a16cc30186691a4625a42378227055234cc5c280f316b100ee3ec8b0d007600e45c7403b82662adc3ec8b0d022602ec5c7803b15c104ce05d8b8502ee04cc5c98b8f00ba2d0c0148b9908a61f64586843d103e18fc30d861d0436180c2d18b59097612641548980826700a45cc8b9701762e143ec8b0d02ee01745a1845304d610f45c7881f0c7e186c30e821b000e168c5ac804d0976123c3798c6317220ab41548139026505de0148b990fb22c3421e82850c5d044e0148b990fb22c3421e811302ee067c31785e501b2188410b8ab6833f044c3ec819f161905de08987d9161a05dc0cfc03501b22ada0bbc269022600a45cc8b9702ee2e4402e8b43009e018406587d9161a10f406b80d901ba2adc05d8b8504d606e4026803d01d202845c9818116b21aac04a8252822700a45cc8b9702ee2e4402e8b43009e032c22987d9161a10f4538803100ce346c32d89710b5a16cc26186030cd2348c6c481130552070a0bbcb8f019601745a187d9161a05dc3ec8b0d00522e6402e8b4308a6018421e80d9156e207c570861d0b4602ec25d8b85055a0aa4099c34f102a357c14e40298052032c0cf8b8e805304cc0148b90833f1f64586805d168607cc0bbcdd114e103460688dd082672e3c0f98a71172e01745a187d9161a374469f80d10c362adc003804d06d62e4a014c05d168607cc53880490fb22c345cb8b8f088635e4570802901a209a40918ab7053e09ac04084d308f900ee01d82690fb209ac0bb85eb073e021409c40af9a662d6202ec0af1732117402e823b038e0fdc26984ca815f01741198b590fb22c34099819f015e086c55b82d702fa04f609e8294833f1f645868b89051209ac10c8872826701741198b590fb22c3405780f384320c345c440af8fb22c340578a7100ba08cc5ac8227101617742f8864b172603cc1b58ab681e71f6458680af14e210f402e823316b2086c1fa85e50b6e0772057c7d9161a10f402e823316b208e411380bb170a00f4079826904d602bc55b829104360fd42ee85df0be2168c105841108de143c0a0875881e701741198b5901761f64586803d087a08e40798289015e2adc10d828507e903ce02e823316b21f64586803d047221cc10c821b17122adc057c81b01b205dc09c405d80ba07340798a71196e252420d8425056a17d202ec05d03fa03cc5388949015e13bc3ac80bb170903ce0fe8b990fb22c342d78b91015e202c50d85df019603ca057c0af156e1f64586821f043606bc5c48b5905a60b5418783110e6d017602e8283033e29c409982cf1291017602e8a7105622522141c19f14e2015465b8c6b03f6106c21282470562356c252419f84d207f45cc87d9161a0a0c065819e850709a40fe8b990fb22c3450b85df01e7168c079419f9ade067a0eec7d9161a00d40ee8d6a835f1f64586821b19962d62079c1fd17321f64586843d0b5e03ca02ec26903fa2e643ec8b0d142e177c2d1843d0b5e0a0c02e80f3972219fc12440af81e6206c53881fd17321f6458680af035e285c2ef85a30bca16c42ee8007006210f45cb8d7d033d06be134811586c62152057c7d9022a0734057826b02f205cc36b8579052e0cd42f440af8fb22c3408a8b8902f205cc0578b59043206bc1448872835f21cc15886d681e7018402080f3010e0b8c30b40f381e601040e681af02e615e401582e3810a1aca079c06101e6088a16bc7d9161a0a7c1348ae1171d0a7e0be83630bd504560fe8b990fb22c3408a8a71087a16bc5c8830f009605f414a8b8f15c235e413480cb0bd50a560308598833f16bc5c84115996e206c4a4830d083604540cf41fd88ba07f426981c70996046a148c07f00fa2e4c2be8b5883e70d446c241dd81a22e5a05dc14503ba02ec03b41dd810202ee1a88b9903e601bc0368da701ae036406e830d161a2adc5c4843d043e02ec0ee82858bca188410bc81f171d02ee00e806104d202ec1fe41f386a22e6403080cb171e10ec6d380d913b20c345868ab7048234c45c48039043e207c4cd8b588373114c31580070b52179c33081f303b60aa419141978a0609720b3c34319ed030e06185e8829f12e4159412b8626038a090c1b902b62032009c06100260ff2066c36106d902ee0a78d5081730c3402ec05d0172091c46780bb07fe004c0dd8061019603341208bff10f204841c488c9017a30cc1fe872303122f9c1a4805711961c4c1d283dd0aee15cc46986190ebd04861e683490cee34c2066c05d01aa06ec07484148173017400981bb00c202e407480cd07f902e606a80bd0172065c0dd824713d630142438daf01ae0ec43708354817701740098241061a2ffc2c888a3112221fc0908197017202ec06a8649174a365c16b82e3118208145548aef16ae09d438e412180ba018400981bb01d20ff41868591119a033620a863a80bb041c12082bb05620a0c1528061048e0c5402e87ef119e223441a88ad11a20c2c25581a3021e13dc2c383710b22) (q (ReplayFast.packedGroup 6 0x1b6215824700d901a61238069085601b61df8c2080d3127422280070642190c36285d905460efc2228061048e3084227845b1bba09fc218897e809f174412383bf0dbd01363ba85af0f362fba006c1bb062d001e05c80071b4e025c006834f162500360038083012e00341a78b7a801b001c04b800d15c209d41a78bb2801b0d3c5d34007812e02bc0038da715ca020c5a08b4d04ea2b845a3400781b2025c0418da7000e2a3c559800d04ea2b0a006c007012e369c06c8838800f0cc46d38083012e0d44032800717062bec00680cb00f6325c5aa400d806a2dfc198806101962df4675807f04aa01341b784c30c5618a43f885b90c6e18c404f839106b60f7c09640078662369c04180af012e037406b806d00de0d44034807b0662018403e80070f0a1622003c035009e071418e80071a7e2ebc5d4807f009a18ac2d485e7049e0032003c0350c36188c00386030bce306c026839d176a363c3178d0f043e09a414583f9173901f658b8b11006e024a03dc48f012a12643e98d3d1b3501a603480cb06a2025c6d3807b1636275c0c0407b80d2032c1a88097015e369c03e8455038a0c741988c97163a10e426d811701a200dc40f84230c36082420c406980d20cc403d80971b4e0d4405780d901ba035c036806f15da018406587090226046c570828b073a09a41fc407b812e369c576863f16b901a66d3809701ba035c036806f06a2032c00e813315da2d8c5ad821f04e201a403d80e9005504ce6d3809706a2032c0998ba3192e2c3a099c2c3043a020c06e8e3b05b221da068c74f022d020e1a7808281272c6c5898ae5162a10ec1944083810601bc0e8806d01ae0374078802b012a03641b64083815e025c036806f06a2018406c824b1b4e03440e880dd01ae03c4015808303a203c4015835100c2032c08b81130516046c1ce867d02ae024c410839310a5046e08b811b16362c4c572843b0b4d046e4eb8d3f03021e4208bcbaf1622325c5ae411382262c6c5898ae50876343c6c1881e8227275c69f81810c362cf47148b5e81072a3c55d8aa7153e2ae40418d3f157a186c04980070c06306c687839d051619f2068cb1716922ec455f8bb716c210f401a804f00fa086c56681f10bba177c11580070c06168c60d8d0f0646189c27c860b0f6502be068824701ba090405740d1839a035c1238241196e106c213833908ca109407f8dae8137140426e82d5059a046a04bc3bf00c2036412082a501ba035c036806f048e026c0688d5b1c2231743ac875b05c20be414584330fce1fdc3f487d50fda052410281130bfe08b44d281e90fe21d8c04b41138bf21844163826d0441034604d806104820374036806f048e1f9c3fc87f70fca1fec08b81130fda251c068411380c21fec3fc82410fce1f9408987e909ca0b8417b87d502660ee43fa4133834e0f8c206411780c2091c3fb87e709561f9435f82a50b3a0c5c3fa85690ada0fbc06887ed02ae0b74101849905ca1fc44d283890bfa19b422640d18b0e12ac174853301a214541c3411385fe0bd43ea87ed040a2fb4086c5910fe9026e15280dd00da01bc123809b055a0aac08681130266045c17f82f51066230c43b88c70ce20ee4460411781b2090415280dd01ae091c00e859d062e15a42b681391186222c45588c1022e06ac3bd8389012e22f209cc2a50b3a0074123815703820b7444488b5116612640d5877b05ca057a099c09b055a043406c889b0dde026c1238de900c2037415282ad021a044c37f8759105e19c41dc88a28227356c3c48c5c821b026c15682a5021a044c6ad8e11105d044e086809b055a018406c824101ba01b40378247022614cc2c0813902661d646f4888709560e1c4a38158826716042998241048e041c36d883f105620b409984ab070e0fbc0acc51501a104e61748759020e20aa089c0610e3e1bfc08988428267036406e806d00de164441e811385fe216a086c2a5021a356c08982e705d62212089c24701360a940868d5b077212c406c824101ba035c036806f07620b0415582a502261c7c47c88b911ea239c44b811709ea12ac01589ad11de05642eb8367092e0f6a089c3070a66044c440887110fa21fc255857e822714cc0a4811311e2224c1ca86151991044e338889111c212ac1f984f501a10436030816301ba035c03783fc8137018406e80d700de044c0b183fd0136044c0b18241054a091c6ad88f7112a220c47d84ab0b06345c2c887cc8137091c47b811300c20a9406e80d700da01bc099871b118a055c071810d0272026c37f41398346019409485c70ca2170c1dc88f28267044c0d1816304820a9406e80d700da01bc6ad871b118a22540ab82f50956167418b88f30f9a15a42b68c9905b60e24078875711b9025e6548096822f008412c811707da181c2b5867a812f00ac36e8365012e2822089c0d90226231437788408227090415282470e3623dc44a88831082384447d858301e6164447983dd0ba623b2079c4ab1a2d034629985870f7e19b434684c50a36154a05dc1ab02d102be65b8c5d1b5d019e123808080bb1b0c046403f8aa2103a01dc441006235ea014c7d9161a01745a18b97007629c40148ab701a22e3a014c03f02461f645868029173201745a18453007629c421e82d71712019c260846d13ee19a411385e71016086405740678052) (ReplayFast.packedGroup 6 0x109407f84270fb2044c12082330b22227c4398797114a228c33a83cc84431ee41c2849d0946164c069408f811e181210dcd3712a9085e15280851c11084e3b2857482f705d40bd80e28417039416883c884130a044e4408584f60212019c037006600e4526420381d60f320e9c149040a074a0ffc83f106e1e2c41e81fd835a05a20f9c82f10e61e5c45288a90f3e22820f8c8a30f2e227c20488a483ab14b434b8501064903c626b8434804307541e4802101e208d410741dd810238420eac237194107464a382568393251c51741c5928e18920e1cbbd163209d45c041b98f32009a0d7c247008106a621f82fb181218742098662834b091c026808683131b4c1e9413d8d6204f40c4851b1b2a36920c4cb37043636545bb413d966a086c6ca8b74822f00f41ba800718d5034e279811680f3233446988cf00f21e7409e80d31176062443c8a49020e22720c4c2f707ba0624465836b0ac1034e09e88cd00f21e740d6876911a6034c04c851f0a66234446788cd0c9e19e443c82e90aaa0e8c0c484e505fe22720c4c3dd0312232a09ec0790f3a233c46988cd106a203c43c407991a2233c46988cd09260fbc03087ef00f220d42e18deb0ca2193444e85c704822234255813d038222b43e38180827b234c45d84ed0a221efa03cc8cd034a22ec43c88d300c21fbc0d588cf05d204f403c817982f2232a0d2c0610376233c3828153027a02f439881b081a7234c46780d3111a1a1443c40d3848223343ce81ad119e234c43c82e90fba24cc4648cab119502d62dd8835119222ec3ce81a5016a05242de80d2833f03042f44181834628e2036cd3d093201b20bcc59f06c236620bbc43b103d05ce2d7875482cf0a0448d41618a3636220afc24700c21fda0aec00700e1056605c808082af17c430084db039105363838228827b23243f780bb119903be123825f19a60984077851682730a2c157407b8a6a01ea099c059193504be0038470825b0d44340412b803a1baa090c48b04cd04760d98786823714144004117839a07fa089c2690e1d042e29887ba811b023410940f98b0e160c4ab40eb848203aa079cdc11b1903ae24c8d3306d9036e01583c481ab176c32b83c481a3081417382ca817f160c07940af95322bdc10e8d9c8143165c296409f800e091c6b1409198c636442fb8091052e04aa049c71115b5022e0458b3508762ca2045c43d08862f62043c0690d5d02161368028810717cc59b40798a620f7461f406b8fc61f441a281a8808316440204063961e2b845cd404180c6185c03588110082088c09e810b04d2057464480790942056c2fd871680f3018c035881110120ec4040807909a6027a03cc063012501ae2c880630c2e04f404282e10142021c64a80230106010403c8223021601ac644808b015e0a2415282b1049202fc0f483a8815f09fc0b3874a810b008c0318617027a021c04180410446042c644859101160ec40574083894602140ea813f010502be13487b9060221b2045c063010e01ac0208223027a042c1e2830104c9021e2c8806b1872018c30b813d015e0ec4045806b0082088c085826902ba02144048079010e322401180d10f72342c36e83690ae6038c18980d5027e0b7409040d5861e0a22068cc89014902be03580630082088c09e8023078a02bc3b98248815f36bc404834b18260d52035c0630c2e022c0208223027a042c134815d010a202464483bf07760ecc40b87b900d602960ad871680d7018c1df813d0082088c08582bb00460a342518df1008e018c09e80410446042c15d84a3093a01e4644830100460a2430c8c7704b60922031cc89004601040be810701fa03e405387df0b22018c64a849d0942128c05087ff00d61ee41e286190a6e14f4387889c80c7018c0bc81730046029c2f4857902fa03e412980270102164402087df01fa041c644836b0936127c0aa806b078a14ac052406b823201aa052c49f004e02041528023076614940978095084e13442ca8dfb004604742fd8272812b127c23482b280c716440bc81730046029c2f4857900821f7c0be80f904a603f40838c8906d607bc0aa80a10e92018c0528095070102963dc80a504e609f415b89c8814b249c38b4063878a1cd41ce806304c61ee4139892708ed02861df8264813f0d5401384670695025e2838868812b008c0c8819b010a03142f4850c812704f4609408389c6374a03fc7fb11720aac47d407d87361ddc2b680bf049101ee0a683d080df15b42bb84cf0dcd01b61bf823d070101a629385210dcd017e02f8a5d16362c442028ae480bf275c31f8a730d122d1a027c0eb014101362c9800c8057004c00383b1002a15742ad8355082e06ec370401380260c342a780130aba156c00a8007093a128c1aa802b039a0132015c015000e0d5419883b106d6128c24e83bf00260b8404c80610056091437a87010e1a1c6c35f8205044a3552015c0ab0152029439980d501b603a4003835500c2017c31a83351b260582009c0db18ba164c00380db01aa007400a855f0946029405480ab06aa16ac19e802b01f6004a00ac593009e0ee4003806900da0c8403780a501520d341d883bf00f614dc2ad853d184a01f43b080fb0dd609fc152801519cd01f603082bf001901ee12386de80df001c2228247069a0efc36f844f0a7637744f581bb08e1)))) (q (q (ReplayFast.packedGroup 6 0xcac00a8bf68057069401580d081af007422540d1888a091c037cdaf00de25ac1fb8c2080d7204c03540cf80820db2066c45b08fd030e030875a811f051404740b185560602042c785010a2742050c0a1014f1234353809e81430dfc1df85730ada003436f8354813f00341aa409d99560d84241814f0491026e1a78026812b36ec43c4093876221e2048c8cd077a1fba044c0a7047d020628d8b3680ef0bc40a54075848e02c2039c43902c101c6247809080a70adc04d405189120482027c269096d00360408141025a014403b8247048200342778a0b0b9e05cc65b80551b5d00360a0805100ee090406b80dd048e01d4096800d0e7202842cb8dcd08e613fc33e8ddd016201dc123803d18aa07b4027859105ea027c3a188cd0fde06ac0a6400d8282014403b80dd01d6091c0658075022636846d3803d0c7204ec62a81950b220f141d6856b0aee21e40068073074a07b40588da5012612b403f83e3107501460a0800701c21cf40118da700ca00f408b807100a2014c2c8809505c20c3c0f68253190e051c35e83bf04d20c0417a82810536049c07387450112369441c809d019e1f540e88830812b0504003803d00e2014408b80e10e7a008c1a7812d1b4e030c64383bf051209942cd84d112be0252061c11d00f9025618b826f031a27ac1ec8571012902fe14c80e281670e5c69487490a421ae2056c0ef0f8102060a2808f000e0202047c0b900ed0226256807f10ca20ea03dc5430f71005e24183cf073236bc00b405780ae16444794067839e1b3c0c3816d0c9d015e03388fb00ae210403d88f7048e1ea4441809d05e60ffc3e68243112a02cc04488c51476063c2e54089811e01ec47b806711f6015c42082470f52220c04e8d2d11ba090c645807b11ee019c47d80571082091c3d488830b0a1b94044408f80f623dc03388fb00ae210412387a91106027469688dd0b362344259858504de0acc35184b906c223b2044c6a311d901ee03388fb00ae210444182f30b0a0ffc3e681a7033a1dbc1c481bb11a223740978241000e02f46198089112a026405480bf02e22314476859f06c21b943f5857a80cf220c03383ff094223dc02b8841034e01ec0fa869302d2237203dc4a111ee015c420807b0f52329c17082ed114e1b3413288d080f7019c2c982f901720032033c8c51106128447b805710820ffc033876f071206ec46888dd0482001c6978895186623b404c80d080cf015c42088c511060b9c25088f707fe02b40fa853b00ce344c25188a703c2023c3d48a29112a01ec25088f700ae21042148882811f220c4628241112a083c102808f15e62d8413d8b76815b015c420888305ce05241ff84a109620d7203dccab11b9019e29d86a080af220c1ff805702ea1ea43b7838b11ee2374033859b1c221ddc121816b11f60b8444a88c51952081405680cd11da0f7403d835706d902b63f0839f0eed015e02b810511ed015e07b88fb1c2202e407b88fb0606009470885930b1613040d9871b0492015c0a88153014e128c2af80c30b55029e11b82150a72039202bc71b02fe02b40538659054a1c6c071805702321fe408888e481ef06a444a82410f5206b4441871b02aa326452484a70952229c46e80f702061d5c46841558f5206b41ee88ed02d205541b088dc8353220c34288c502a60bdc0d48d530f5106a615e80990ddd05d612388f70712234446e800707c904160d4859b036604140338316820b04140da8247036605d422380670486009c3bf85af0dae0d5439a406780ce23420d4c3c111a1067617981a707c632642b2884c827727641294011841e0fa4008801901aa261a09ac04b1a9d023e102830d16d1021604287848073023c01c8035159d023e2f08b2880af04d409d80e2805b00b4019c0330f9e29840178a92805b015c003802d011e12cc25e8248811f001c01186c701aa023c1034057828201dc62a835100ae377405c8472831f17f430781d282bb085c0e1408789a6021a05ac59d016904de2d78461070902be6ce80af0432087c558411381b201da087c8cd0d1e234a077c95712a22184407895481b7146c0d440d582ba314a05dc451088a02ec132847501e902ee62e8191017634a423e8384817716743dc8445008e31740c7847908d638442c98d25063614f43ec83ab04fa07fc3cb8873013a07c205ac4a3016a02c424e84510b26008c35a8264816b015462e80b100460644124849d08a2164c06a872f047e039429e80f28163018405c81bb1ab6384405880d70acd02c605c8d5b03ee0be470885910376090403080550b260a7c07580df130e02c405a80ef00c2044c06d87d5107a02ec41b40db81b622cc3fa88c109d60c2408781a302920722089c15f114a224c46188b51102081412682a716a9036e0d3814d02d21d343f888bd115e0c1c0a4810f054e072205ac0610b9e079c06d40558b26073402a8241017206ec0fb8e11026e1b8c2914055839a164c124823b016a015424e84a30402044c2d540b5833a127405a419d8226092205ac249047607342c984a301a606742d5847b016a0c342af40b58b26092411d8c07047238442a7855f05c20d5411080b483ef02e4026411388ca109407f82410b22044c42c87b88227119421280ff03ee1f6412082330b2211740898dbd0d9a0ddc02083cc822711942c981a10a7a) (ReplayFast.packedGroup 6 0x168c2b78ae30c3e19ac28d8055160e26a4134805d0fc601cc580405d98160ebc1d980c300c9016e57f8b090052005457d843900aa016c5468037065e18742d1856f15c6146c235805d160a000421083bf07720f043e2811706aa0cec1b283610bd20f8202ec36d00b70004020405580aa2a3400a8afb15fe05dc30e85a30982102c28d802880ab00541b58aff16062c2405b861b0b420034013899115d60d7c5834031878e36ac0cc83df108500b62a283c4800700b40018b71091e2fdc2a780f28007000c5e0802d09a600f40e3800d006100f622c84570d7236ba018ca83002a2eac3ec8b29005a2f6c01d85e30cd6143c13d844109a601a42a584e917a900b65ea8015005a2eac3ec8b2917b22f6c13d84cd0bc619ac26c8966805b1f64594803100722a0c06c8040800700545d587d91652086413b8bdb0006152c0168bd90dd21c9c50c402d800600545d587d9165209dc01684d30a962f6c00a8bab0fb22ca40318a830e4e00ea016cbd70fb22ca410c8bdb088200545d584d303ae17942db85dd0be2288c440802d17a60dac5678039014500b60fc864b058a12ac02a40038fb22ca45ed8441002a2eac13b821905c200f42698bf71b5e12140018b8b005a11fc01fc0010fb500b600a82e101da134c016403d8fb22ca400a8bab04ee2f6410c8a190bc619ac3748bdb007e2f5a001c4db000600f466c40558a26146428d81c480a30d543ce403d8432055a016c739017601445fb40258dfa1d441a68d3c803f03140cf40158b220564012801f0172092411c8313002a00f414b802c807b007c0128071017200541248239062616fc02a8daf139e00b619a81ea802b0094186807117fe005401e402582b2007c00888cd0b1602e43ce80151b72194c3378c3b111a06b45ff8315061a05a411488791192129c69e8383018e1f441b5848d06ca047467780250e49007e00f8015028600b402b82b102b20242016c2bb003f050c00a84d109aa2ffc01681af061a130415b801f0d82017413c402d802a13540a18159005a0fec5ff80b9057e0f141218313061a047c0468041007b0f3443c402d8a4a36cc1e2401f8576017a00ac159017217ec43c801f00ee0d841b584a117fe0c341218c8b0029007e43c807f061a01dc26a816f093614a43ca808f028613442608bff0172022402d81af005a0aec00f8379015e00f43ce8251041a1cfc332405b9bc603046fd805b02560afa044cdfb02360adc159833f078901fe05c85fa80ef02e43b440258946034c012854f011101d6531821f14ad01660fd8059026d019610d87c080c704b41a985c080bb018c0df8243056e16541db85250e06017435b40638a4a018c0ec806509a20b7a032c2430421018e15283bf0dd9017e008859500be090c269800d03aa009a02fc30d007b00440d98243035e0d2400883bb035e323c1df84a10022091c43c83cd0bf614fc00ac10f0e25004600a88f90b2223c400883e300c6015c2e1864f0cf200f42ac88a4807b00f408087f6807b1644478801511f200442e186510b8e018c02b8deb114a10bc03240118022041c41f401180c6015c4528011055a017a008c881002a23e445282ef00c6015c272859111e200443d381ad00ee1fdc40c83dd119e23ac03a8359007901d62c8801100e901de440801511f22294177806300ae00443d3859111e206b403b88eb07ba147203bc06300ae005447c88a509ca00443d3859111e206b41da88e306b21da403ac09d0741019e1f18066802b0054031c3bf119d005600a805f8fee0f04467403d8762238a00ac015119e004418087da802b004409188cf03ba16444788c8700790046008883f002a23e40af888100be018c47880b90e72015c1208deb072a224c45286510c9a171c3078cd100cb230c0e080b11169018e02f80b90b39017e4408011107e005447c805f07c61644478405f8022017c00a88f9107e0bcc03185cd0c9e01940de88f080cb057c008883f034600540c588f880c7004417a88a50482057c41f81a3002a23e40dd8d1f00ee04c40c2814711d602640de854711e20c341888deb0e6e015c2e1831f0ca20a9c2e388b5025214041508065130d017e1208893002a23e4008883f02be068c4618cd10c2619540de869d11e10046030801105fe1c6400583208023005447c81bb02be018405c87391102090444980ab0dde230c00882e9040a2d6c0838de8802b005441f830303ed00560fb801502c60184005804f8376018408a8c3300e900f61df83b100ae37a46a488e2802b02e46ad4013883a10b42468770801700f406a81ed0015000600a800706aa0ec405c81bb01a21b8405c8015000e0d5406881bb025e0ec41df83b900c2091c04c836b015602a42578c89002607bc06e83170ad615a42b6864505ca0d2c0008147009e018c1ea805f138e12b4179807e80bf091c065873b0b12017c04b874711ad018e070806281bb091c0098421002a322400380b906d60ec41aa84af015202ac04c81bb025e0efc1dc806101ba191408a82e103760184123826905ea1d0c37587eb0002051c070873b0b120a4c07183e30712237a071c7f512761712070c4ad10760f9c03f40dd802a0dac00383b106aa12bc0098311048e10840f783bf017201842b88577074e190c09f829a81a3091c2318daf08be1ae4026402b84d2211a00ac02b048e)) (q (ReplayFast.packedGroup 6 0x7420f8015139213bc4538ae1008d0006047801d0086107c19982cd1392111464780150026004427785910082015c00080470107369413d8082811f004c252848d00e901be0be836c8087004c02183bf007d010e647801504fa1674021401d8b22323c0098015010a0072021c0130022010c49481fd1245007601e8010800b0014009801502ba01ba004c003002a02142c48ae1003a2cdc5748009166900f644f803d03fa228a046c0130089022e00a819118b90226023807a8063248448f89010062203c4274081802612943e486fa805300a4469407f802a11cc1c2406380c6245a023cb3501022c5a01dc17b07350006000803a806b000401a40238002011a00fc023003d0096000802480fb00041d0402d804600b203dc0010159005e011801680ef000403d40758002033a039c00109e101c600080ba80df00040f9406d80460622020c001008101a6000807c80cf008c0cb406580461632031c00107ad018601185e880bf008c3ab405d80020c6202dc00104c90166011869a80ab0004109405380021caa028c0010ed1013e0008808809b008c2d2404b80021f12024c0230b5501160008248808700043d8403d80021e5a019c0010f8500c600087ae805f00043de40238046000600a8000800b00c4477819911d10006006802f048e06f4002800109be358a017c1bd0002233400281bd048e00440178001106a02642c58d63006630b40bc403390f200bc41a82e105e60134469402f805e06f40028247017a00046b1402f801a06c2014c0050f3a20d4466806710f1002e00a8013001609242ce803d109208dc014806d0bde0cc43e98c3d005e21643b4402f844e00542ce8013002209a4017879310fe21d46dc86510c821a5404a887c805f0054001808b0066010a014c015001600f40098249044e16740088269074202d401d8029059200bc21b8003008706dc1978ae100ea186c59a898515d100f600a80130b3a092400887d107420f3401dc79310f607f443f400b802a00041238005001a06ec2ce8c331ac5001e1df86a8800b0054120800b000a00ec0008007111a04943bd80428017002c0e5800d064201840de87e5007a00ec03080450ff606743ea404580c21fd201ec00b1ab6323a005c00d00c2002c01e87fb1ab6013a01ec06100161f5403087e500760674086400b80c21f94002803b051e1fec055877d040500160008879001a29d40658005162e0144001836b088626646bc8b4900961a0c5d8400581d62d840068a75048e032c0028c8900062d240148049043a2e7c0598bbf1af10016120800d048e00140dd8d5b191236bc09980de800f000400a800b000e018453a87c7008a1ce2003c00701b202e401e8879008a369c028404590f200ec03087790f8e090411782f5008901460758da4807b001c06c80528017002c028803c80a721e46d3820280a3001c158803b10f209040e08d5b008b223445d868511a500f6001800b007a000443c403d807a29f41348ae114c603ac536821d191200da01ec26915c20a1c531400b801600f4000830d14ea0c44120803b00c221e4446875d00a629b410288bb05f205ac4698835033a010e2c888cc801700f4030800a807b00f400380d90d3e080c43c403d802a018439c8a7500021d7201dc247002100d63c7838f10bd00861668020805f00d40178a62806f004c014c0150076143c01e863914ae00dc54a8abf15be09ec01b8a95159e110c01c80290086076c55185e302722fba01ecad70076143c01b8a95005200f42958adf157e04d452b83c3025900f656b8add159e00dc54a8443007200a462c800d14ad00ee01d8045090200f2022c34d007b015c00a86b0807700345678ad7006e2a5401c802914ae35cc2d986231a7d00de0f18adf006e01145ff8abf15ba036c567403784d2323a014c03717fe00a401b80450d6100de5678029152a005455f82ad15c100a60068a570fb2005454a8abf159e110c56f827b0076178c3358adf13522b62013c013089232c2009c029048e004c01e802706d600da013c015001a009c1b6859b00a2164412385fb0025014624d84a1093e00f41238023096634f41c2805906c206440cd8050806f37ec01b404782161f0a01bc5910bf5004e26a8037008e00f425983850336064469e82470046004c6fd849f09420d8402c8051802a1b4c37b84e10a921b4418b4037802a00da023c00d09a6005401e8355004e07a412388c900a2128446980470b7606d446681ad0a3e090c32682311119011e46985910486233441181ad0aad00f60068015037100de00680268053134c04f80150136134c3cc809e804b1edc36c8880803b2bfc00e8b0b004a0d4452d8001088a091c0238ae30052032c0644025803a2c2c269844500de033c246802900aa152c011801d16160dac5468aff006e10fc17d861f0cd600f428780250aba18b2012c029002a0074585854b00aa033c57f8b0906d62a3401b82fb0c3e191c31185b9160a2bf4144826b0146059457583eb10520ffc012403d888a0054273840f09ae09ac01e843480ab00742698b0a803b2bfc02e8001004610ec00a8055094612742a58afb0052007428d855d0ab60c9c30f861d0cd6168c27380f1034215bc571401d803a11ac014828904d616346b84055960a016c02a8afe80bb2c1402ac029002a2bec21c83270c3a) (q (ReplayFast.packedGroup 5 0x2c003895312962174351802e801f002c0c9400d81260012005c107000100261d88004800f0054000830118ba06442c984a3000a035c6f28016800300140038013000212741d884a300120cfc02483410b26007c0334009802601cc00040078002004c003833701410016004801b000900263ec8009020e002c020801b0026029c1b64009821203ec083800b00820efc009803f069a0db4004837b00bd002e020800d04d2006c00a80fb021204041e2859700421a5c00787e304ba002c00c808d05ea01aa010c0130e91003e00d800f0026008402c807e8043358c052401b8036005c2ae84a3093a004c2a780f3008a34f406987d0803f12f4022401b802e006c04584a3093a005403280f5192a376a00dc015003611441e2401b802600fa00bc0010026005400b400f80260054022800f1956000400bc30100e202d2007c013008a003c6558000801f005c009800f1bb21292007c01b00260114655800f088a0026009809f18f201f414080088037004c00782ff00ee00a200bc4491846009a007c0131b5e003c692801702020f12007c013008a32ac00f8561002601146558daf001a021c0098045002a0db404f80f30ece0d2c007801b00d2013a00fc01306d6123442884a5013e11240068c790015005e00a8597062e063434b83d8800b001c1df80010026001c05081ef191e0d3c19d834d007e0c3c03a83cb06ca0d841be8061000a03a4104801f02ce02fa003c0170776005400980171b5e0084000808d1a7a279400381e70b2e07940b58028800f000400b808d000e34f200fc3110415005e44e80170042005400f8c8f00de09f200fc591002607bc0008015091a0d941b584a50dde03f4224802b005a0c4400f803a802f008400987490002005400b8383018e0d941b58081006e1124031808504fa04f443c40178042004c00880f903de000400a8591006212ac26486730caa00940198be502b61a4c182802b0892005a019c90709ca01ea012c953080e218a010c5910026014200ec953071e00ca000c001002600742c88d62803b008400e801307820efc02d80410cee197c1824021804200740098001002a0ee41e083bf0306014c02a804b00b60ab417b80f3004a05f47164025803a077c0134021802600041dc874c803b301c009807d0003010c0008303008200742c88013006e00f4012401d803a010c0008c8f000603b4023855b0aba152c009849d00da15dc07f830f004201041b68039006e15dc009801500ae2c5c59b8ae9087e207c30d861d0c06168c2b78b350922013411384d713c61aec598850f069a033202bc0830c7d011e2518001991e023c22280010006) (ReplayFast.packedGroup 2 0xb2200240008013000e1d22000c009000e004c006800b000209a400280150766003c6ec84a500ee11240018ae10111003e006800f000a0ed41d9800b000e004c008807b01f2005c02e864f0cf201e400980110016001c20084c7006a007401182b8802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20737 : (runProg 6 (evenMask 217) (s20737,get4 s20737 0) p20737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h20 h36 h74 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u122 := (R u108 (R u106 (R u74 Z2178 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4948 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z6456 u98 98),(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2475 u44 44),Z3553⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u74 Z1320 74),Z6836,(R u74 Z1320 74),(R u74 Z1320 74)⟩,(R Z2698 u84 84),Z3858⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R (R Z5317 u36 36) u86 86),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R u96 Z1539 96),Z7218,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u127 Z3051 127),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R u15 Z726 15),Z5956,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2025 u104 104),(R Z7574 u110 110),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3265 63),Z4733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5051,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z6540 u98 98),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,(R u113 Z2528 113),Z3639⟩,⟨⟨(R Z270 u38 38),(R (R Z5230 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1392 u95 95),Z6921,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u118 (R u102 Z2793 102) 118),Z3894⟩,⟨⟨Z562,(R Z5472 u36 36),Z562,Z562⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7241 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u108 Z3105 108),(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6064 u98 98),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2204,(R Z7639 u110 110),Z2204,Z2204⟩,Z3318,(R (R Z4778 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5071 u20 20) u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z6652 u104 104) u122 122),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,(R u49 Z2550 49),Z3719⟩,⟨⟨(R u79 Z341 79),(R (R Z5254 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z6979,Z1447,Z1447⟩,Z2859,(R Z4058 u86 86)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5701,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1809,Z7320,Z1809,Z1809⟩,(R u127 Z3163 127),Z4356⟩,⟨⟨Z811,(R Z6220 u110 110),Z811,Z811⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z7690 u98 98) u104 104),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3399,(R Z4866 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5155 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1283,(R Z6754 u98 98),Z1283,Z1283⟩,(R u113 Z2633 113),Z3793⟩,⟨⟨Z406,(R (R Z5299 u20 20) u84 84),Z406,Z406⟩,⟨Z1500,Z7173,Z1500,Z1500⟩,(R u113 Z2956 113),Z4132⟩,⟨⟨Z669,Z5834,Z669,Z669⟩,⟨(R u102 Z1899 102),(R Z7427 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3234 63),(R Z4576 u36 36)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z6312 u98 98),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2358,(R (R (R Z7819 u104 104) u105 105) u110 110),Z2358,Z2358⟩,Z3491,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4971,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,(R Z6480 u110 110),Z1027,Z1027⟩,(R (R Z2504 u104 104) u110 110),Z3578⟩,⟨⟨(R u65 Z226 65),(R (R Z5209 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1336 u122 122),(R (R Z6880 u110 110) u122 122),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u118 (R u113 Z2727 113) 118),Z3866⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z5332 u86 86),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7223 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3062 127),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R u15 Z738 15),Z5984,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2038,(R Z7587 u122 122),Z2038,Z2038⟩,(R u63 Z3270 63),Z4748⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R (R Z6556 u98 98) u110 110),Z1141,Z1141⟩,(R u113 Z2532 113),Z3645⟩,⟨⟨(R u102 Z286 102),(R (R Z5234 u20 20) u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1398,Z6935,Z1398,Z1398⟩,(R u63 Z2814 63),(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z5547 u36 36),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7250 u98 98) u104 104),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,Z3115,(R Z4268 u86 86)⟩,⟨⟨(R u15 Z763 15),Z6092,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2224 108),(R Z7644 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3328,(R (R Z4782 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5083 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6700 u110 110) u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u118 (R u113 Z2574 113) 118),Z3747⟩,⟨⟨Z349,(R (R (R Z5269 u20 20) u36 36) u84 84),Z349,Z349⟩,⟨Z1470,(R Z6988 u110 110),Z1470,Z1470⟩,(R (R Z2883 u24 24) u54 54),(R Z4084 u36 36)⟩,⟨⟨(R u15 Z621 15),(R Z5765 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,(R Z7336 u104 104),Z1815,Z1815⟩,Z3175,(R Z4384 u36 36)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6244,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2300,(R (R Z7714 u104 104) u110 110),Z2300,Z2300⟩,Z3437,Z4896⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5187,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1288,Z6768,Z1288,Z1288⟩,Z2645,Z3800⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5303 u20 20) u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1509,(R Z7181 u104 104),Z1509,Z1509⟩,Z2987,(R Z4152 u36 36)⟩,⟨⟨(R Z693 u10 10),Z5859,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1923,(R Z7437 u104 104),Z1923,Z1923⟩,(R u127 Z3248 127),Z4648⟩,⟨⟨Z917,(R Z6328 u105 105),Z917,Z917⟩,(R (R Z2373 u38 38) u42 42),Z3498,(R (R Z4923 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4977,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1071 u86 86),Z6500,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u49 Z2514 49),Z3591⟩,⟨⟨(R u65 Z237 65),(R (R Z5218 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z6906,Z1366,Z1366⟩,(R u113 Z2738 113),Z3875⟩,⟨⟨(R u15 Z519 15),(R Z5339 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z7228 u98 98),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,Z3073,(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R u79 Z744 79),Z6020,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7604 u122 122),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3293 127),Z4766⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5060 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z6580 u105 105),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2536 113),Z3665⟩,⟨⟨Z300,(R (R Z5241 u20 20) u84 84),Z300,Z300⟩,⟨(R u96 Z1421 96),Z6943,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u127 Z2837 127),(R Z4012 u36 36)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z5563,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1765,(R Z7258 u104 104),Z1765,Z1765⟩,(R u63 Z3127 63),(R Z4306 u86 86)⟩,⟨⟨(R u79 Z786 79),Z6184,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z7653 u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3357,(R Z4816 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5110,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1239,Z6719,Z1239,Z1239⟩,(R u49 Z2597 49),Z3760⟩,⟨⟨Z366,(R (R (R Z5275 u20 20) u36 36) u84 84),Z366,Z366⟩,⟨Z1480,(R (R Z6997 u98 98) u110 110),Z1480,Z1480⟩,(R u118 (R u88 Z2889 88) 118),Z4104⟩,⟨⟨(R u79 Z646 79),(R Z5784 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1854,(R Z7346 u104 104),Z1854,Z1854⟩,Z3196,(R Z4432 u36 36)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6260,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2319,(R (R Z7729 u110 110) u122 122),Z2319,Z2319⟩,Z3458,Z4902⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5193 u20 20) u84 84) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1293,(R Z6817 u122 122),Z1293,Z1293⟩,(R (R Z2672 u20 20) u36 36),Z3830⟩,⟨⟨(R u65 Z449 65),(R (R Z5307 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,(R Z7192 u98 98),Z1519,Z1519⟩,(R Z2991 u42 42),Z4180⟩,⟨⟨(R Z697 u10 10),Z5867,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1984,(R (R Z7446 u98 98) u104 104),Z1984,Z1984⟩,(R u127 Z3253 127),Z4696⟩,⟨⟨(R Z940 u20 20),Z6404,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u63 (R u15 Z2417 15) 63),Z3517,(R (R Z4929 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5033,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,(R Z6520 u110 110),Z1081,Z1081⟩,(R u49 Z2524 49),Z3620⟩,⟨⟨Z247,(R (R Z5222 u20 20) u84 84),Z247,Z247⟩,⟨Z1383,Z6914,Z1383,Z1383⟩,(R u113 Z2745 113),Z3881⟩,⟨⟨(R u79 Z551 79),(R (R Z5381 u36 36) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,(R Z7234 u110 110),Z1659,Z1659⟩,Z3084,(R (R Z4242 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),Z6044,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2107 u42 42),(R Z7631 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3298 127),(R (R Z4771 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5067 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),Z6620,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2543 49),Z3697⟩,⟨⟨(R u79 Z328 79),(R (R Z5246 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 Z1432 96),(R Z6972 u98 98),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u127 Z2849 127),Z4044⟩,⟨⟨(R u74 Z602 74),Z5581,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1797,(R (R Z7289 u110 110) u122 122),Z1797,Z1797⟩,(R u127 Z3152 127),Z4320⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6200,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z7672 u104 104) u122 122),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3380,(R Z4860 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5137,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,Z6749,Z1264,Z1264⟩,(R u113 Z2622 113),Z3764⟩,⟨⟨(R u88 Z391 88),(R (R Z5288 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1495 u95 95),(R (R Z7016 u104 104) u105 105),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2920 49),Z4120⟩,⟨⟨(R u79 Z657 79),Z5824,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1885,(R Z7422 u122 122),Z1885,Z1885⟩,(R Z3203 u54 54),Z4512⟩,⟨⟨(R Z887 u20 20),Z6284,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R Z7751 u98 98) u104 104),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3465,Z4907⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1301,Z6826,Z1301,Z1301⟩,Z2694,Z3847⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R Z5311 u20 20) u84 84),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R u96 Z1530 96),(R Z7201 u122 122),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u63 Z3037 63),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u74 Z708 74),Z5871,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z2002,Z7567,Z2002,Z2002⟩,(R u127 Z3258 127),Z4716⟩,⟨⟨Z962,(R Z6436 u110 110),Z962,Z962⟩,(R u127 (R u79 Z2443 79) 127),Z3528,(R (R Z4935 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4951 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z6460,Z1023,Z1023⟩,(R Z2477 u44 44),Z3557⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u74 Z1326 74),(R (R Z6841 u98 98) u104 104),(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R Z2699 u84 84),Z3860⟩,⟨⟨(R u74 Z502 74),(R Z5323 u86 86),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1542 96),Z7219,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u127 Z3056 127),(R (R Z4208 u20 20) u84 84)⟩,⟨⟨(R u15 Z727 15),Z5964,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2027 u104 104),Z7575,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3266 63),(R (R Z4734 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5052,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z6541 u98 98) u104 104),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,(R u113 Z2529 113),Z3641⟩,⟨⟨(R Z272 u38 38),(R (R Z5231 u20 20) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1393 u95 95),(R Z6925 u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u118 (R u102 Z2796 102) 118),(R (R Z3907 u20 20) u84 84)⟩,⟨⟨Z565,(R Z5543 u36 36),Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7244 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3106,(R Z4256 u86 86)⟩,⟨⟨(R u15 Z759 15),Z6068,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2212 u44 44),Z7640,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3320,(R (R Z4779 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5072 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z6664 u105 105),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,(R u49 Z2551 49),Z3733⟩,⟨⟨(R u79 Z343 79),(R (R Z5255 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z6981 u122 122),Z1452,Z1452⟩,Z2876,(R Z4060 u86 86)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5704,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1812,(R Z7331 u122 122),Z1812,Z1812⟩,(R u127 Z3164 127),Z4364⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6224,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z7693 u98 98) u110 110),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3432,(R Z4867 u36 36)⟩⟩,⟨⟨⟨Z139,(R Z5156 u36 36),Z139,Z139⟩,⟨Z1285,(R Z6757 u104 104),Z1285,Z1285⟩,(R u113 Z2634 113),Z3794⟩,⟨⟨(R u1 Z421 1),(R (R Z5300 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1505,Z7175,Z1505,Z1505⟩,(R (R Z2961 u105 105) u122 122),Z4136⟩,⟨⟨Z671,Z5835,Z671,Z671⟩,⟨(R u102 Z1900 102),Z7431,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3237 63),(R Z4580 u36 36)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6316,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2364,(R (R Z7827 u104 104) u110 110),Z2364,Z2364⟩,Z3493,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4974,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z6484,Z1046,Z1046⟩,(R u49 Z2509 49),Z3579⟩,⟨⟨(R u65 Z227 65),(R (R Z5210 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z6901,Z1341,Z1341⟩,(R u118 (R u113 Z2731 113) 118),Z3868⟩,⟨⟨(R u74 Z506 74),(R Z5334 u86 86),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7224,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3063 127),(R (R Z4224 u20 20) u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z5992 u98 98),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2039,(R (R Z7590 u98 98) u104 104),Z2039,Z2039⟩,(R u63 Z3272 63),(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,(R Z6560 u98 98),Z1142,Z1142⟩,(R u113 Z2533 113),Z3651⟩,⟨⟨(R u102 Z288 102),(R (R Z5235 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1404,(R Z6936 u98 98),Z1404,Z1404⟩,(R u63 Z2815 63),(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z5548 u36 36),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7253 u98 98) u110 110),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u108 Z3117 108),(R (R Z4276 u36 36) u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z6100 u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2235,(R (R Z7645 u98 98) u104 104),Z2235,Z2235⟩,Z3335,(R (R Z4783 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5084 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z6708 u122 122),Z1235,Z1235⟩,Z2594,Z3756⟩,⟨⟨Z353,(R (R (R Z5272 u20 20) u36 36) u84 84),Z353,Z353⟩,⟨Z1471,Z6989,Z1471,Z1471⟩,(R Z2884 u24 24),Z4092⟩,⟨⟨(R u15 Z622 15),(R Z5779 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,(R Z7339 u110 110),Z1817,Z1817⟩,Z3177,Z4404⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6248,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2302,(R Z7715 u104 104),Z2302,Z2302⟩,Z3451,Z4899⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z5188,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1289,Z6782,Z1289,Z1289⟩,Z2647,Z3823⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5304 u20 20) u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1510,Z7189,Z1510,Z1510⟩,(R Z2988 u42 42),Z4160⟩,⟨⟨(R Z694 u10 10),Z5863,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z7440 u110 110),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R u127 Z3249 127),Z4680⟩,⟨⟨Z934,(R Z6336 u110 110),Z934,Z934⟩,(R (R Z2374 u38 38) u42 42),Z3500,(R (R Z4924 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4978,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),Z6504,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2515 49),Z3595⟩,⟨⟨(R u65 Z238 65),(R (R Z5219 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R Z6907 u98 98),Z1369,Z1369⟩,(R u113 Z2739 113),Z3878⟩,⟨⟨(R u15 Z531 15),(R Z5346 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z7229,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,Z3075,(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R u79 Z746 79),(R Z6028 u122 122),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7611 u122 122),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 (R u96 Z3294 96) 127),(R (R (R Z4768 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5061 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),Z6592,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2537 113),Z3680⟩,⟨⟨(R u15 Z308 15),(R (R Z5243 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1423,Z6959,Z1423,Z1423⟩,(R u127 Z2840 127),Z4020⟩,⟨⟨(R u74 Z593 74),Z5565,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1788 u36 36),(R (R Z7274 u104 104) u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3128 63),(R Z4308 u86 86)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6188,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7659 u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3359,Z4818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5111,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,Z6720,Z1259,Z1259⟩,(R u49 Z2598 49),Z3761⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5276 u20 20) u36 36) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1481,(R Z6998 u98 98),Z1481,Z1481⟩,(R u118 (R u88 Z2898 88) 118),Z4108⟩,⟨⟨(R u79 Z647 79),(R Z5785 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 Z1864 108),(R Z7352 u122 122),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z3199 u54 54),Z4456⟩,⟨⟨Z882,Z6264,Z882,Z882⟩,⟨Z2341,(R (R Z7741 u98 98) u104 104),Z2341,Z2341⟩,Z3460,Z4903⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1295,(R Z6819 u98 98),Z1295,Z1295⟩,(R (R Z2673 u20 20) u36 36),Z3831⟩,⟨⟨(R u74 Z486 74),(R (R Z5308 u20 20) u84 84),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1520,(R Z7195 u104 104),Z1520,Z1520⟩,(R u63 Z3023 63),Z4188⟩,⟨⟨(R u74 Z702 74),Z5868,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1989,(R (R Z7470 u104 104) u110 110),Z1989,Z1989⟩,(R u127 Z3254 127),Z4704⟩,⟨⟨(R Z941 u20 20),Z6408,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u63 (R u15 Z2420 15) 63),Z3519,(R (R Z4932 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z6524,Z1082,Z1082⟩,(R u113 Z2525 113),Z3632⟩,⟨⟨Z255,(R (R Z5223 u20 20) u84 84),Z255,Z255⟩,⟨(R Z1388 u95 95),(R Z6916 u122 122),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u118 (R u102 Z2782 102) 118),Z3883⟩,⟨⟨(R u79 Z555 79),(R Z5393 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7235,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3086,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R u79 Z751 79),Z6052,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2108 u42 42),(R Z7633 u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 (R u96 Z3299 96) 127),(R (R Z4772 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5068 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1162 88),(R Z6628 u122 122),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2544 49),Z3704⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5248 u20 20) u36 36) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 Z1433 96),Z6973,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u127 Z2850 127),Z4048⟩,⟨⟨(R u74 Z603 74),Z5639,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1798,(R Z7291 u122 122),Z1798,Z1798⟩,(R u127 Z3153 127),Z4324⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6204,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7682 u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3392,(R Z4863 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5152 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,Z6751,Z1265,Z1265⟩,(R u113 Z2623 113),Z3765⟩,⟨⟨(R u88 Z393 88),(R (R Z5289 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1496 u95 95),(R (R Z7018 u104 104) u110 110),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2921 49),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u79 Z658 79),Z5830,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),Z7423,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u118 Z3212 118),(R Z4560 u36 36)⟩,⟨⟨(R Z888 u20 20),(R Z6292 u122 122),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2345 u110 110),(R (R (R Z7753 u98 98) u104 104) u122 122),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3467,Z4916⟩⟩,⟨⟨⟨Z194,(R (R (R Z5200 u20 20) u84 84) u86 86),Z194,Z194⟩,⟨Z1303,(R Z6829 u98 98),Z1303,Z1303⟩,(R Z2695 u84 84),Z3848⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z5312 u20 20) u84 84),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1533,Z7215,Z1533,Z1533⟩,(R u127 Z3045 127),(R (R Z4200 u20 20) u84 84)⟩,⟨⟨(R u74 Z709 74),Z5872,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z2015,Z7569,Z2015,Z2015⟩,(R u127 Z3260 127),Z4720⟩,⟨⟨(R Z964 u84 84),Z6440,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3533,(R (R Z4936 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R Z6468 u104 104),Z1025,Z1025⟩,Z2478,Z3572⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u74 Z1328 74),(R (R Z6844 u98 98) u110 110),(R u74 Z1328 74),(R u74 Z1328 74)⟩,Z2700,Z3861⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z5326 u86 86),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R Z1551 u86 86),(R Z7220 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u127 Z3057 127),(R (R (R Z4214 u20 20) u36 36) u84 84)⟩,⟨⟨(R u15 Z731 15),Z5968,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2028 u104 104),(R Z7577 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3267 63),Z4743⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5053,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z6544 u98 98) u104 104),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,(R u113 Z2530 113),Z3642⟩,⟨⟨(R u102 Z277 102),(R (R Z5232 u20 20) u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1394,Z6933,Z1394,Z1394⟩,(R u118 (R Z2801 u86 86) 118),Z3976⟩,⟨⟨Z582,(R Z5545 u36 36),Z582,Z582⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7245,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u108 Z3107 108),(R Z4260 u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6080 u105 105),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2214 u44 44),(R Z7642 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3325,(R (R Z4780 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5073 u86 86),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u88 Z1218 88),(R (R Z6672 u105 105) u122 122),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u118 (R u113 Z2568 113) 118),Z3739⟩,⟨⟨(R u79 Z344 79),(R (R Z5256 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1456,(R Z6982 u98 98),Z1456,Z1456⟩,(R (R Z2881 u24 24) u54 54),Z4068⟩,⟨⟨(R u108 Z611 108),(R Z5762 u36 36),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1813,Z7332,Z1813,Z1813⟩,(R u127 Z3165 127),Z4368⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6232 u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2293 108),(R (R Z7696 u98 98) u122 122),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3433,Z4881⟩⟩,⟨⟨⟨Z141,Z5184,Z141,Z141⟩,⟨Z1286,(R Z6760 u110 110),Z1286,Z1286⟩,(R u113 Z2635 113),Z3797⟩,⟨⟨(R u1 Z424 1),(R (R Z5301 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1507,Z7176,Z1507,Z1507⟩,Z2978,Z4140⟩,⟨⟨Z691,Z5836,Z691,Z691⟩,⟨(R u102 Z1901 102),(R Z7433 u122 122),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3238 63),Z4628⟩,⟨⟨(R Z914 u84 84),Z6320,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z7829 u104 104) u110 110) u122 122),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3495,(R (R (R Z4921 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4975,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,(R Z6492 u122 122),Z1048,Z1048⟩,(R u49 Z2510 49),Z3585⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5212 u20 20) u36 36) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z6904,Z1343,Z1343⟩,(R u118 (R u113 Z2732 113) 118),Z3873⟩,⟨⟨Z512,(R Z5336 u86 86),Z512,Z512⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z7226 u122 122),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z3068,(R (R Z4230 u20 20) u84 84)⟩,⟨⟨(R u79 Z742 79),Z5996,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2040,(R (R Z7593 u98 98) u110 110),Z2040,Z2040⟩,(R u127 Z3291 127),(R Z4752 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z5058 u20 20) u84 84),Z35,Z35⟩,⟨(R Z1151 u24 24),(R (R Z6568 u98 98) u122 122),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2534 113),Z3661⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1410,(R Z6939 u104 104),Z1410,Z1410⟩,(R u63 Z2826 63),(R Z3988 u86 86)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5550 u36 36),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7254 u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z3119 u122 122),(R Z4292 u86 86)⟩,⟨⟨(R u15 Z767 15),Z6172,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2241 u105 105),(R (R Z7648 u98 98) u110 110),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3351,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5087 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,Z6714,Z1236,Z1236⟩,(R u49 Z2595 49),Z3758⟩,⟨⟨Z354,(R (R (R Z5273 u20 20) u36 36) u84 84),Z354,Z354⟩,⟨Z1478,(R Z6991 u122 122),Z1478,Z1478⟩,(R (R Z2885 u24 24) u54 54),Z4098⟩,⟨⟨(R u15 Z634 15),(R Z5782 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 Z1852 108),(R Z7342 u122 122),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3183,Z4408⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6252,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2313,(R (R Z7717 u104 104) u122 122),Z2313,Z2313⟩,Z3452,Z4900⟩⟩,⟨⟨⟨Z174,Z5191,Z174,Z174⟩,⟨Z1290,(R Z6786 u104 104),Z1290,Z1290⟩,(R (R Z2670 u20 20) u36 36),Z3826⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z5305 u20 20) u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1517,Z7190,Z1517,Z1517⟩,(R Z2989 u42 42),Z4172⟩,⟨⟨Z695,Z5864,Z695,Z695⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),Z7441,(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,(R u127 Z3250 127),Z4684⟩,⟨⟨Z935,Z6340,Z935,Z935⟩,Z2401,Z3505,(R (R Z4925 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4981 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u86 86),(R Z6508 u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2516 49),Z3596⟩,⟨⟨(R u65 Z239 65),(R (R Z5220 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R Z6910 u104 104),Z1370,Z1370⟩,(R u113 Z2743 113),Z3879⟩,⟨⟨(R u79 Z544 79),(R (R Z5353 u36 36) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z7230,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,Z3080,(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),Z6036,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2096,(R (R Z7614 u104 104) u110 110),Z2096,Z2096⟩,(R u127 Z3295 127),(R (R Z4769 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),(R Z6600 u122 122),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2540 113),Z3684⟩,⟨⟨(R u15 Z309 15),(R (R Z5244 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 Z1426 96),Z6960,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u127 Z2846 127),Z4028⟩,⟨⟨(R u74 Z594 74),Z5577,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1789 u36 36),(R Z7275 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3140 63),(R Z4312 u86 86)⟩,⟨⟨(R u79 Z788 79),Z6192,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z7664,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3375,Z4822⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5112,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,(R Z6721 u98 98),Z1260,Z1260⟩,(R u49 Z2610 49),Z3762⟩,⟨⟨(R u88 Z382 88),(R (R Z5286 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1482,(R (R Z7000 u98 98) u122 122),Z1482,Z1482⟩,(R u118 (R u88 Z2900 88) 118),Z4112⟩,⟨⟨(R u79 Z648 79),(R Z5786 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1867 u98 98) u104 104),Z7411,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z3200,(R Z4476 u36 36)⟩,⟨⟨(R Z885 u20 20),(R Z6272 u105 105),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R (R Z7748 u98 98) u104 104) u105 105),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3462,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1297,(R Z6822 u104 104),Z1297,Z1297⟩,Z2681,Z3832⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R (R Z5309 u20 20) u84 84),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨(R u96 Z1527 96),(R Z7198 u110 110),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u63 Z3024 63),(R (R (R Z4190 u20 20) u84 84) u86 86)⟩,⟨⟨(R u74 Z703 74),Z5869,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1990,(R Z7471 u104 104),Z1990,Z1990⟩,(R u127 Z3255 127),Z4708⟩,⟨⟨Z943,(R Z6412 u98 98),Z943,Z943⟩,(R u63 (R u15 Z2421 15) 63),Z3521,(R (R Z4933 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5049,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1084,(R Z6532 u122 122),Z1084,Z1084⟩,(R u113 Z2526 113),Z3633⟩,⟨⟨Z261,(R (R (R Z5225 u20 20) u36 36) u84 84),Z261,Z261⟩,⟨(R Z1389 u95 95),Z6917,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u118 (R u102 Z2787 102) 118),Z3885⟩,⟨⟨(R u79 Z556 79),(R Z5411 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7237 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3094 u44 44),(R (R Z4248 u20 20) u84 84)⟩,⟨⟨(R u79 Z753 79),Z6056,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2189,Z7635,Z2189,Z2189⟩,(R u127 (R u96 Z3300 96) 127),(R (R (R Z4774 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5069 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1171,(R (R Z6640 u104 104) u110 110),Z1171,Z1171⟩,(R u49 Z2545 49),Z3716⟩,⟨⟨(R u79 Z335 79),(R (R Z5250 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 Z1439 96),Z6974,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u127 Z2852 127),Z4052⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z5667 u36 36),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1801,Z7295,Z1801,Z1801⟩,(R u127 Z3154 127),(R Z4332 u36 36)⟩,⟨⟨(R u79 Z793 79),(R Z6208 u104 104),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z7684 u110 110) u122 122),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3393,(R Z4864 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5153 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1268,Z6752,Z1268,Z1268⟩,(R u113 Z2624 113),Z3773⟩,⟨⟨(R u88 Z396 88),(R (R Z5290 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1497 u95 95),(R Z7019 u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2932 49),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u79 Z659 79),Z5831,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),(R Z7424 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u118 Z3218 118),(R Z4568 u36 36)⟩,⟨⟨Z889,Z6304,Z889,Z889⟩,⟨Z2351,(R (R (R Z7765 u98 98) u110 110) u122 122),Z2351,Z2351⟩,Z3488,Z4917⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1306,(R Z6832 u104 104),Z1306,Z1306⟩,(R Z2696 u84 84),Z3849⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z5314 u86 86),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1536,Z7216,Z1536,Z1536⟩,(R u127 Z3049 127),(R (R Z4202 u20 20) u84 84)⟩,⟨⟨(R u74 Z714 74),Z5890,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z2016,Z7570,Z2016,Z2016⟩,(R u127 (R Z3263 u95 95) 127),Z4728⟩,⟨⟨(R Z965 u84 84),(R Z6448 u122 122),(R Z965 u84 84),(R Z965 u84 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3536,(R Z4938 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4969 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1026,(R Z6472 u105 105),Z1026,Z1026⟩,(R Z2479 u44 44),Z3575⟩,⟨⟨(R u65 Z225 65),(R (R Z5208 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u74 Z1331 74),(R (R Z6865 u104 104) u110 110),(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R u49 Z2719 49),Z3863⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z5330 u36 36) u86 86),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7221 u105 105),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3061 127),(R (R (R Z4216 u20 20) u36 36) u84 84)⟩,⟨⟨(R u15 Z732 15),Z5972,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,(R Z7581 u104 104),Z2029,Z2029⟩,(R u63 Z3269 63),Z4747⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z6548 u98 98) u105 105),Z1129,Z1129⟩,(R u113 Z2531 113),Z3644⟩,⟨⟨(R u102 Z282 102),(R (R Z5233 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1397,Z6934,Z1397,Z1397⟩,Z2806,Z3980⟩,⟨⟨(R Z586 u10 10),(R Z5546 u36 36),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z7247 u122 122),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u108 Z3114 108),(R Z4264 u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z6088 u110 110),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2223 108),(R Z7643 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3327,(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5078 u36 36) u86 86),Z88,Z88⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z6692 u110 110),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,(R u113 Z2571 113),Z3746⟩,⟨⟨(R u79 Z346 79),(R (R Z5257 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1468,(R Z6985 u104 104),Z1468,Z1468⟩,(R (R Z2882 u24 24) u54 54),Z4076⟩,⟨⟨Z618,(R Z5764 u36 36),Z618,Z618⟩,⟨Z1814,(R Z7333 u98 98),Z1814,Z1814⟩,(R u127 Z3166 127),Z4376⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6236,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2295,(R Z7708 u110 110),Z2295,Z2295⟩,Z3434,Z4882⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5185,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1287,Z6767,Z1287,Z1287⟩,(R u113 Z2636 113),Z3799⟩,⟨⟨(R u1 Z426 1),(R (R Z5302 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1508,Z7177,Z1508,Z1508⟩,(R Z2986 u42 42),Z4144⟩,⟨⟨(R Z692 u10 10),Z5856,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u102 Z1906 102),(R Z7434 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z3247 63),Z4636⟩,⟨⟨(R Z915 u86 86),(R Z6324 u104 104),(R Z915 u86 86),(R Z915 u86 86)⟩,(R (R Z2370 u38 38) u42 42),Z3496,(R (R Z4922 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),(R Z6496 u98 98),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u49 Z2511 49),Z3589⟩,⟨⟨(R u65 Z233 65),(R (R Z5214 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,Z6905,Z1364,Z1364⟩,(R u118 (R u113 Z2733 113) 118),Z3874⟩,⟨⟨(R u15 Z518 15),(R Z5337 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z7227,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,Z3071,(R (R Z4232 u20 20) u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z6016 u110 110),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2050,(R (R Z7596 u98 98) u122 122),Z2050,Z2050⟩,(R u127 Z3292 127),(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5059 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),Z6572,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2535 113),Z3663⟩,⟨⟨(R Z294 u86 86),(R (R Z5239 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1418 u20 20),(R Z6942 u110 110),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u127 Z2834 127),Z3996⟩,⟨⟨(R Z590 u44 44),Z5562,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7256 u98 98) u122 122),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3124,(R Z4304 u86 86)⟩,⟨⟨(R u79 Z785 79),Z6176,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7649 u98 98),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3352,(R Z4803 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5092 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1238,Z6716,Z1238,Z1238⟩,(R u49 Z2596 49),Z3759⟩,⟨⟨Z357,(R (R (R Z5274 u20 20) u36 36) u84 84),Z357,Z357⟩,⟨Z1479,(R (R Z6994 u98 98) u104 104),Z1479,Z1479⟩,(R u118 Z2886 118),Z4100⟩,⟨⟨(R u79 Z645 79),(R Z5783 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 Z1853 108),(R Z7343 u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3189,Z4412⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6256 u98 98),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2315,(R (R Z7719 u105 105) u110 110),Z2315,Z2315⟩,Z3456,Z4901⟩⟩,⟨⟨⟨Z180,Z5192,Z180,Z180⟩,⟨Z1292,(R Z6814 u110 110),Z1292,Z1292⟩,(R (R Z2671 u20 20) u36 36),Z3829⟩,⟨⟨(R u65 Z446 65),(R (R Z5306 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,Z7191,Z1518,Z1518⟩,(R Z2990 u42 42),Z4176⟩,⟨⟨(R Z696 u10 10),Z5865,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1978,(R Z7443 u122 122),Z1978,Z1978⟩,(R u127 Z3251 127),Z4692⟩,⟨⟨(R Z939 u20 20),(R Z6348 u122 122),(R Z939 u20 20),(R Z939 u20 20)⟩,(R u63 (R u15 Z2411 15) 63),Z3506,(R (R (R Z4927 u20 20) u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z6512 u105 105),Z1075,Z1075⟩,(R u49 Z2521 49),Z3613⟩,⟨⟨Z244,(R (R Z5221 u20 20) u84 84),Z244,Z244⟩,⟨Z1375,(R Z6913 u110 110),Z1375,Z1375⟩,(R u113 Z2744 113),Z3880⟩,⟨⟨(R u79 Z550 79),(R (R Z5380 u36 36) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z7231 u104 104),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,Z3082,(R (R Z4240 u20 20) u84 84)⟩,⟨⟨(R u79 Z748 79),Z6040,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2104 u42 42),(R (R Z7617 u104 104) u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 (R u96 Z3297 96) 127),(R (R Z4770 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5065 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R Z6616 u110 110),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2541,Z3691⟩,⟨⟨(R u15 Z320 15),(R (R Z5245 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 Z1427 96),(R Z6970 u122 122),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u127 Z2847 127),Z4036⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5580,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1796,(R (R Z7277 u104 104) u122 122),Z1796,Z1796⟩,(R u127 Z3151 127),Z4316⟩,⟨⟨(R u79 Z789 79),(R Z6196 u98 98),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2274 108),(R Z7670 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3378,Z4823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5128 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,(R Z6724 u104 104),Z1262,Z1262⟩,(R u113 Z2621 113),Z3763⟩,⟨⟨(R u88 Z385 88),(R (R Z5287 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1494 u95 95),(R Z7002 u104 104),(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2912,Z4116⟩,⟨⟨(R u79 Z656 79),(R Z5788 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,Z7412,Z1871,Z1871⟩,(R Z3201 u54 54),Z4492⟩,⟨⟨(R Z886 u20 20),(R Z6280 u110 110),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R (R Z7750 u98 98) u104 104) u110 110),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,Z3463,(R Z4905 u86 86)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1299,(R Z6825 u110 110),Z1299,Z1299⟩,Z2690,Z3842⟩,⟨⟨(R u74 Z491 74),(R (R Z5310 u20 20) u84 84),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1529 96),Z7199,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u63 Z3025 63),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨Z705,Z5870,Z705,Z705⟩,⟨Z2001,(R (R Z7473 u104 104) u122 122),Z2001,Z2001⟩,(R u127 Z3257 127),Z4712⟩,⟨⟨Z961,Z6416,Z961,Z961⟩,(R u127 (R u79 Z2437 79) 127),Z3525,(R (R Z4934 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5050,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R Z6536 u98 98),Z1093,Z1093⟩,(R u113 Z2527 113),Z3637⟩,⟨⟨(R Z269 u38 38),(R (R Z5227 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1390 u95 95),Z6920,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u118 (R u102 Z2791 102) 118),Z3886⟩,⟨⟨(R u79 Z557 79),(R Z5469 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7238 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3096 u44 44),(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R u79 Z755 79),Z6060,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2203,(R Z7636 u104 104),Z2203,Z2203⟩,Z3317,(R (R Z4776 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5070 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1181 u95 95),(R Z6644 u104 104),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u49 Z2549 49),Z3718⟩,⟨⟨(R u79 Z340 79),(R (R Z5253 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1444 u84 84),(R Z6975 u104 104),(R Z1444 u84 84),(R Z1444 u84 84)⟩,Z2855,(R (R Z4054 u20 20) u84 84)⟩,⟨⟨(R u74 Z605 74),(R Z5671 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1808,Z7296,Z1808,Z1808⟩,(R u127 Z3162 127),Z4348⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6212 u105 105),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7686 u122 122),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3395,(R Z4865 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5154 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1282,Z6753,Z1282,Z1282⟩,(R u113 Z2632 113),Z3774⟩,⟨⟨(R Z401 u104 104),(R (R Z5291 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1499 u95 95),(R (R Z7021 u104 104) u122 122),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2953 113),(R Z4128 u86 86)⟩,⟨⟨(R u79 Z660 79),Z5833,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z7425,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z3226 u110 110) u122 122),(R Z4572 u36 36)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6308,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2352,(R (R Z7767 u98 98) u122 122),Z2352,Z2352⟩,Z3489,Z4918⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u74 Z1317 74),(R Z6835 u110 110),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R Z2697 u84 84),Z3854⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z5315 u86 86),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨(R u96 Z1538 96),(R Z7217 u98 98),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u127 Z3050 127),(R (R Z4204 u20 20) u84 84)⟩,⟨⟨(R Z721 u110 110),Z5942,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z2024 u104 104),(R Z7571 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3264,Z4732⟩,⟨⟨(R Z966 u84 84),Z6452,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2454,Z3538,(R Z4940 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20737 ok20737)
