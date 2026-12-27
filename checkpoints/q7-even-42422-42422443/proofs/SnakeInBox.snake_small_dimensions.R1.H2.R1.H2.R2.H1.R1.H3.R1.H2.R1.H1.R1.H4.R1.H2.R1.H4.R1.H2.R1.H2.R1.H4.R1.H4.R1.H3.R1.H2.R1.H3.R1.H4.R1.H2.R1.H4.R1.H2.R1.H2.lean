import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s19154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963853888912998424) (lf 57349) (lf 57349)) (node (lf 7315365931) (lf 1098986069003329604) (lf 7315365931) (lf 7315365931)) (node (lf 778327) (lf 8707908131370195288106) (lf 778327) (lf 778327)) (lf 3359035)) (node (node (lf 10403029131) (lf 1116988373153251374) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 7305793433487435923464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925227) (lf 9003074078436385194076) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 14429659287) (lf 7516831816) (lf 14429659287) (lf 14429659287)) (node (lf 126458200121538) (lf 7748515293456293724172) (lf 126458200121538) (lf 126458200121538)) (lf 16577781975) (lf 102265521045562)) (node (node (lf 8117414155484147122316) (lf 1044912086343999500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7852499029) (lf 97860293378084) (lf 7852499029) (lf 7852499029)) (lf 2056431) (lf 1116988373152940048))) (node (node (node (lf 1204363) (lf 783712102706954268) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 1099008059235991647) (lf 16040452263) (lf 16040452263)) (node (lf 1925351) (lf 882808885621522488) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 1140973575) (lf 100061195911222) (lf 1140973575) (lf 1140973575)) (node (lf 12685107357) (lf 7748299120674179547148) (lf 12685107357) (lf 12685107357)) (lf 16980484325) (lf 119857706909712)) (node (node (lf 720660063086346376) (lf 117653516222542) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12175256455500754599946) (lf 81367618846740) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140754200461544) (lf 1135014321366990912)) (node (node (lf 1318945) (lf 12818251812) (lf 1318945) (lf 1318945)) (node (lf 118211594469526) (lf 1062952873400696868) (lf 118211594469526) (lf 118211594469526)) (lf 3162371) (lf 138546787188752))) (node (node (node (lf 9463472261) (lf 9150449837458353291292) (lf 9463472261) (lf 9463472261)) (node (lf 16443220117) (lf 8707529810309797806088) (lf 16443220117) (lf 16443220117)) (node (lf 7315693605) (lf 1044956066809086008) (lf 7315693605) (lf 7315693605)) (lf 3277139)) (node (node (lf 10134659219) (lf 1135009369000837178) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 6936723446222775697420) (lf 1581121) (lf 1581121)) (lf 7852679251) (lf 1134996726496591896)) (node (node (lf 14698373275) (lf 1135043453861691504) (lf 14698373275) (lf 14698373275)) (node (lf 1810573) (lf 945837291111645204) (lf 1810573) (lf 1810573)) (lf 114852675792889672121417788) (lf 119859854393428)) (node (node (lf 1368227) (lf 860290894061338662) (lf 1368227) (lf 1368227)) (node (lf 1549304248285167640) (lf 1099008059235991588) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3293461) (lf 702645112269930520))) (node (node (node (lf 13355901063) (lf 9298275991627431346204) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023607) (lf 8560054936911655288840) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040927463) (lf 7453376426261984362564) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 10182981046451145187332) (lf 963875879145553984) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1728707) (lf 846753699786588172) (lf 1728707) (lf 1728707)) (lf 13724936101522781798484) (lf 837765199141748782)) (node (node (lf 103914386186381) (lf 1062924286098661384) (lf 103914386186381) (lf 103914386186381)) (node (lf 1089990970954113218) (lf 9002956945263654748180) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9445872513900345000124) (lf 819738698689216528)) (node (node (lf 15637733513) (lf 103360468844600) (lf 15637733513) (lf 15637733513)) (node (lf 51133398294557) (lf 990885382684344362) (lf 51133398294557) (lf 51133398294557)) (lf 3326245) (lf 9297996766251510611992)))) (node (node (node (node (lf 90119) (lf 1134990677303214104) (lf 90119) (lf 90119)) (node (lf 7315169293) (lf 1044943972181205062) (lf 7315169293) (lf 7315169293)) (node (lf 17181671584) (lf 891810587452309554) (lf 17181671584) (lf 17181671584)) (lf 3375425)) (node (node (lf 13624270987) (lf 7084387493895012302902) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026781) (lf 8560181037701221892104) (lf 35738222026781) (lf 35738222026781)) (lf 16846266603) (lf 3383707)) (node (node (lf 14429642887) (lf 119852807913544) (lf 14429642887) (lf 14429642887)) (node (lf 4899528773) (lf 8560181039900245147660) (lf 4899528773) (lf 4899528773)) (lf 2039929) (lf 107215269199936)) (node (node (lf 778273) (lf 81370236092436) (lf 778273) (lf 778273)) (node (lf 7852433429) (lf 103358120001572) (lf 7852433429) (lf 7852433429)) (lf 8658067577) (lf 100061195714576))) (node (node (node (lf 1597587) (lf 819740898920677404) (lf 1597587) (lf 1597587)) (node (lf 1581231) (lf 630578718380752904) (lf 1581231) (lf 1581231)) (node (lf 1990891) (lf 891820483057057848) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 11745222795) (lf 1116992771199762486) (lf 11745222795) (lf 11745222795)) (node (lf 16980123837) (lf 747674506507878412) (lf 16980123837) (lf 16980123837)) (lf 7584211023) (lf 878287699444989976)) (node (node (lf 87971199090824) (lf 138546787287118) (lf 87971199090824) (lf 87971199090824)) (node (lf 15772377291) (lf 990873288056274964) (lf 15772377291) (lf 15772377291)) (lf 8255135803) (lf 119859854393416)) (node (node (lf 2214797329) (lf 107758515421220) (lf 2214797329) (lf 2214797329)) (node (lf 5839167561) (lf 990899676335603748) (lf 5839167561) (lf 5839167561)) (lf 3318163) (lf 7516880912))) (node (node (node (lf 13221601413) (lf 85769423749148) (lf 13221601413) (lf 13221601413)) (node (lf 16376103060) (lf 74770549080072) (lf 16376103060) (lf 16376103060)) (node (lf 15906709733) (lf 1099008059235991608) (lf 15906709733) (lf 15906709733)) (lf 3342681)) (node (node (lf 12013723795) (lf 1116994970223018042) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 6936741460621285212172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16846332147) (lf 878307490923020316)) (node (node (lf 33537050976269) (lf 105012487553032) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906611341) (lf 1098959680723943444) (lf 15906611341) (lf 15906611341)) (lf 139105067245789) (lf 138551552344148)) (node (node (lf 1368103) (lf 990896932522786854) (lf 1368103) (lf 1368103)) (node (lf 51133398278219) (lf 801731996895559718) (lf 51133398278219) (lf 51133398278219)) (lf 3473693) (lf 783709903683698712))) (node (node (node (lf 40133852274697) (lf 837765193437495342) (lf 40133852274697) (lf 40133852274697)) (node (lf 11511308769138242404376) (lf 846751500763332616) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16040911015) (lf 8707809066472044118084) (lf 16040911015) (lf 16040911015)) (lf 3457393)) (node (node (lf 86321931657349) (lf 963875879145603136) (lf 86321931657349) (lf 86321931657349)) (node (lf 11953940559313576148996) (lf 990868890009927692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104933028069) (lf 1116988376039227438)) (node (node (lf 103914654638229) (lf 76972189581324) (lf 103914654638229) (lf 103914654638229)) (node (lf 8929206034056095482002) (lf 9003074038853966594068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056891) (lf 83568521052176)) (node (node (lf 3959808043) (lf 129749620613176) (lf 3959808043) (lf 3959808043)) (node (lf 1567303803656110108) (lf 7231970447087142141994) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3244331) (lf 8043645190834743672856)))) (node (node (node (node (lf 1106053) (lf 1134990677303263256) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1062960569982378058) (lf 1433647) (lf 1433647)) (node (lf 942183) (lf 7748479285549995622450) (lf 942183) (lf 942183)) (lf 3522881)) (node (node (lf 7453250302387237781643) (lf 864791189650931766) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860061) (lf 8707908112678497615880) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 102265520603152)) (node (node (lf 13745439023113) (lf 117655261069384) (lf 13745439023113) (lf 13745439023113)) (node (lf 4899528713) (lf 8560280119092047478796) (lf 4899528713) (lf 4899528713)) (lf 8121032761) (lf 963875884313002048)) (node (node (lf 1319067) (lf 891794096455729172) (lf 1319067) (lf 1319067)) (node (lf 64327135043605) (lf 120952453529636) (lf 64327135043605) (lf 64327135043605)) (lf 8658034753) (lf 1135009369000722448))) (node (node (node (lf 2483101701) (lf 7084387479601361141788) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 8559919828922833928200) (lf 12282388627) (lf 12282388627)) (node (lf 1990819) (lf 1062957271447273528) (lf 1990819) (lf 1990819)) (lf 3260747)) (node (node (lf 1224988445433233416) (lf 864793387868880954) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 532543) (lf 882782497342259212) (lf 532543) (lf 532543)) (lf 16040911023) (lf 864780748853870616)) (node (node (lf 10537361555) (lf 136347495825486) (lf 10537361555) (lf 10537361555)) (node (lf 1810635) (lf 765693304271880212) (lf 1810635) (lf 1810635)) (lf 16980598971) (lf 138546787188803)) (node (node (lf 12953329821) (lf 115455096930340) (lf 12953329821) (lf 12953329821)) (node (lf 5839069209) (lf 1044943972181000228) (lf 5839069209) (lf 5839069209)) (lf 3326217) (lf 138546787516432))) (node (node (node (lf 4764803079) (lf 963856087936253980) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 1044909887320260616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906676933) (lf 8707746011679214305340) (lf 15906676933) (lf 15906676933)) (lf 3244381)) (node (node (lf 14161436819) (lf 1135009369001164858) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231151776) (lf 8560054939110678544396) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577880243) (lf 89620667334684)) (node (node (lf 85835946946058649289785356) (lf 74773166489608) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728595) (lf 8560136008302017871892) (lf 1728595) (lf 1728595)) (lf 141304224719069) (lf 1117010368419266646)) (node (node (lf 12282355879) (lf 882798991828877354) (lf 12282355879) (lf 12282355879)) (node (lf 121510733439131) (lf 8707745999584586399782) (lf 121510733439131) (lf 121510733439131)) (lf 3408159) (lf 819738700300075032))) (node (node (node (lf 9740205143287027277828) (lf 864786791604420654) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103916399648939) (lf 1044909887320424456) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 8707908145663846449220) (lf 1908841) (lf 1908841)) (lf 3277173)) (node (node (lf 702645114753925252) (lf 1135012667535818816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 125357547602052) (lf 7231970430594467725324) (lf 125357547602052) (lf 125357547602052)) (lf 1135043461982863588) (lf 107214598111286)) (node (node (lf 103914386137229) (lf 765688908842614796) (lf 103914386137229) (lf 103914386137229)) (node (lf 5704933397) (lf 93462246801444) (lf 5704933397) (lf 5704933397)) (lf 1007711) (lf 1116976278524854288)) (node (node (lf 837765199679471754) (lf 1098981670956818492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16980353243) (lf 8117450191423830261802) (lf 16980353243) (lf 16980353243)) (lf 3359023) (lf 83568118792216)))) (node (node (node (node (lf 1597573) (lf 1116976278525575192) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 1062970465587028060) (lf 11745452199) (lf 11745452199)) (node (lf 1925349) (lf 9002893911361545863218) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 10537246853) (lf 100061195862070) (lf 10537246853) (lf 10537246853)) (node (lf 8389107741) (lf 6272559594774731063308) (lf 8389107741) (lf 8389107741)) (lf 9224444023324234301610) (lf 13086818320)) (node (node (lf 3825410057) (lf 1135026961187029064) (lf 3825410057) (lf 3825410057)) (node (lf 57729259970569) (lf 9003056020057410568204) (lf 57729259970569) (lf 57729259970569)) (lf 1153058410315284712) (lf 107215269527616)) (node (node (lf 1269903) (lf 1044916484390510612) (lf 1269903) (lf 1269903)) (node (lf 135804116164807) (lf 882808885621522468) (lf 135804116164807) (lf 135804116164807)) (lf 17249050817) (lf 5235081232))) (node (node (node (lf 4630618117) (lf 9297996768450533867548) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 6272559592575707807752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047258181) (lf 1062958370958917688) (lf 7047258181) (lf 7047258181)) (lf 3490127)) (node (node (lf 1204243) (lf 9298023806540972556346) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 1062926485121433612) (lf 1581247) (lf 1581247)) (lf 1657395039200723052) (lf 963859940656201752)) (node (node (lf 12550627475) (lf 119854284357716) (lf 12550627475) (lf 12550627475)) (node (lf 1810629) (lf 7305712375291212873748) (lf 1810629) (lf 1810629)) (lf 2072701) (lf 10939662414)) (node (node (lf 1581217) (lf 129755190755364) (lf 1581217) (lf 1581217)) (node (lf 8120868889) (lf 1062970465587003428) (lf 8120868889) (lf 8120868889)) (lf 3490065) (lf 6862891440528599253016))) (node (node (node (lf 13355786375) (lf 1116978477548601372) (lf 13355786375) (lf 13355786375)) (node (lf 1107989974220161174) (lf 765686707202113544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047274567) (lf 9002956967253887303740) (lf 7047274567) (lf 7047274567)) (lf 3162467)) (node (node (lf 46731190542357) (lf 105560633049152) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 6936777489418304241676) (lf 680003) (lf 680003)) (lf 2007157) (lf 89620667564060)) (node (node (lf 85837127663781805736230924) (lf 891787499385962504) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102158438002440724053245970) (lf 8707745989688981749780) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664395965) (lf 136350381572208)) (node (node (lf 15503646887) (lf 1044940128319766570) (lf 15503646887) (lf 15503646887)) (node (lf 1126020867820175514) (lf 846770192461004842) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3178789) (lf 7084387477402337886232))) (node (node (node (lf 2885787659) (lf 95663149400110) (lf 2885787659) (lf 2885787659)) (node (lf 138001260109995) (lf 7305757404690416893960) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860028488) (lf 8707908146763358076998) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3187075)) (node (node (lf 5838921751) (lf 9298276011418640646208) (lf 5838921751) (lf 5838921751)) (node (lf 98530627489893313900199942) (lf 8560136003903971360780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130775) (lf 864793393975787578)) (node (node (lf 6936696433977169445004) (lf 909804096918732812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 64327135158341) (lf 990885382684229668) (lf 64327135158341) (lf 64327135158341)) (lf 2105591) (lf 85767544340496)) (node (node (lf 4093992997) (lf 990899676537126980) (lf 4093992997) (lf 4093992997)) (node (lf 2072797) (lf 8560181056392919564330) (lf 2072797) (lf 2072797)) (lf 3506487) (lf 83570400493592))))) (node (node (node (node (node (lf 90117) (lf 981868287690915864) (lf 90117) (lf 90117)) (node (lf 7315218445) (lf 909835982755938374) (lf 7315218445) (lf 7315218445)) (node (lf 778319) (lf 9003056036550084984874) (lf 778319) (lf 778319)) (lf 3391803)) (node (node (lf 11476770955) (lf 1135002771931168814) (lf 11476770955) (lf 11476770955)) (node (lf 9224227823600260169882) (lf 8560172030501967134728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 9003074085033454960744) (lf 7315742795) (lf 7315742795)) (lf 3506557)) (node (node (lf 12282159251) (lf 136347495546952) (lf 12282159251) (lf 12282159251)) (node (lf 117661100425350) (lf 8560172032700990390284) (lf 117661100425350) (lf 117661100425350)) (lf 16577781943) (lf 1116994973108994106)) (node (node (lf 8117414157133615890572) (lf 1062954524816015372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6241820693) (lf 882803388063301668) (lf 6241820693) (lf 6241820693)) (lf 2023663) (lf 1135002771930857488))) (node (node (node (lf 1335435) (lf 9150368772665060474908) (lf 1335435) (lf 1335435)) (node (lf 16040452239) (lf 5460866824533992112136) (lf 16040452239) (lf 16040452239)) (node (lf 1990887) (lf 891816085010481208) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 3154255887) (lf 1116992771199713334) (lf 3154255887) (lf 3154255887)) (node (lf 16980091067) (lf 8117234002149041668108) (lf 16980091067) (lf 16980091067)) (lf 138554371817700) (lf 10939662352)) (node (node (lf 87971199107220) (lf 119852807913550) (lf 87971199107220) (lf 87971199107220)) (node (lf 12175328513094792527882) (lf 846758097832935444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056315) (lf 10939383880)) (node (node (lf 2214830105) (lf 6375800868) (lf 2214830105) (lf 2214830105)) (node (lf 135254360342678) (lf 1098981670956531748) (lf 135254360342678) (lf 135254360342678)) (lf 3187075) (lf 136347495546896))) (node (node (node (lf 10000343173) (lf 9298023790048298139676) (lf 10000343173) (lf 10000343173)) (node (lf 12617924756) (lf 9002677715489687502856) (lf 12617924756) (lf 12617924756)) (node (lf 7852564549) (lf 1062970465587003448) (lf 7852564549) (lf 7852564549)) (lf 3178841)) (node (node (lf 10403094675) (lf 963872580610670650) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779568160) (lf 7231871351402665394188) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852679219) (lf 783715955829489692)) (node (node (lf 8043618171440365453450) (lf 860264503768612872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1941645) (lf 990873288056438804) (lf 1941645) (lf 1941645)) (lf 114852565098911132447113276) (lf 10939662420)) (node (node (lf 1400995) (lf 882810541465698342) (lf 1400995) (lf 1400995)) (node (lf 1549304248285069336) (lf 765703199876530214) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 3326229) (lf 9150287705672744402968))) (node (node (node (lf 13356032135) (lf 819750795330633774) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136281) (lf 8707628889501600137224) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577798375) (lf 8560181070686570725444) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 86321931657363) (lf 981890277923471424) (lf 86321931657363) (lf 86321931657363)) (node (lf 1613893) (lf 882782497342423052) (lf 1613893) (lf 1613893)) (lf 139104933028083) (lf 95668451049518)) (node (node (lf 121506572230797) (lf 1098953083654496264) (lf 121506572230797) (lf 121506572230797)) (node (lf 981902380672499858) (lf 9003001981259928535060) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445872513899808129212) (lf 864774695634010128)) (node (node (lf 1908873) (lf 108858027065400) (lf 1908873) (lf 1908873)) (node (lf 68725718605853) (lf 1044928579018096682) (lf 68725718605853) (lf 68725718605853)) (lf 3162407) (lf 864774696171208728)))) (node (node (node (node (lf 155655) (lf 963853888913047576) (lf 155655) (lf 155655)) (node (lf 7315365901) (lf 1062958370959122502) (lf 7315365901) (lf 7315365901)) (node (lf 843877) (lf 1062947375842525234) (lf 843877) (lf 843877)) (lf 3408193)) (node (node (lf 11476885643) (lf 9150422830154240180278) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311931) (lf 8707754990291166740488) (lf 68723839311931) (lf 68723839311931)) (lf 15906726091) (lf 3506559)) (node (node (lf 14429905047) (lf 7516880968) (lf 14429905047) (lf 14429905047)) (node (lf 57729259987013) (lf 8707754992490189996044) (lf 57729259987013) (lf 57729259987013)) (lf 8121131113) (lf 105564055650368)) (node (node (lf 221199) (lf 747678908379611156) (lf 221199) (lf 221199)) (node (lf 64327672045637) (lf 107756703383588) (lf 64327672045637) (lf 64327672045637)) (lf 8658067569) (lf 1116992771199516688))) (node (node (node (lf 7158066364012550996100) (lf 819740899323330588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1573038) (lf 6936606350433440595976) (lf 1573038) (lf 1573038)) (node (lf 1925315) (lf 945863679390810168) (lf 1925315) (lf 1925315)) (lf 3162443)) (node (node (lf 11745222791) (lf 1135007169977679926) (lf 11745222791) (lf 11745222791)) (node (lf 139101174472861) (lf 765688905285795852) (lf 139101174472861) (lf 139101174472861)) (lf 7584210991) (lf 783715955561054232)) (node (node (lf 3959660571) (lf 981902372551442510) (lf 3959660571) (lf 3959660571)) (node (lf 14698504331) (lf 1062930883167944724) (lf 14698504331) (lf 14698504331)) (lf 16980599027) (lf 10939662408)) (node (node (lf 4362346521) (lf 108864469516324) (lf 4362346521) (lf 4362346521)) (node (lf 8120885333) (lf 1044942872669356068) (lf 8120885333) (lf 8120885333)) (lf 3350935) (lf 136347495596048))) (node (node (node (lf 13221666949) (lf 1116978477548503068) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 846751500763168776) (lf 1499191) (lf 1499191)) (node (lf 16443580645) (lf 7305793462074738245692) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 14161207443) (lf 1135009369000935482) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 7231889365801174908940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16443662547) (lf 89620667236380)) (node (node (lf 51129237020685) (lf 74773166325768) (lf 51129237020685) (lf 51129237020685)) (node (lf 1062970471896088716) (lf 7231970434992514236436) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 139105067245757) (lf 981902379597906006)) (node (node (lf 10846928735012479320070) (lf 1044926379995160614) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 104576584825608357357961242) (lf 1062940778772758566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490077) (lf 9297942723055982067736))) (node (node (node (lf 9740205138888510980100) (lf 837765195719196718) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1405189058732695576) (lf 882780298319167496) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16577781959) (lf 9002956971651933814852) (lf 16577781959) (lf 16577781959)) (lf 3482023)) (node (node (lf 10537345173) (lf 981890277923520576) (lf 10537345173) (lf 10537345173)) (node (lf 97926681115941660810297348) (lf 1044912086343680012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980582645) (lf 1116999921649516590)) (node (node (lf 121506840682645) (lf 860278797688422412) (lf 121506840682645) (lf 121506840682645)) (node (lf 6241820755) (lf 765703198936973348) (lf 6241820755) (lf 6241820755)) (lf 1056879) (lf 963853888912556048)) (node (node (lf 90068884532267569981440010) (lf 882808887433527356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12839492372788973043740) (lf 8560136020396645777450) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3391789) (lf 864774698855563288)))) (node (node (node (node (lf 1138821) (lf 9150548914451132366872) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 1098989367538212938) (lf 25841409253391) (lf 25841409253391)) (node (lf 942187) (lf 7305793456577180106802) (lf 942187) (lf 942187)) (lf 3547567)) (node (node (lf 1155085) (lf 864791191529979958) (lf 1155085) (lf 1155085)) (node (lf 4362575901) (lf 9003056017858387312648) (lf 4362575901) (lf 4362575901)) (lf 16846250187) (lf 105564055535632)) (node (node (lf 31337759285257) (lf 1117010363385823304) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259986953) (lf 8707854071681992327180) (lf 57729259986953) (lf 57729259986953)) (lf 136905775554793) (lf 963877535526600768)) (node (node (lf 1319063) (lf 909808494965243924) (lf 1319063) (lf 1319063)) (node (lf 1761367) (lf 127550328602660) (lf 1761367) (lf 1761367)) (lf 8657969217) (lf 105557948629008))) (node (node (node (lf 4630585349) (lf 837755297832845340) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 8707493781512778776584) (lf 16308953267) (lf 16308953267)) (node (lf 8929278100447367282850) (lf 1098986069003108408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293515)) (node (node (lf 1224996691971784716) (lf 864793388271534138) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516155) (lf 891789696731217932) (lf 516155) (lf 516155)) (lf 131407344877742) (lf 878307490654584856)) (node (node (lf 10537361547) (lf 1135043453861691470) (lf 10537361547) (lf 10537361547)) (node (lf 1941707) (lf 6936741465019331723284) (lf 1941707) (lf 1941707)) (lf 16846315707) (lf 138551552344136)) (node (node (lf 1319069) (lf 120952655151140) (lf 1319069) (lf 1319069)) (node (lf 8120885273) (lf 1062958370958917668) (lf 8120885273) (lf 8120885273)) (lf 3375377) (lf 1135043453861691408))) (node (node (node (lf 4765048839) (lf 1116978477548552220) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 1062924286098178056) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443547845) (lf 9002893916859104002108) (lf 16443547845) (lf 16443547845)) (lf 3277149)) (node (node (lf 1220629) (lf 9298276008120105762874) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 8707628891700623392780) (lf 565315) (lf 565315)) (lf 16846315731) (lf 107212853379100)) (node (node (lf 85837127663781805736280084) (lf 882810539452432392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033618231379) (lf 8707709960891962720276) (lf 50033618231379) (lf 50033618231379)) (lf 141304224719037) (lf 1135024766928781398)) (node (node (lf 11745419399) (lf 891806191083634730) (lf 11745419399) (lf 11745419399)) (node (lf 1126020867820241098) (lf 9003074048749571244070) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3473695) (lf 819738700702728216))) (node (node (node (lf 10268778631) (lf 95663149350958) (lf 10268778631) (lf 10268778631)) (node (lf 138001394393267) (lf 1062924286098341896) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642313) (lf 9003056050843736145988) (lf 66528037642313) (lf 66528037642313)) (lf 3309941)) (node (node (lf 1237015) (lf 9150548936441364922432) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 7305757406889440149516) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 107214598209590)) (node (node (lf 121506572181645) (lf 882810539720867852) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132995625029) (lf 846770192460890148) (lf 51132995625029) (lf 51132995625029)) (lf 909407) (lf 1134990677302771728)) (node (node (lf 1053944579064422562) (lf 891820484734795844) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832853149) (lf 8560172049193664806954) (lf 14832853149) (lf 14832853149)) (lf 3408175) (lf 83568521445400)))) (node (node (node (node (lf 1138823) (lf 1134990677303492632) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 1098999263142862940) (lf 11745452175) (lf 11745452175)) (node (lf 1990885) (lf 7748524321546269409330) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 85771370446980) (lf 100063074910262) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953559227) (lf 666609714423037964) (lf 12953559227) (lf 12953559227)) (lf 1941613) (lf 10939383824)) (node (node (lf 84122774184073) (lf 136347495825480) (lf 84122774184073) (lf 84122774184073)) (node (lf 7047028745) (lf 9003074034455920082956) (lf 7047028745) (lf 7047028745)) (lf 140754200477940) (lf 1116998271643877440)) (node (node (lf 1564827) (lf 1062930883168428052) (lf 1564827) (lf 1564827)) (node (lf 118211661586583) (lf 891816085010481188) (lf 118211661586583) (lf 118211661586583)) (lf 2105593) (lf 5637734416))) (node (node (node (lf 2483200005) (lf 864776895194464284) (lf 2483200005) (lf 2483200005)) (node (lf 12685041813) (lf 666607515399782408) (lf 12685041813) (lf 12685041813)) (node (lf 7047258149) (lf 1062960569982206008) (lf 7047258149) (lf 7047258149)) (lf 3539279)) (node (node (lf 3422724115) (lf 102260219117626) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 1098955282677268492) (lf 1564859) (lf 1564859)) (lf 1657395039200723048) (lf 963877532842246168)) (node (node (lf 14698111123) (lf 136347495825492) (lf 14698111123) (lf 14698111123)) (node (lf 1941701) (lf 7748434233061047418900) (lf 1941701) (lf 1941701)) (lf 68727329366109) (lf 136350381572174)) (node (node (lf 303139) (lf 129749620613156) (lf 303139) (lf 303139)) (node (lf 8120770585) (lf 1098999263142838308) (lf 8120770585) (lf 8120770585)) (lf 3522833) (lf 7084252369413516525592))) (node (node (node (lf 11208351879) (lf 1134992876326518812) (lf 11208351879) (lf 11208351879)) (node (lf 1107989974220062870) (lf 6936741458422261956616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047274535) (lf 8560280145480326545468) (lf 7047274535) (lf 7047274535)) (lf 3228003)) (node (node (lf 10182981046451145187346) (lf 1116998268757803072) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1614019) (lf 7231925394598193938444) (lf 1614019) (lf 1614019)) (lf 68727597867093) (lf 1116999920441557020)) (node (node (lf 86322065875085) (lf 909801897895477256) (lf 86322065875085) (lf 86322065875085)) (node (lf 102158438020455122562727954) (lf 9002893894868871446548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104127525053) (lf 138549404860528)) (node (node (lf 8486322024707295297670) (lf 1062954526829281322) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126020317460381850) (lf 882798990016839722) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195173) (lf 837753099212242968))) (node (node (node (lf 5033271307) (lf 1116988373153202222) (lf 5033271307) (lf 5033271307)) (node (lf 7010609527555859234970) (lf 8560136001704948105224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16712016103) (lf 9003074066341757288518) (lf 16712016103) (lf 16712016103)) (lf 3219847)) (node (node (lf 10268893331) (lf 5637783624) (lf 10268893331) (lf 10268893331)) (node (lf 98531217785703672605851654) (lf 8707709956493916209164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130743) (lf 102265520717882)) (node (node (lf 8117288054694580748428) (lf 945832893937762316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734814781461) (lf 1044928579017981988) (lf 46734814781461) (lf 46734814781461)) (lf 2105583) (lf 1134992876326060048)) (node (node (lf 2885984269) (lf 1044942872669577284) (lf 2885984269) (lf 2885984269)) (node (lf 1810589) (lf 8707755008982864412714) (lf 1810589) (lf 1810589)) (lf 3211577) (lf 1116976278525247512))))) (node (node (node (node (node (lf 155653) (lf 83570400542744) (lf 155653) (lf 155653)) (node (lf 4093943821) (lf 945864779774967878) (lf 4093943821) (lf 4093943821)) (node (lf 2105565) (lf 9003074050948594499626) (lf 2105565) (lf 2105565)) (lf 3506491)) (node (node (lf 13624254603) (lf 1116988373153480750) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 8707745983091911983112) (lf 1548349) (lf 1548349)) (lf 7181262891) (lf 3539325)) (node (node (lf 14429642899) (lf 138546787237960) (lf 14429642899) (lf 14429642899)) (node (lf 126457193447558) (lf 8707745985290935238668) (lf 126457193447558) (lf 126457193447558)) (lf 16577650871) (lf 1135009371618508858)) (node (node (lf 270363) (lf 1062926485121916940) (lf 270363) (lf 270363)) (node (lf 7852433477) (lf 891810587452260388) (lf 7852433477) (lf 7852433477)) (lf 1153058960071049406) (lf 864791188308672528))) (node (node (node (lf 1597579) (lf 9297942725255005323292) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 630578717038575624) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892547) (lf 1044938474622779448) (lf 1892547) (lf 1892547)) (lf 3227975)) (node (node (lf 5301739535) (lf 1135007169977630774) (lf 5301739535) (lf 5301739535)) (node (lf 139100906021021) (lf 8707529812508821061644) (lf 139100906021021) (lf 139100906021021)) (lf 1957999) (lf 136350381572112)) (node (node (lf 84122707067016) (lf 7516880974) (lf 84122707067016) (lf 84122707067016)) (node (lf 12175328519691862294538) (lf 882786895388770324) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8389615707) (lf 13086867528)) (node (node (lf 2214830097) (lf 103360468844580) (lf 2214830097) (lf 2214830097)) (node (lf 135254360244374) (lf 891820483057057828) (lf 135254360244374) (lf 135254360244374)) (lf 3219847) (lf 117653516222480))) (node (node (node (lf 13221568645) (lf 85767142047772) (lf 13221568645) (lf 13221568645)) (node (lf 16376103090) (lf 747672307484622856) (lf 16376103090) (lf 16376103090)) (node (lf 7852564517) (lf 1098999263142838328) (lf 7852564517) (lf 7852564517)) (lf 3211609)) (node (node (lf 12013707411) (lf 1135009369000886330) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 8707610877302113878028) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7718199347) (lf 837759151358033948)) (node (node (lf 1286173) (lf 630578720997998600) (lf 1286173) (lf 1286173)) (node (lf 14832672909) (lf 1044916484390191124) (lf 14832672909) (lf 14832672909)) (lf 114852675792886373586534460) (lf 13087146068)) (node (node (lf 1466531) (lf 882796792805621798) (lf 1466531) (lf 1466531)) (node (lf 1549304248150851608) (lf 7231889380094826070054) (lf 1549304248150851608) (lf 1549304248150851608)) (lf 3375389) (lf 9297861658262689251352))) (node (node (node (lf 7305658333200028598407) (lf 7084387489496965791790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023577) (lf 801715504221143048) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 8707755023276515573828) (lf 15638257863) (lf 15638257863)) (lf 3375473)) (node (node (lf 10268876947) (lf 1116998268757852224) (lf 10268876947) (lf 10268876947)) (node (lf 11953940565910847266882) (lf 909804095509299212) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16712114419) (lf 963865988708352046)) (node (node (lf 121508719730843) (lf 666609717040283660) (lf 121508719730843) (lf 121508719730843)) (node (lf 1089988771729391762) (lf 8707908119275567382548) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9335178535360133824700) (lf 83567715745808)) (node (node (lf 15570616456) (lf 115455096930360) (lf 15570616456) (lf 15570616456)) (node (lf 68725718556701) (lf 1062942977796014122) (lf 68725718556701) (lf 68725718556701)) (lf 3227943) (lf 864774696573861912)))) (node (node (node (node (lf 155659) (lf 83570400591896) (lf 155659) (lf 155659)) (node (lf 1351139265865924620) (lf 990902975072010314) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 876645) (lf 7231970451485188653106) (lf 876645) (lf 876645)) (lf 3473729)) (node (node (lf 13624369291) (lf 864791188845625398) (lf 13624369291) (lf 13624369291)) (node (lf 4094124061) (lf 8707773004689676255240) (lf 4094124061) (lf 4094124061)) (lf 15906726059) (lf 89620666875920)) (node (node (lf 7896026202252887867526) (lf 136347495596104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 40136939708425) (lf 8117513225325939146764) (lf 40136939708425) (lf 40136939708425)) (lf 66528306077753) (lf 107215269249088)) (node (node (lf 778267) (lf 81370236256276) (lf 778267) (lf 778267)) (node (lf 51132995510293) (lf 111055640920100) (lf 51132995510293) (lf 51132995510293)) (lf 8658067521) (lf 102260219002896))) (node (node (node (lf 872488965) (lf 819740899725983772) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 7231754255613330292744) (lf 1466419) (lf 1466419)) (node (lf 1925283) (lf 990899676335603768) (lf 1925283) (lf 1925283)) (lf 3195211)) (node (node (lf 95667109314694) (lf 1116992771199991862) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091037) (lf 76969572335628) (lf 16980091037) (lf 16980091037)) (lf 7449731119) (lf 878301993096364056)) (node (node (lf 6107144219) (lf 1135024762163740750) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173196812426) (lf 1098959680723779604) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980599019) (lf 136352529055816)) (node (node (lf 4362346513) (lf 108858027065380) (lf 4362346513) (lf 4362346513)) (node (lf 5839167513) (lf 1062957271447273508) (lf 5839167513) (lf 5839167513)) (lf 3211529) (lf 138546787287056))) (node (node (node (lf 882786900221427845) (lf 1134992876326420508) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339772796967) (lf 882780298319003656) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241477) (lf 7748515319844572790844) (lf 15638241477) (lf 15638241477)) (lf 3539291)) (node (node (lf 12013756563) (lf 9150566947541339553850) (lf 12013756563) (lf 12013756563)) (node (lf 12953559201) (lf 7305676342096147333132) (lf 12953559201) (lf 12953559201)) (lf 16443662515) (lf 107212853280796)) (node (node (lf 51131384569877) (lf 860280996443275272) (lf 51131384569877) (lf 51131384569877)) (node (lf 12322920488879339945998) (lf 7305757411287486660628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139105067180221) (lf 117658683834454)) (node (node (lf 10847144907794593103878) (lf 1062954526560845862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510733439179) (lf 8707709970787567370278) (lf 121510733439179) (lf 121510733439179)) (lf 3522845) (lf 6863008534118911098904))) (node (node (node (lf 9740205143286557491204) (lf 9150422825756193669166) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 94905178124558541550665754) (lf 891787497708126216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 8707854102468317904964) (lf 16577781927) (lf 16577781927)) (lf 3506545)) (node (node (lf 10268876933) (lf 105560633147456) (lf 10268876933) (lf 10268876933)) (node (lf 11953940565910645915652) (lf 1062926485121597452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712114405) (lf 1135002774548742190)) (node (node (lf 103914654638221) (lf 747674510333100044) (lf 103914654638221) (lf 103914654638221)) (node (lf 5704933445) (lf 91263223513124) (lf 5704933445) (lf 5704933445)) (lf 1056863) (lf 981868287690473488)) (node (node (lf 102816082649227) (lf 891816086688284732) (lf 102816082649227) (lf 102816082649227)) (node (lf 1567320846287667228) (lf 8707709972986590625834) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3457325) (lf 9150449835259330035736)))) (node (node (node (node (lf 1204357) (lf 981868289167409176) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 990907373118521426) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 106994141370981130044981282) (lf 7748515314347014651954) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 1946296333) (lf 9298023804341949300790) (lf 1946296333) (lf 1946296333)) (node (lf 8389140541) (lf 9003074032256896827400) (lf 8389140541) (lf 8389140541)) (lf 16846250155) (lf 107215269134352)) (node (node (lf 1677893641) (lf 1135024762163740744) (lf 1677893641) (lf 1677893641)) (node (lf 7047028805) (lf 9003001976861882023948) (lf 7047028805) (lf 7047028805)) (lf 141303956283625) (lf 981890282822516800)) (node (node (lf 1319055) (lf 945837291984273428) (lf 1319055) (lf 1319055)) (node (lf 5839151175) (lf 129749620293668) (lf 5839151175) (lf 5839151175)) (lf 17249050873) (lf 105558753935376))) (node (node (node (lf 1409392645) (lf 837755298235498524) (lf 1409392645) (lf 1409392645)) (node (lf 12550824083) (lf 9002641686692668473352) (lf 12550824083) (lf 12550824083)) (node (lf 7315726437) (lf 990900775847247928) (lf 7315726437) (lf 7315726437)) (lf 3342667)) (node (node (lf 1224996691971784712) (lf 864793388674187322) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516151) (lf 990868890009763852) (lf 516151) (lf 516151)) (lf 70926084186217) (lf 107212584845336)) (node (node (lf 12550643867) (lf 117655261069396) (lf 12550643867) (lf 12550643867)) (node (lf 1663117) (lf 8707628896098669903892) (lf 1663117) (lf 1663117)) (lf 16846250171) (lf 13086916686)) (node (node (lf 12953329817) (lf 127556167467044) (lf 12953329817) (lf 12953329817)) (node (lf 8120868937) (lf 990907372917112868) (lf 8120868937) (lf 8120868937)) (lf 3408145) (lf 6420169582758764707864))) (node (node (node (lf 9597689991) (lf 1134992876326469660) (lf 9597689991) (lf 9597689991)) (node (lf 855784546461073558) (lf 7231871349203642138632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1099008067021611204) (lf 8560181066288524214332) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3318163)) (node (node (lf 15944596496403) (lf 105558351347776) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 9002776796880513089548) (lf 581699) (lf 581699)) (lf 16846315699) (lf 963877533110681628)) (node (node (lf 85837127663781805736280076) (lf 882780300131205128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102158438020456222141603906) (lf 7748515297854340235284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141304224653501) (lf 119857707090010)) (node (node (lf 15503581351) (lf 909820589593149482) (lf 15503581351) (lf 15503581351)) (node (lf 990912328639266970) (lf 801734195918815274) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490079) (lf 819738702581776408))) (node (node (node (lf 10268778629) (lf 1116988373153153070) (lf 10268778629) (lf 10268778629)) (node (lf 103916399583387) (lf 1098953083654176776) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282160193960349040712) (lf 9003074065242245660740) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342709)) (node (node (lf 3691192343) (lf 9150566950839874437184) (lf 3691192343) (lf 3691192343)) (node (lf 47834058006599) (lf 7748479264659274694668) (lf 47834058006599) (lf 47834058006599)) (lf 16712130803) (lf 100066497790006)) (node (node (lf 121508719730837) (lf 882782499154460684) (lf 121508719730837) (lf 121508719730837)) (node (lf 64327672045651) (lf 882798990016725028) (lf 64327672045651) (lf 64327672045651)) (lf 115457138689183988937637950) (lf 864776894657298448)) (node (node (lf 1053937981793255562) (lf 909834883244310596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16980353243) (lf 8707746001783609655338) (lf 16980353243) (lf 16980353243)) (lf 3506479) (lf 963853888912949272)))) (node (node (node (node (lf 1204359) (lf 9298275989428408090648) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 1062977068226936936) (lf 16040452267) (lf 16040452267)) (node (lf 1876163) (lf 9002902918560800620594) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 1171471) (lf 1116992771199664182) (lf 1171471) (lf 1171471)) (node (lf 106115557187741) (lf 6936642381429482881036) (lf 106115557187741) (lf 106115557187741)) (lf 8389533805) (lf 13086916624)) (node (node (lf 88520954912905) (lf 138546787516488) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663051) (lf 765693303332306964) (lf 1663051) (lf 1663051)) (lf 136905708437736) (lf 1116999922857476160)) (node (node (lf 1237135) (lf 105014500835364) (lf 1237135) (lf 1237135)) (node (lf 135804116066455) (lf 990895278289027108) (lf 135804116066455) (lf 135804116066455)) (lf 17249018049) (lf 7516782608))) (node (node (node (lf 4630683653) (lf 864776895597117468) (lf 4630683653) (lf 4630683653)) (node (lf 16443220147) (lf 6936642379230459625480) (lf 16443220147) (lf 16443220147)) (node (lf 7852630117) (lf 1062964968028782648) (lf 7852630117) (lf 7852630117)) (lf 3162451)) (node (node (lf 5570207763) (lf 102262098165818) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 6272640659568023879692) (lf 1564855) (lf 1564855)) (lf 1657395039200706664) (lf 89620399128600)) (node (node (lf 12550627467) (lf 138546787516500) (lf 12550627467) (lf 12550627467)) (node (lf 1613965) (lf 846758097833099284) (lf 1613965) (lf 1613965)) (lf 114852675792889672658419772) (lf 136352529055822)) (node (node (lf 319523) (lf 134148203995172) (lf 319523) (lf 319523)) (node (lf 1549304248285167688) (lf 1062977062656868388) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3178773) (lf 702645109988229144))) (node (node (node (lf 13355835527) (lf 1116978477548830748) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 7231889363602151653384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927719) (lf 8707908141265799938108) (lf 7449927719) (lf 7449927719)) (lf 3260771)) (node (node (lf 10182981044251920580612) (lf 1135012667535720512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 7305712370893166362636) (lf 1630403) (lf 1630403)) (lf 112434676557187077582389332) (lf 1134996726765027356)) (node (node (lf 103914386186389) (lf 945830694914506760) (lf 103914386186389) (lf 103914386186389)) (node (lf 102158438020456222074355730) (lf 8117513229723985657876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 9445872513900345131228) (lf 1135043458626453624)) (node (node (lf 1368201) (lf 1098971775352168490) (lf 1368201) (lf 1368201)) (node (lf 1810525) (lf 909820588183715882) (lf 1810525) (lf 1810525)) (lf 3260709) (lf 837753101091291160))) (node (node (node (lf 5033517067) (lf 963865983540953134) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150620029098) (lf 8707709954294892953608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712016101) (lf 9003002015344788996178) (lf 16712016101) (lf 16712016101)) (lf 3375485)) (node (node (lf 10268893319) (lf 117653516173384) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821732469624815622) (lf 9002857861673805905932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880279) (lf 102265520767034)) (node (node (lf 8117414157133615939732) (lf 990868890211549196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 64327135158293) (lf 1062942977795899428) (lf 64327135158293) (lf 64327135158293)) (lf 2105535) (lf 837765192095219728)) (node (node (lf 7315218469) (lf 1062957277017636932) (lf 7315218469) (lf 7315218469)) (node (lf 16980353181) (lf 8707809052178392956970) (lf 16980353181) (lf 16980353181)) (lf 3277113) (lf 1134990677303164952))))) (node (node (node (node (node (lf 286725) (lf 1116976278525296664) (lf 286725) (lf 286725)) (node (lf 7315365925) (lf 1044943978019749958) (lf 7315365925) (lf 7315365925)) (node (lf 1810593) (lf 882803388063350834) (lf 1810593) (lf 1810593)) (lf 3350935)) (node (node (lf 11476787339) (lf 9298276001523035996206) (lf 11476787339) (lf 11476787339)) (node (lf 4362575931) (lf 9002893888271801679880) (lf 4362575931) (lf 4362575931)) (lf 16040960235) (lf 3359103)) (node (node (lf 12282159239) (lf 117653516222536) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575395639430) (lf 9002893890470824935436) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9150697582724241866934) (lf 105564055601216)) (node (node (lf 270351) (lf 1098955282677751820) (lf 270351) (lf 270351)) (node (lf 5704818709) (lf 945853783786012708) (lf 5704818709) (lf 5704818709)) (lf 2105473) (lf 100060390408208))) (node (node (node (lf 1335443) (lf 7084369465202851627036) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 6272523563778688778248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892515) (lf 1062952873400696888) (lf 1892515) (lf 1892515)) (lf 3260743)) (node (node (lf 5301985295) (lf 100063075008566) (lf 5301985295) (lf 5301985295)) (node (lf 12953559197) (lf 9002677717688710758412) (lf 12953559197) (lf 12953559197)) (lf 7584211051) (lf 138549404860432)) (node (node (lf 87971199107208) (lf 136347495596110) (lf 87971199107208) (lf 87971199107208)) (node (lf 99740291233317385788735498) (lf 945837291111481364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8389615675) (lf 13086916680)) (node (node (lf 4362346525) (lf 107764957872164) (lf 4362346525) (lf 4362346525)) (node (lf 1108003719927611542) (lf 945863679390810148) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3285391) (lf 119852807913488))) (node (node (node (lf 10000375941) (lf 85767544700956) (lf 10000375941) (lf 10000375941)) (node (lf 16376021140) (lf 765686706262540296) (lf 16376021140) (lf 16376021140)) (node (lf 6778560549) (lf 1062977062656868408) (lf 6778560549) (lf 6778560549)) (lf 3277145)) (node (node (lf 14161191059) (lf 102262098264122) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 765688906225369100) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577896691) (lf 864780749122306076)) (node (node (lf 18143888187405) (lf 666607518017028104) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906414733) (lf 1062930883168108564) (lf 15906414733) (lf 15906414733)) (lf 139105067245805) (lf 136352529055828)) (node (node (lf 1315106069256880132) (lf 909818390569893926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1794139) (lf 8707628905994274553894) (lf 1794139) (lf 1794139)) (lf 3391773) (lf 6862972505321892069400))) (node (node (node (lf 1122313) (lf 837765193034842158) (lf 1122313) (lf 1122313)) (node (lf 1405189058262908952) (lf 7231925392399170682888) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16040911047) (lf 8117513256112264724548) (lf 16040911047) (lf 16040911047)) (lf 3408241)) (node (node (lf 10537312403) (lf 1135012667535769664) (lf 10537312403) (lf 10537312403)) (node (lf 11953868501719538221060) (lf 945832893065134092) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16980549875) (lf 95668451278894)) (node (node (lf 88521223348365) (lf 105012755988492) (lf 88521223348365) (lf 88521223348365)) (node (lf 1089990970752647314) (lf 9003056024455457079316) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9445872510601273245884) (lf 83568118398992)) (node (node (lf 1400875) (lf 127550328922168) (lf 1400875) (lf 1400875)) (node (lf 1567320846287716436) (lf 1098971775351849002) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3309863) (lf 864774696976515096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278525345816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265865875468) (lf 1044946171204460618) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 942181) (lf 7305757427780161077298) (lf 942181) (lf 942181)) (lf 3506497)) (node (node (lf 13624500363) (lf 864791189248278582) (lf 13624500363) (lf 13624500363)) (node (lf 8389107771) (lf 8707854069482969071624) (lf 8389107771) (lf 8389107771)) (lf 16040943819) (lf 95668450738192)) (node (node (lf 1253401) (lf 138546787287112) (lf 1253401) (lf 1253401)) (node (lf 7047028807) (lf 9002956940865608237068) (lf 7047028807) (lf 7047028807)) (lf 8121131065) (lf 105564055699520)) (node (node (lf 86441664369572614215221262) (lf 882786897200971796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327672045589) (lf 115454224302116) (lf 64327672045589) (lf 64327672045589)) (lf 8658034801) (lf 1116994970222805008))) (node (node (node (lf 1409359877) (lf 9150404801462079504412) (lf 1409359877) (lf 1409359877)) (node (lf 12550856883) (lf 7305541231908302716936) (lf 12550856883) (lf 12550856883)) (node (lf 1990851) (lf 1044942872669356088) (lf 1990851) (lf 1990851)) (lf 3244363)) (node (node (lf 10035172900632860393480) (lf 9298276005921082507318) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1135012671898730652) (lf 846753699786424332) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16040943791) (lf 837759151089598488)) (node (node (lf 6107389979) (lf 119854284357710) (lf 6107389979) (lf 6107389979)) (node (lf 1663173) (lf 6936723450620822208532) (lf 1663173) (lf 1663173)) (lf 16980599003) (lf 138546787188771)) (node (node (lf 10805813401) (lf 111057050353700) (lf 10805813401) (lf 10805813401)) (node (lf 8120885321) (lf 1098986069003108388) (lf 8120885321) (lf 8120885321)) (lf 3293449) (lf 136347495825424))) (node (node (node (lf 2617319431) (lf 85767544750108) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 891787497707962376) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443613413) (lf 8560172059089269456956) (lf 16443613413) (lf 16443613413)) (lf 3178845)) (node (node (lf 14161240211) (lf 1116994970223247418) (lf 14161240211) (lf 14161240211)) (node (lf 17248559293) (lf 8117333081340843999244) (lf 17248559293) (lf 17248559293)) (lf 16577880275) (lf 89620667285532)) (node (node (lf 51131384569869) (lf 801715506838388744) (lf 51131384569869) (lf 51131384569869)) (node (lf 12322920488879339913230) (lf 7748479269057321205780) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 141304224719085) (lf 117660831318102)) (node (node (lf 10847144912192639614982) (lf 882810541734133802) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 138003542139091) (lf 7305793449980110340134) (lf 138003542139091) (lf 138003542139091)) (lf 3359007) (lf 819738699897421848))) (node (node (node (lf 9740205143287027277830) (lf 9297996778346138517550) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 94905178124558541550600218) (lf 990866690986672136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 9003002007648207601732) (lf 15503777959) (lf 15503777959)) (lf 3539313)) (node (node (lf 10537312389) (lf 1116998268757901376) (lf 10537312389) (lf 10537312389)) (node (lf 15369543813) (lf 1098955282677432332) (lf 15369543813) (lf 15369543813)) (lf 16980549861) (lf 878307492667850806)) (node (node (lf 121508719763613) (lf 860280996711710732) (lf 121508719763613) (lf 121508719763613)) (node (lf 7852433491) (lf 1062940778772611108) (lf 7852433491) (lf 7852433491)) (lf 1007727) (lf 83570400100368)) (node (node (lf 129205167055019) (lf 909830485197799484) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810651) (lf 7305793452179133595690) (lf 1810651) (lf 1810651)) (lf 3506477) (lf 9298023787849274884120)))) (node (node (node (node (lf 1335429) (lf 9150566928849641881624) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 1044950569250971730) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1892581) (lf 8707746006181656166450) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 10537246859) (lf 100060793208886) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311901) (lf 666609713080860684) (lf 68723839311901) (lf 68723839311901)) (lf 15772246187) (lf 10939334672)) (node (node (lf 3825410069) (lf 119854284357704) (lf 3825410069) (lf 3825410069)) (node (lf 4899512329) (lf 8707908114877520871436) (lf 4899512329) (lf 4899512329)) (lf 1153058410315284712) (lf 105564055928896)) (node (node (lf 1269911) (lf 990873288258060308) (lf 1269911) (lf 1269911)) (node (lf 7986667603) (lf 134148203675684) (lf 7986667603) (lf 7986667603)) (lf 2105597) (lf 1116998268757737488))) (node (node (node (lf 2483134469) (lf 9150422815860589019164) (lf 2483134469) (lf 2483134469)) (node (lf 16308986035) (lf 666607514057605128) (lf 16308986035) (lf 16308986035)) (node (lf 7852597349) (lf 1044943972181000248) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 1224996691971768328) (lf 9150449853951027707962) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516143) (lf 1044912086343516172) (lf 516143) (lf 516143)) (lf 1657386792662171752) (lf 107212584943640)) (node (node (lf 14698127515) (lf 1117010363385823316) (lf 14698127515) (lf 14698127515)) (node (lf 13624713357) (lf 7231925398996240449556) (lf 13624713357) (lf 13624713357)) (lf 16846119099) (lf 117660831105102)) (node (node (lf 1319065) (lf 127550328922148) (lf 1319065) (lf 1319065)) (node (lf 5704851481) (lf 1098993765584617508) (lf 5704851481) (lf 5704851481)) (lf 3457297) (lf 6715317487938654404632))) (node (node (node (lf 10134560903) (lf 85769423847452) (lf 10134560903) (lf 10134560903)) (node (lf 1107989974220161190) (lf 8707610875103090622472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892455) (lf 8707755018878469062716) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 15944596496389) (lf 105558754000960) (lf 15944596496389) (lf 15944596496389)) (node (lf 614467) (lf 801717703244398604) (lf 614467) (lf 614467)) (lf 16309182643) (lf 981874339434151964)) (node (node (lf 85837127663780156267462668) (lf 891817738707189768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102157552558725185994768402) (lf 8117450179329202356244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 139104664527037) (lf 1117012567442522202)) (node (node (lf 12282290311) (lf 990885382885965866) (lf 12282290311) (lf 12282290311)) (node (lf 1126020867820241050) (lf 7231925411090868355114) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3522847) (lf 9297978751853001097240))) (node (node (node (lf 83572078723204) (lf 1135002771931070510) (lf 83572078723204) (lf 83572078723204)) (node (lf 138001394393259) (lf 7231970428395444469768) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282196222757368004680) (lf 8707773038774536716358) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3252619)) (node (node (lf 5838675991) (lf 1116998268758130752) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768226848834) (lf 8117414146134136815628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16712130791) (lf 1116999922186387510)) (node (node (lf 121508719730829) (lf 891789698409218060) (lf 121508719730829) (lf 121508719730829)) (node (lf 51132995624981) (lf 891806189405683748) (lf 51132995624981) (lf 51132995624981)) (lf 2105595) (lf 85766739034128)) (node (node (lf 1053944578863022218) (lf 945863680263340100) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 139103053766813) (lf 9002893906963499352106) (lf 139103053766813) (lf 139103053766813)) (lf 3359031) (lf 981868287690866712)))) (node (node (node (node (lf 1335431) (lf 6862972507520915324956) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 1062977062656868447) (lf 11745419407) (lf 11745419407)) (node (lf 1876131) (lf 9002956961756329164850) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 1140973579) (lf 1135007169977581622) (lf 1140973579) (lf 1140973579)) (node (lf 139101174472891) (lf 7231790286609372577804) (lf 139101174472891) (lf 139101174472891)) (lf 16980484331) (lf 117660831105040)) (node (node (lf 720660063086346376) (lf 1135043453861691464) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12175328519692063694914) (lf 801722100888141844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 140754200477928) (lf 1135012670153392192)) (node (node (lf 855771900466610318) (lf 105014769303588) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 135254360342726) (lf 1044938474622779428) (lf 135254360342726) (lf 135254360342726)) (lf 2105537) (lf 136347495497744))) (node (node (node (lf 4630814725) (lf 864776895999770652) (lf 4630814725) (lf 4630814725)) (node (lf 16443138197) (lf 7231790284410349322248) (lf 16443138197) (lf 16443138197)) (node (lf 7315693637) (lf 1098993765584617528) (lf 7315693637) (lf 7315693637)) (lf 3227987)) (node (node (lf 5570453523) (lf 1116994970222919738) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 747674507715854348) (lf 1564847) (lf 1564847)) (lf 1990771) (lf 1116999920173121560)) (node (node (lf 14698111115) (lf 1135043453861691476) (lf 14698111115) (lf 14698111115)) (node (lf 1941725) (lf 882786895388934164) (lf 1941725) (lf 1941725)) (lf 114852675792889672658288700) (lf 117660831105108)) (node (node (lf 352291) (lf 860280998456541222) (lf 352291) (lf 352291)) (node (lf 1549285556453179416) (lf 1099005860212703268) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3277077) (lf 702645110390882328))) (node (node (node (lf 11208417415) (lf 1134992876326748188) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558553) (lf 7305676339897124077576) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 9003074060844199149628) (lf 6912794663) (lf 6912794663)) (lf 3178857)) (node (node (lf 10182981046450943836164) (lf 105558754050112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 8707664920497642422284) (lf 1663171) (lf 1663171)) (lf 13724918087124272316500) (lf 819750800632234030)) (node (node (lf 121506572230805) (lf 1044909887320743944) (lf 121506572230805) (lf 121506572230805)) (node (lf 133605361377491) (lf 8707809040083765051412) (lf 133605361377491) (lf 133605361377491)) (lf 9445872513900345131196) (lf 702645106632753168)) (node (node (lf 1908903) (lf 882803389875388466) (lf 1908903) (lf 1908903)) (node (lf 68725718605909) (lf 945849385739550762) (lf 68725718605909) (lf 68725718605909)) (lf 3309861) (lf 9150422813661565763608))) (node (node (node (lf 9597722763) (lf 95665028497454) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150620029082) (lf 9002857859474782650376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136355080093924) (lf 9003074072938827055186) (lf 136355080093924) (lf 136355080093924)) (lf 3391869)) (node (node (lf 12282175639) (lf 119852807864392) (lf 12282175639) (lf 12282175639)) (node (lf 98531217821735768159698950) (lf 7305793435686459179020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577880247) (lf 963872585778118714)) (node (node (lf 8117414157133615939724) (lf 1044940126306500620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6241820741) (lf 1098971775351734308) (lf 6241820741) (lf 6241820741)) (lf 2056439) (lf 95663149137936)) (node (node (lf 4093992973) (lf 1062957271447494724) (lf 4093992973) (lf 4093992973)) (node (lf 778331) (lf 8707854088174666743850) (lf 778331) (lf 778331)) (lf 3326265) (lf 83568521494552))))))
set_option maxRecDepth 524288 in
private def p19154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c68d4d2d838e34ae2f0861e9a53028c0f480b31982349e2f885b29a4b069404a80a30956162c691c49d0d11348629b83da9a0712a46814d1f814a0d3c18984ba9a3b0b242f680b29a37341c68cc66f0971345e2e686849a2b04bc294826e9a27055464ccc990165344607f825a996732cc0aa4d0f8bda0b22686c58d0591342e09b83d89a1311bc1834ce38a4e19e425581e90cca17c43008ce3042915ae0a0853707b112f606c8152896f12f42b584b69a0f069c682c593059117b62dc860e841f0b2410785ed0c19340e052834c99f3198c25d42f589520bd41a7466f8c2219ba671c18b04dd331e0968525197b0d4c1e54cb98d0e02d2656c6370b65329605a8687097532760aa80b7193316dc2e44c8b8b4e186a644ccbf0a8132160ce81268d17015402b819e8d1302cc25c86878b7619ba340c0a501690a060e282808cff10dc64c467b99fe33e233cc58b197919de0d28c88842f0adc10b42c785620b1a338c2d3198d19ae1698cb88cd300f464e4657837632b231cc04119490b2e15882ca842b0adc10a41eb837e07aa193c2d7064d184e0d68c8a85ef0b5417b42fd85aa0bf20e7c1bd039d07360de81cc839706f40e5432385ae0c8a0e3c1bb038d0b1615882c485870ac416142e985a60ba21acc03d19090b9616982e485db0b4c17642d985b20d6217cc2d505f10bee16a82fa85ff0b5417f435585b20d521aec2d906b90d5e16c8356869b100c1a645cf8c26173a308c6130c2116ee30985ba831f195c0c745cb8cae172a303c6570c7116e632b85b88bc3181c2f045b18c0e16c2331c66b0cd117b633585ec8cbb1a0433f464b8d02192a301c6810c0517ae34085ea8cb31a2432c45a18d12168231bc6890c6d180634486008bef1a242fb465b8cc619c2329c6630ca5191e33186468bfb198c2fe46518cee1942317c6770c5d191633d86448bf719ec2fd45d58cf21752007c679001d18f633c863c8aeb1a2c2ba46598d0e15d220ac65d0829175e32d84148bab196420a418f8baa063a2e9c5d3031d173e2eb818e8b43173c0c7400f8b42003a136c2b304d909be159826e87970ffc1e5434f88060d3a190c2d706410c9616b8324863f0b5c18f435b85b20d6a643c387190d0bc616d82f099c30ae46704cdb8576338a236c2e108d932a602c8ca883070acc0c14cab85aa32aa061c2bb0185089e15f822683e3070c0f841f5838607d20f9c1c303e50cb616f832c84af0af412b425b857a096a12ec2bd04b90d86170836085070aec141427d857609f213dc2bb04f5076e0e081da83ef070c0fb4225810e08921b4c2e106d10d8e1708362860f0b741834255857a095212cc2bd04b108e60e28238860b0b74182430185ba0c02181c2dd06050d9e170836685a30ae41684ca38386336a339c2bd194517462e8818e8157137c30e8672815302ac054802a85d70b4c1754d01857a13ec07f825899ff0dbc1c4838516a90d96170836499fb0df463345cd8c261732178c04505e133ee15e80ff04a933e65ad837118d533de5b18c6f06f631f267ac5790afe1572679c2d3007a037466282ea86cb135c068836499e3011c2b34cef836e165c204427f857609fa676c1b7081133ae67481af032e05f2236c0c706cd0a0611c802b03da04f4140446988da11a42c24ce9835e047a673c28d052622da672c2e1018e0d92671c53104fd33862cc82d08cab0b841b245af8caa16ba66fc2b9036a0aa416842178146085a140c2bb0501337609a817e99b7125c04781f699b310e423b4cd7896212bc21942e785a60b9a66ac119022a2a6a669ca59022a2cc2668c57f0aee147a667c58b0a7d333608083a2999700e46634cc98322065c0904cc7887e0bb230ec6550c3932be0c88197024d170632a85c0993b0b4c0a58c9d195e331630f85c38c0e170a661c2b90b3e06e41684cc189560adc0518214997f19fc3408666997b12ac24e84b8858f16341634cbb996a16542c24129825211142208c7482532eb421e8bae824b04940c9812884a30ad412845218a42185a65cc03305d117c634485f08b8f1a042e34cb78202049a65ac52d0a5610ca659c18b016532c602380c10055060e294812f04d906060c08191030532be1c880bb01bd32b621d81c69957117c02982fc8b5b176c290c67b0b59147629085790a3932a620e84170609329e0d78122994b05b404d4ca38a0a042c12c4ca181023282315c62b0cf21852650c01b002601fc03b8c9f823a046c0cf4c9d888600f41c882ec99370df405e80de8cc3141408583a28c8317742dfc6630b7d178e28985150b09159e041809a818714d413e40c1818603040cf400788b6001c23b86410bc515962b285770acd18a62f386550c51188633c862a8b47168c3104007800e000422d81cc8c8319e432f45ff8202067a2d5c5ab0bfd169e2d386408b4b16943304c9988ee104426e46238b4a188a31fc62f0cee18fa64bc2db05e118ce2c584ba8b5316a43194c958cf2178a2f4c6770bd1324e22d84768b6f19ac2db4c91820a04240154c8f820e040c0154c8d81fa03ec0154c8b814602d2164c2b10591322604a80ae844b070411281f08afb064c0cb817e80bf15f42bb813504fd016e02d805f033d321e1b6837f16b93216169838705cd28de6428a37005a00c454b4a37990a28dc01b8a22990b00bc01a803b1449) (ReplayFast.packedGroup 6 0xc12703c05d033d1aee0eb825a8d731ae435d84329c0b069c0d681ab0ebd0d4e1a983e116b9347e25480a50c1e18342dc86070cc6347c05a4e03893a162c25c434f814a12a41a74d4f8372353a700c08303ed37fe2bd85810ab9145e2ca85169bfb06c416849d9807627626fdc17119e1104e1e48413129937e601886569bef05c46b24df58076071a4bfc0bd12fd34ee01f8d3a9be7020c0fa4df1807e0ba26eac03f1ba937be0248c969bdb0c546b14deb863219aa6f4c859012a1eaa6f3c48d03ed379624684a2939f0f244e74de3891a3786227855709450bee029845f05f519c6315867081bb037430f4ddf811e125c1964ddd8036026a6a2c25904b608cc0ec8432814f029c6a24ddb877e1916322861699f333e43064369818e0da26ecc05906050ff62cb83fd1b25375e14b82910fb103a62c6852501d134260318d0888eb358423a4dbb886e36ea6e9c053039937460fd8a628827104c1ad4dcf88ca0c1226ec50b09b9372e13881f69b8f14bc1e94dc1843235f26d8c45b009e0732191c07b09060c8a6d7c459062611da06ec5c301b9361e18482e89aaf14146c34d43806e00c45164c8b99160bb21e6c3cd08d934ae01f844705d92876223803f038d281e68689fd8b4218224edc1a71aad259e223896693b336c406f49cf817e13141ad4267849a099a4e1c03f088e071c2ef861d070e0bb24dcc5910595269e4d380de936b10644d5c42909e1269e2df861b05d922d614888b49307044c18c8cf292ff0dc46e0489184c60994448497388ca11fa4b7c44908fd19d66e3867492d7013c0364967807e195c2ef861d062a0baa4a9c015003a01da1bdc37b05d9253603d83c9064925261898dca9287250c4a4896b1ba225344a981fb04120cec4ed495392d637444a4896f03fa0cec4c1494d867a250e4b5895312ce250c4b58dd1129207ec4a649679292254c4b58dd112e625fc21d89a712cd25ce4b981fb139d2686288847692a725ac0ee895292af34ac32b495392a626844b5894912fe10ec4e1895705d2269e30f85e112a6252432b897e934325ac6e88949139e07f41a189fc928707744a1495392d607744a48031006e00fc4a9833d128525fe6a1897f13420d0c50e49a19292350c4b581fd134125fe6a1897f1292350c4b581fb134337444ec499f80f60c8a4b3c9490062281c174494992d607744d0899f129200b44b349a19b9e267c6e989a6933f267c4d089a7867a269a4cfc9ab12ce26e44da8203133d26d66e8896a9357268419d89a69343350c4da843912d6270c0ee895705d2185c2d289ab134214446d74a079a8625ac4e18319061a281a6cdc1191b3537560e38d2b05d1374e01f803312912236446826311b5255e185831912ad374615d82bd057e26760f9899d03e116be2d78dca9b9f07744b54dcd818a08e26e5c05100d916b601d81130b5934ee69d81c6929b07744a64d4383be25aa4e6c43b1a86195a4e4c403014e063a3b0c76104c21d8a4e1c2bd057e26fe237806303b52676210801b03b525ae4ce89c912d626fc4e18209067627324e4c9bf067a270a4dfc9bf13920dfc4ce8dc9807e111c696cd2d05d9371e2f081c69aab35540a94dc5823201b26e1c45905ed36e602c83069b5301f4242832493830a2414b88ca937f267415d82b91b7236a44e089bf03fa07ec4e6896b0ab605dc1574dc1822e03726ddc50b0712137a6d4c99d1b7634e46d44dbf899613c26dec0d109ae08e26dcc99d040e07e46dc489391ee098c4494dbb85760afc6da4db9939a26fc69cc2bb057e34e26dbc31505d136d604181f085fb0c4c22c805105f936ce22982f09b6319040e34daf8616116466c4dad857e0ae41154dab88ca0c1a6d4c9cd041225aa6d3c4c309bd369622682f09b47132c2364da1895612e26cfc5931a3b06b468e4d4789aa351a2a0c5270a8136760db8101081215e41d2434d814e0d32090c1010241366e01884450b5b01b42d681c69b33166c28d4d978b36364a6cac5ed059509b6095852704d9364e0d984089b23111c1754d8f991e00ac11882589b1b12a425c4cb18106070c6584d8b9b16311c2878c829b17142c2888c489b1312742a24d8782160e9a6c2c0cf0196067a6c1c04301e1333e29283df199d33860d88ce09a2b07a468a4d8184de0b246bfc6030c15358e6b182e89afb12340fa4d698a5235a2659c1a50b72172c65945d38ba602ca6bdc041013535e624a81f69aef14942a04d75808601da6b9c10b074935c608083a49ad307a46608d6904dd35be195813f07b1354e25485b30b7218dc3368d529adb162c0d2849d0d1302543444cad995a02d2466c5270a4a23326b5cd1702a935a630185f29acf345c29f4d65808e026a6b1c4771ac3169430b4d5f80861a2c0154d5d88d60c1a6adc13707e605fa6accc890cf1355e16481551aab172c3074d3b9a560baa099c12b1a7504c60988133005534ee1488d3a9aa70d3c18784ba9aa3132c67245d38b6e174a6a7c59f081135362bc857f0ac5352e2cb85310ac5352627e8584869b12b41a64d4789a216126a2c4ad0429350e23b85a50bb5350629783f10ac534fe05184ab0d11343614b8d0c9a7b028c0594d3b8a4e09ba69cc48d03e534de2298c969a6b1634074c2c90a82197430540e381d2038c0154d3383d209ba698c069016934be04a8d289a37)) (q (ReplayFast.packedGroup 6 0x6cc1fd8eb701d63b12763cd4f04550c0e02e83029d8b38340914ec3835a0b22760c1ad0b26347c16444bb8b1e12ea6cacd95016526ae22789ab09453afe2c88d1c9d7b108c23f4eb787f606cc6a7840907fa166c75b4e75884e39d275bc57b012e02640758eb7024605f40ce80fb01fe0a8475e8c8d03860704113822a9d7b1074217823909e2091a75dc3a90e8d3ae62548eaa9a1f343c05b4eb7832e056c0914eb5814a367a759c4170842128a722c1a5053202547224d818912128a68cc2a91985061614381e90b2612ac0c28215030e062c6c041858be617c4301860904de0614682434d814e0d3430385f481c3164c68c82c481b7038400280da9d4302f405d8c149d3b20f4459829111cd36de21c8db69b0f10fc6c34e4b888e3a8271fc1731d3938ee24d8e3e8eeb06a43ba4e138066384a711c5331c450fde29783f699ff14147254c0180b238ea565c20916e1244e555891295932b24104820316e92b2656581fd15612aae5558ac896e72ef46008b169557082c100820715552b265b98aaf03fa2b225b9c20916e519ee33d8cff070e0db45b04beb973e2be40fd8bea9d631144178465187ce186632886189bab111c6ea4ea59d4a07e41028aca8cdf069c33782ca9d5f2e4c0fe8be29d5b2e5457681fb17c92dce101820b16e53a6674c82030412291a755c66f1a093aa61c582ec911728bc1858a308cdf19bc4454ea786e20e0c63e4b5d87120e041b78b5c9d4b2dd40ff8ab0944f07e45134bb583fe291a594cbb516520df45dd4ea386da2eda750c43f08722ef274fc43b0882111c63844e18986138274ec04711593a6e26084e08a2f13ac28b4e99944e07f451247d184c21f42600c1fb180137465198dd114a5363e2bd85831b1d31fe5d68bf503f23142335cc8d024d148633580330a41135e26b8c7506de31a226bc36d070a31fa068c4d701a13a3622081c69c7f10fc09449578066255c6f54a5994b207f45244cf997b607f45c54bed8b2633e4683488f84c6223a3e1cc4704122e4a3dbc7b70f852bee57c8209173d244e57d8bed03f62e823dbc2650f6d12ee23984ba915f04143fac8130fea38fc48683ad12251bbe37788ae86f32d741bc8b568597164c16546ef9d1a09943774e9796063a561868b089d27045459e4e9188b627326c7c4eb0a3535165af8d449117164c25c482f8a4a04b41f183ca8f8720bc12f87c28fbf1f7c12f888a915f363c35f41cf903a097c4574091832e06740488c8c80a7014c0e744bd87ca12f2747c193081139f61f98d0a8eeb06ac0d1877499d30d046a740d181a20d9a3ecc0eb19d11e2e1178e7d04fd0bfe02982fe8f0b010403b47618f161d8413282630f091e2e3cb877104be1e2a3dbc7bb04c21eda3e6c7d904c21f32746c6ef04c21ab26c7c71d04be1bda259c427085a12ca462c289118922b606380f08fab1f5413087ea912722b444946bb8d76363a745ce8b062a0c6c53b4e8b989e0c5c53d4e3f87720ecc48347f58fe61fd41d587fa9027204c1d883bb076e24da409ce3f101e0ea44094e8988961182743c4670601019600f801b0022075c64780649ccb39ac7324e85810201fc0cf4e8380ba0c12740c49103e939fe045819e9cfb065c12c4e7b804203c273cc01b060939de24881f29c470a8411b8e228ddf1acc13186ee9ceb007c1824e73884610a42594d1787ca345a738c487094539be09a82a1045e09fa5afc1c1038a095a230c46108fd2d665af836d16b139b66b88e1f1c2d0e7e1d1839f02120c12735c2e105ba0e7a734c1c505c2135c2194e6797620c345d54e6599220e92731c13706cd398626d853e87eb0fd41ec4105874a04141cf4e5f8a4a04b468bc53f1a2e054a0abc0d902ad0fde1fb8d0a9cbb09c40f94e5b8b72181212ec021003a02b2085c10b04b9396672b891b076e24ea72bc3bb0772242a456c26504be22b2082c10506cd39561ec83d302761952729c31906262e92728c4591399393e01f82ec846b091c11a82ae9c9b030408642ff88be0bfa63bc31318ed392e085825a9c932c5c582830b1615391e0188037146531e65488c71061a31e26e9c45f1ba50b1e0d38297058d39160968d6b1aed390e7218a8b06122a12721c317062231920acc271048d055e0ab818502b1390613882ae914f24ec4768261114d38fe1d783b5101538d60408e349c7b0d042044e3b80ae0e9a71cc3f50ab938de0a082828a4314840384ddd8022377271ac161013538ce7198a4d0612293a719c311062e2e92710c0131c4138c62bd858309da11f428c4e2f86260c646324e2d8042026a715c1d104b538a60e88d1080d700cc0354e2780b2373a035c06b1c4b14843354e23826a09fa710c01b00ed387e02c830488eb11d41744ded887237b24c1c43913050dee01e837a9b6f00e46db4d878072361a6c4c58b1b11338e1478ce29c270e147094e0b88c2382a70ec03905d9272615b89c89c3706b469e4cc787c2331a6f8c4471be11aee08386ba9c330a4c6834d43807e350a136c29104d933861538ce09a1b069c6864d5b8366356a70bc1b7196d332e1698cca99bf166466f4e159c2a385c38282890db9385e14582970d89385637c871f05221b1a6f5c4391bd5384e221831705d535ce2828d729c23118423185849c1f01841814e0d832e064c0bd4e0b890e11242194e0988ce) (q (ReplayFast.packedGroup 6 0x1d243a08525028e14fc2fb8cc304921a5406981530b8a1c9c31b87350d3a1d14184834e828f14fc2fb8749072a051c2fc83090e4d17e616e8b9b0412330c69a8694872b0b7417085f9072a303c11f8b4c8bf3304411f8b4e8bef0b842ba836d070a30445a7823f18b116fe14986948aeb0b6c1708371070e313229fc2db05ba0b84626839518950f6e16e82e115e60e5457a43979aaa3b0a163c3ff031e17442ba864b072d094601282dd05be0b846ab8e6b07423cec38484f30af215fc079819703260f6c37786ad04a217e42fb86090a7e1afc3ab873d07f61b6c0d1812d13921bac38982c707f21d7229fc3f90a7e1c242df83fb0d5116fe1dc85be8a7f0b8479d8709085e00a420e82db0032051427880f10cf614fa356c2dd05c21c2479d8d570d5a1bdc1dc86f28a7f16fc35b437b972e2f9c0fd8aee82a7069c096815282eb14942c6853e804b3064012837b02ea00a400c80f104761c2439f8727163e0b7417083af06122e1460d8add183a111c26080ab1c392c7e16d82dd05c230541ca8c1286f700941238c1906f61adc59b828507ba10bc01482df05c21d2458f82391a420a8414d87410da61a54096858d0d3a276e04a89da966f10bc01482a304722c7e07f81b702450dee60c837b12ff1d1c2dfc3bb0e4d0dee79d873f05b30ec439340259832090411e82db05c22cec1bd8395004a2e0c56d8b37180e00dc750897f0b7a16fc31e85dd05b2103c6fa402596760dec7838309004a34ec58f402586120e5401280bd16722e044bf8cc505cd2ce6184844705d633cc30a81170b462b5c655820903f62f246058dc117a90dee16d82dd18262e1459c8c091e0e111c1bd8cc512fd2cee16d82dd05c230545c38c1b16760c247964c1985c230641b68387183e090411e8b3a983f30641c2836d05b60b8433d823b183d306616d82e11e3619ec11d82db05c230541b78c189e370b6c1708241047a2cdc1b88c14939f00fc22389ce9917178450e49cf9916273a712c4fb04ad0d7620083ff06b91bbe16886ee944f08bc12b82550afe3c6a390ce2500d9117e2bf85770a350f2e1e48da880a7117c0294397872e0f2a2a0c49d0a811c6624e8eac8e2708a434a470d9456289c51246b3845e091234ac6950d661c4a384c2dd05c21b2608083a08d671c3438c84a9014a1c2403486b31d6e1b2479e8d6d0e413cf60db8f378b2e0fe4204471d836e3b32389c6950e321c3425480a51e6e02d42d985b90e1218dc33682f509761c4c38e8f3b89f239aa79cc5b90cda380a79bc1a503521b2475b86b29e6b065c0c9817c9aff065411341839afe060a269c4d306c13cce0ac82489e6313b428e4f2f88d613e46dc4487890e12242c24f2d870e34ea795c4cb06cd3a7e2c1857b0a3d392e74f8e4b175a10d45d544e989c613a42194f2998560dbc6194f2796b60e045ab4eed807a0ba223ac43908b611d23f3cb930a162e5a3edc7db0fcd34ee2238d3a8a0b13e41d1410b8a0a042a4d0c45b134137160278dc488df11bc33981da811f023c24b81f48c4f3bb43134f258846106c23f4f23889611fa2d7c5af0bbd3c860d382cb0c1e16e40d680a51e3f02540594d0f835a0a4c04a8d0e9a0f0a2468346858b3a1a1278ec38b1c39351e6a38238830f224c40c40b7888e3872058c0b1030e02da78dc19704fd3c662c6812d07c6276a656c0a5195a0d3a3edc80d04521f243b48f170f7e02540d28cc31a5e34f43ed85b9053e19b433c88108d0f1a1c25d4f17854e330a78ac1f11cff021c73f4f1389d61472788c4fb0a3d34be0d28d2e9e1f11ec23e84329c9b39340cf4ad3957207e456940e987be03a2786c20b15593b2e223843b185d3a6e1b68385161d31a6210841908fd2fd60e18eca846308c412a4ac995922fd45d681fb16092d665ac838706e231a21cfc4eb073d19d622286751d353c2e22484a29dc3163424e8ee101c13c2605e837d06b713041ad4f07807e00f458f4cdb853e336a782c2bf0962161209fc465060104ee09f813a9e0718641f44d6b9ad614fa780c1410a6e09fa342c1b505a118463428611059113f614b84fc9acf107c21884f089fb0f946b384bc827704ec015439f8b2a146a1afc35f09fa0e7a690c1411a413bfe0258c969dfb005c01380f09cf7004c73d400388060ffc0014efb8c62194c1f446498bc21922193c0391dd618ac174407d88060ffc03e8485064d3be6777864f1de13bde00e80f09deb3bd417540038c4a168c31786150642000c1744ef58c8a0ef2775c40307fe3baa779c1731ac93bc61ff853b07cd3bbe20183ff09060c7a6e1c4030802370a776c647077d3bae03d83209dd3052c1f44e678642193e310864e9ca7014417c44798a220c6c23c436387a20d9c1b184fd1ae135e6241832497e70af427d858497df018c6bc405b80b6076a52ecbef17e60c4c52e4a4f949e394c7334d7988de0c12527ca51149a0c2c52744cf84ee35e2264c4d3099e1612263c4c9098e1612773c1a5053202540aa4ee5835a0a541644689834a1a22771c4f709ea10ca770c56f0a793b7e25582169dbb167476d4ca5835a02942c984a919493b6e1538dfc9db30e6c030830680e313e41d2406f80e200040374ed7889a325a76ac90b095223ea769c46b0b093b46708847e9d9f114464b4ecd8b361022765c1c1044d3b260d68eaa9d6f) (ReplayFast.packedGroup 6 0x1a42357c26d05560a7436581a91d6e008c3608ce30d5d1b2e0118d3d1a5216e4382866d0cf11b1e0308e068d870f8c72246bf812a347235dc69d02f51ae60d78cc902f11ade0d480690c5332e425d446788ce3b4a274c6291ba5006600c84e88d6b0064787413b803204ea098c01902611ac600c8ee28cd70064335409180320242356c0191a89019600c80648d57006435d46a98032382a071c01901c51a9600c8cb08d3f006466b469d8032357a140c01905011a6600c8cba8d2f006465a46958032323a33ec0191919192e00c8c90805700640154433803210ca309c1fd04122af22fbcaa904062daa2edcbc703f62b122a0c28f0a8114fe1c0853e88df0dcc4e7406380c611ba1afc42306bd0fd629783f4897b110c78e4231887637d2081c103046102a600c8211004602a2215c2c10f6d0f7e0d184bc87af0e24753427b825e35a2136ccc3042d093e2cb8d40842f008c108822a831f18242f8860f056e028c0d68217049e063a0d0c58d1d8634343464133838a0704712410b87be1b42013c58d1dc9008e01183fb1d6e007c00b80770382079420f84271b2e11fa011c10b0452042c73a841f0046109c00b8c9701360684013847f04da1c8c34b86cb0e5604cc383426d84da1a6c39c870b0d9e1cec2c9809508e63a5c687426d84da1a8c349868d0d4a12a42398bec84db070c13687170d8e1c6c254842b012a11cc2ed8ad103fa2ada136c0a51d821b643ac80951d7d0686142827b0cfa1b1c14686f8804f166c00b80230136107c64b8e7508620714013842d0c2619542fb84090e3a06840c881951dfa2fd4252858107ae0cb41a5849b0c9609b47558285048519f614382930d8909b677e8431004e195436c87430d7a1d3413687548c973bf421880270caa1b1c38786b10e2209b438a45f78b36005c011809b083e325c0e183f9067e19f4564864b050a147c23881e30d1e0c5c39185f709521caa347c1c30729192e0e1827b0c9519f600b8023013607140e081c30afe160c113819905060abc325ce151225184e27c8071020a064c1f78408859706b416545f9814a35b213dc1c5038609ec13e81990b022fd22fbc6cb0e562fb438345db814a3ae4363871b0b1e1a222e7c19d044d0d4e0d68eb884db03641a9410b821608aa099c0951d69042e099810b0dbe17e40e280230382005c2ce868f04da37f4361809b012a2b04570824d15b109b634781c10dce042c36f81c5083e008c216801704da0aa476e86ed09461b0c04d849d012a2b141268ade84db1b9c20f8023085a070c00b82a91dba1bb4251809b0e3104ce37481330b9e1aaa085c1330d5607140e0810b0dca38941d986e8826707140e0813319f61b7a099c1b50bf217dc2ed86e10266337c30986ed0d86149c095868f04da172c34186e70bf7162c24e853c84db3b9c1ee8ecc8267184c36185db0dc2337c37685270dd21b9c2c785f90bee107c21681c10946127429e867d0c0209b40998b6f049a2e52099c5f90dd21b9c2c785f70bb61b8466f86ed0a4e127429e867d0c02107c21684a30c2604cc2fd4613838a03ac15382428267176c37080230382005c361826d026609340fd809b158917ee66f8d67189117e614285db0dc2071412282430bf21bb414886c31dba359a2fccce119be3bf22fbc1c509b217dc14282448bef17dc36184d9038a0a9c12245f789b207142fb86ed055209122fbc5db0dc204ac37183e50bee172c34186e70a83162c2a045f79dce1a3a2edc1c503860a6c13d819104fa15dc16845cf87721b8a217c141085d15a625782268a8b15141b68371167d15165a083871855150e2a285690a85171613f827b0b7f12546f9457588b610ec23b453f870a0dbc633436b87020dfc1b58c6a885f07140e18537050510ae0d381a50d2510962128a770626313a212c30d061629ea20ec44305d50f6e52c8a7287570fe438e43959d323742170c6131a4e085a16fc5fb0bb50b7618c8bf885b7167411542d9856204b45034251853a37f2014c0330e41009614f822a80330b7417080190742064c0128e6b0af2102200cc02500321c741ca873f00521b5400c8025085e107416f82e11a9e06dc20486951d9a161c2bb8597034e1d441e9875309e21d2c14b83e509b63a9c72f40299d6e0066012842f083a10ac21282d90d7200646cb825080330b6436a842b084a107421786b9004a00a416d801905c21cfc07880d9190e2d5c1b58b54872b0e5439683ab0e4d0e561d78eba858f0a5c78c402586820092128c75107721cfa0a3cf29070a0db461f40f9835e05e40cb8122804b094416c802507f208b41ed83a9075e0f743a3874907f60fbc6808395028e1bcc0968525056a03e434e87450e6a06942c580a509520b1a1edc40107f20fec1f787330e4e0e540a38cc7075604b4326872d1a021bc415a80f90d321c940d280a50b9d0b6616c86b507521ada16cc3ad05b1094612887090a7e0f6c35b453f9e7625fc1edcf3b07b60ee41db872c87b71c2479d86bf076a1ad2128c53f0e9e0fe43a9869f0e6e02942548d6c804b094401283db0a7f0fec36a43db804a0fec1cac6d307521b320a3c74107521ca2012c251004a051c39f839505b60b842ba85f7189a30345a5836f047e314a0a3c025028e0e5666185be82a73a6c580836f160d051e01283db0a7e17dc1ee83f907de)))) (q (q (ReplayFast.packedGroup 6 0x404283427584ee1cdc15d84670e6e09d4259473f8036373a39ec287052a20e239dc2170f891ce61498299051a22e239bc1f303e2108473c47358e6a237414788b08e6b0a5414388c08e671ccc3fd87cf04c21f8a26ac4d504891cce446825f04ca227237ac117023228e2378c6f50de11cb60258ece8e57022c0fb47298886111c71d8bc08e4f112c2a58ed08e4b0a0c29986f68e471ba45b1471f845e0aba38dc08509311c662c1857b0a351c5e29985350d691b9e3738f148e2b121c2514277892a09da389c5371c6d1c46250849f09fd043600d810c84ef09dc0f9470f85060aba183c6c7060d016e234805a8a33063c28c47078e0e222c18c8e948e17108c32a4709867e353a383caff16060c4c5164705871a0de21c8c379072233da381cd490a0210ca380c5890d8517d62fa8aff061e2c0a2fac3150be91bfe37f8ba5061e2eaa37fc31506122ec236dc6db11f11bf63cd87ab0df70ebc3d246f98f2a1eac13087888def14d421946f599aa045c51146f39b0a1952378ccd514511bbe2858aea8ddb05dc2b346eb8dd60e341c78c328dd730b41c88c448dd30e1c1c4838318dd140e233830489ff140c27f8432857f084401182bf03da09d433e819e827704ec1ec449389261612086c02102191b9e13a819e8dcb084401182bf0aaa127c25084c90865047e0ca819d07a2047a36cc1190db10e765348c21061a308a056c0610739021e04380ac8dc71b8c627830f18951b8e184831518a91b8663c8e2f150a0c2c54542dd94ba1b8416e8a5e8dc30c2c1868a608d8b025441d4425884a1b1462546df8daa15fc28b45c5810617140f846dd8102026a36dc89504c61fba36cc11714791b5e7498a688dab13ac2ca855e8da73124621838f168d1b460cc819502f91b3e2bf85770a311b0636786c110751b3e14a829310991b3636682950526216a366c8f1053220fa365c05118ad1b1662a831914f106162858385030a384a360c29911b91af6098819e818b031401544358d7a2ae421a8ab68d7b10ec2208b168d5f1a5c2ae46a38cfa329a2ebc7870f3e09843c945bd9c82091a0c3c8930faa061a2d3c8e504be228a260c4451be9023632383bc811302340448c9e882b1a8c20a8b0b03f62fea20ac1fd04122b32209c4930659037e05e814b006a104c2de80de86b710f424182d7079213042eb84150c5e169c1ad46a7955a2e440a58b208d472acc5d9820316ed04f65bc8ab504062ee209cc13d027200aa1cec39d1ab90af615e80ff033d0f4607280ed01510f3e2cb83f108110e661cc83cf07a216143638e088adf0f942b746a189b60f942a1469b8536330a349c0a9044d1a4610c808e8d1f0c6469d468d87061efa33fc437192519660ad819e86f30de432c8b6107162d5232cc37306ea2d6a1bcc37916c5180e27c851e8be73af4278456f8b123982294c12b0a4e35aa279c1af1d8913866de832f0ad512ee358851a89671b1c18241c18382151c2a7849f08d210ca256c037006a2c82218c03112d510be11481f0884f00840fb4053849a014a209c6210c7a104a06ec03d01ba0d621fbc11719e50d6e6bc800d06b50d3622284e0856f0c2c69d42ab8676158a0c1c18305850a9605284a91a4502ae22180ab1c9d0a7e15880a5004e06b44fe427b87f6365a10bcdd70f720a2c3dd4215963607ec60241a1893e1284358418f89da139421941858c36185c32d85a50cfd042e10a856f1a65029e2978e38804b13e428d401f84062f0200bc217004a005c00f8f170dba162c13682850046338c24e86790d8a199c217865d0dae042c6bb40258046009400b801f04da0a1410b82ab053e1b1413d81a10dad009600f801704da008c346869b004a1a9c15582a5031e1a440f48185069a148c294831d1cfa1a82012c21704da008c14e86c0803f005c012801f0d361a44095802304da0a1467181e90d4e029c2f985f10c0618241378d070a521a4c35081a187e2353a00fc025002e069400f80950d95007e00b802503420fdc15b8599003e109c18282b9034a008c0518211096612ac21880951a5e34f437e85b30b7218dc33682f509761bfc38184f90b0a14bc08243f7804634bc37c42b7834a008c0518095016616cc2f88cc1004607a437d41a18046028c13682850b261afa012c01703420adc01180a304da0a1404a8d9f004a0a6c38f402584da008c1088024856f09b40118211004a1a9a0d0c42f002e06840118d25002d06862c5826d050a008c350852507c612746ac418f84da0a14011870b0e3e0a9437c81e9069a029c18e85f307ee180c68a8714802f005c39c868f0eb61a8c36c81a5004612b4201826d050a063c3aa842f0e02149c09580951a66396c69e418f8d461b640d28023014609b414282b7083e10b4096852507c61abc38b858d03420b6430480f30cb213cc0c786ad0de91abe136828500460a6c38080951a6632cc302468f8d46005c36c81a50e7209b40118211012a34f42d985f1014e07a401287008beb0c24584401780460844136801f083e10b400b8eb70d7a1a8c2fa822b0556128c03b872b00d21a3a2fac09304da008c35786a30e721b3438b829d0e0207a405385f51d6e16e435e81a91a791b3601180a304da0a1468e8e1b0b1a16cc3ad85f1054a029c0f487008d5f008c1088093045609b4011829d05561abc35386c199c6) (ReplayFast.packedGroup 6 0x137626e88f905322102459c4b306360e52143c8b310660a1c41e48b3851a0a4c4594413814e104c2ae478981f61e223aac755048d1cae395822682df2b4c0b743639b3a0d8c364491f862e0c5452848ab91e222ac130893e9133235c44c826112191ca648f88dd04c2227a094c72902512c5e5d481fd17e10b7627584a105b92c562298efe9623082c525489d872a2b2418c84b2884b08f439242dd84da1a5c44e427d884a0b740ff87068187030c13e4b0d882a0c245644b0b872a2b241868414949f293c16e81fb0e0d2c26526831b17552bee6848e87044d2bd6259839506261052579cd0903c9137614a829310c110de21b84dc84fb09f4219474b84162ada259cb7309661d2c5b94747838e3a343a34ad582960fb2551c1fd15a923ae0fe8be886530ca421947e588720b92380c8ef11e21e544758701107d0b5616982d518c11eee70287ba8fa31f443f249d980321ac4782488f88d2076a393c5111bd91afe1b68b26824706540ce83d1024514662cd851e817b02f41bb89d8826704cc28c45a7911e169a152c58b0549180e22286be8be7166c30140c5838a03122e7c1a51a25154e2a987268a3313ec28c435b86ea0d6a27fc44b0be50fde1c383f689fb06ac27e4233846613fc12d869f0b9d223e132888e86fb2a8c58a837d1619232644088c9127e338c49d417f976a292a098c13102fd2b860ea822695bf07443494add9382161256cc3fb0301276e3a9820513b52b4e1c28ea2959b0744115485983a233fa33fc50d0cfd20b6416885904c220fa356c4ff0d59095e12b82550af23a3a066c1b7019904860db8120959705a40ae868a958f06cc1fd817a8a9f065420445478a8e153c7684ac582be281a3d3c9230f4e23ac1a9893882d7236448e82971091057e0b5815f033d2b0634b85608ef3215c41f877906a6213a269c52f09a52af60a48b10956b23c449e892906a61eb229fc4c919c90dae1b5853f18de0db463e4aaf867e1c7224acb9d1646052c557442785361a1213cc49504f2109c6a347218066013c3904aa9905209844254a9f8a1e144458c4a6d9b7a14dc068455f8d2e157a08fc11f044d298e00a8e2c9463026404b867c8e273a146b2408f8e26023c69048899c0a34d2131c263111122a64548a31062a28b2454c31706362c0a3a4c8a904be23ba3a2c6e105ba07f4527417982fa0d040bc46c58d8a1e4a39dc8dd0ffa097c44f44e98e921d1226ac4d50e750b9e30a82e685f713a417d4827812a10ae21588270f76098c4204a61921a1fcc13288d6933b3abc623497f99f230c23a6cc2d1baa2e4239ec73d133a1d323adc75b04911ee626483608e7709146e68248851325fc3dc8a6a842f085c39d87ef05121f8216fc3391a9d09ae13582df038d1f0e3e18aea94472fbc5114a5f99fe204a52ec31b1501296e0e18491031d09de16782770b0929660ca8c84947338442194a2399fe0c04707846b04b502b612b80ad04a922e60f788b8940f004477b49fd89fe095a00fcabb003e2dfa4cec201040e2dc2374c6e9070a0e1c5a44943893a2072248c491092a178a3a0ce7b1ac91cf639e8b948e6f1cdc4a187411729094e3fc849d0ff9089616782cd04ee267473b82250b0a094c37349db83fe2dc24e7c04b1dad023630d850b01191cde4a187371e192726306866312d51bbe3778aee93830874740497f862e0c24536496b893a12da4a1cae11712082461347238e461ba2489c205162d231657d8c5c916b2c0c5d5820918e1222e214888a911b231444688b511e123164e0888c917302a42b44747888a320a382caab0e8d0e4614b88c486df320c1048b1882df2ebc1b78ba682cb05bc0b2819e82c305b40b0819e819b0324066437987220de41c787049163166c7884493889e121c2a384a2891f123c24948a3914630bc1848c3691470c3c18a8c28912700fc449489d8b2a158244ac18f0e311c7e124871f048d1d4601c8750912700dc01d8a9e911b20d442d828b107d222e20d84a2908711a421941858632061235fc031038d070625081c0853f100c14f453385261afa16cc1a705b109f6299827c907300fc6c8483188360d9a234c1c908d10e5e0d2839689fb163427e42d987fe0b623ebc2951dc11f5614989da86c7033c1b1472386fe1c8a374c6e91e4d1c8e1c2872284b309645af86948e0b0ddc3828c6a8f9f247c3fe826511b91ee61888c288f6f099413087d6856f2e446168c35056e31023d2c0190a350336066819e84fb08dc13e478981ca048a3aec7ed01b223ba1c8ccf7072233f41bc47038e0616123adc247054608e23acc0e701de00aa162c591058903b607680e5005513c609884f088d3250c234475783f6296a06fc37701bd1d561b2867a8ea72b845c481fb17b11d4601e8a968e9f2f6c57181fb17151d163a28a528e1f05c438747458e8a298a3a6cbd9171207f461345db8bb62dba141c2af045e0a0a23ac03f08e91d2e0fe820915a11d263a48a470402292a3a4c1fd040e296a387c23b0e1d1d1e4898ad303fe08145be44f182720aba211c417084613c23a2c1f914f91cf65f281f9184d1ce633e802b0182048a147c7390e7a20c414788428e8728a4524820914e51d061028aec8e6f081c1048ae08a0f082461844b3956e080c5bd410d83e2043478a44679d5a119c1018aca88cf2ab40fe8ac68577)) (q (ReplayFast.packedGroup 6 0x131a2ffcdad0bfd1af66d68c9e8d6736b470846999b5a3612345cdad0d151a266d686988bc736b42f140c19b5a03022c2cdad0b09067e6d6819e89db1e6c04a884685b736b40ad875902ce1b1a0fac68903ea1de404181f11be610840f282db09da076c2dfc27b1bb90b6e6f98421010607c42df89c105421acc16d8bf28d6737740ed41f58d12020c4da877903e91a266d681c309fe124428a86b5098e08746f9426184c220a22d5c38d0d65139e3cd890b1176211c6978872899336b473984c8896b029434444879c022cda23cc095109111d60d48d30886312bc44a442589ce13bc21943b39b5a39fc39c43199b5a06bc35e42fd870a0e1c51840199b5a112428a851308f6121c00c871484d30db469d406f884a0aba036c06d06220c2453b406d98960c5c53c406b964601ac5a583b316a60cf41048a9c80d701ac51e81dd00d628f4036806f164600fc59783b316a610fc59e82e907662d4c21f86170b4a2682037c06b147a0c54036c1e316a101ae591803307662d4c21f86f716a20c6410481fd166637ac30a861f0c2e168c64a85ab0b62169417e8b4d00da2cbc23a806b1b6210c40518cc10352349c059406d87662d4c10c89bf04962cf408c851108f209a4036806f096a028468e46f7862e0ecc5a9843f167a04640ef8721165d1ace1c58a3087670ecc51e8eb116962c8c6ea8b4b0dee0c545a843b386761bdc5a88b4b06321aca17ec2fd12920ecc6d746f78676078c0ef8b4b147a2cbc18b8b23088e28f4027802902322cf2359cb231be2187c2f08df889db09b427d8a270d661e2c0ec84ed09ca1bda3bac7750f762e8c1048c5e8f7708141058bc08eeb2aec58d820715f903366d680cd12a504e6039807502711d263a488910fa609843ed47498e92203a2d3c5a70fa2201a1bec37d0eea1eea57dc07300ea00aa57cc4231c3d2af621c8d6281e3254c0784ab59c22147a475c8eb040e07e459a48eb9656080458e42e791d631fa007c00f05cd137e17586170b4a186c32d84df082233620a6cab5029a052c57c4ab5957a316a4dcc1a7137101ae027831900d523ae55a820711d52ad65ba8201173109de73b8276954f380c24e858b1911104e209834a954328945888a52833706640cd4619806618623a8c3e1169d09e62bb82788d4b36b435247139b5a3282356c597014d1966022864085af0b8c3a842d585ae0b5204dc04701360ae60b38dad0cb108ce0e2823284ef0ae413b44d59b5a1c4a13cc58104f104c613681af02610df60d181a5034e1d8a1bac37d06ea28c41bb8b0e86eb0dd41c78aa089272ca42498b2d06ee2eda249c375071e2c9a16ecaa703260cfc3f38597156a070c2508d39091a1ab416e87a50afe124c2a684d48f4b12847688e110f490b76250853105463b4470882dc956b1c243c44aa79e6e1f9e0ce8de483ff2adc5bd81ff17d511ae3f38b9282870a9c0a143a387460e84235830495273cc464b4a4f83fa2f9a521c0ed1ae928e66688e9f093128c65218a3916b60c5c18a8a3094872cb451c8dd516b528e6596833b16d20cf41048aa69463290c0f18b66934f300c58c81fb177d22be0cc819502f50c0e1818afa820f041c12a487b871a00f44d34547889e151a3dfc1e302491e9e00b8a308d3b005c34e866a8f1308ac3bcc21903c91b9e4e781e48337065c0cd86e68e03130c285838501551b3e0e48cfe8d871ad4367406380c63422337c1250f7d190602c80768c330c5c6e245878c82036a2afc55f15260c54543455f862e0c6c639455184da165423d847d0abd152627186b488a315442a484c7147102be0d680ae883f074c11543a5962e31b21b0c22b043e0792180c61905d90ade367855c833b1c2422784490a3a107c228841b082e126c115833f09420ccc38084090b0e15e42bb819d0f1238a473683010d76395436687790f4e2ad41f182b70d861be20cec33f0e0210242bd857909420ccc384822b089e112428e841f0686114420d849b0cde07744a98ca910f6089c349819d00860e941b082488cdf08ac28e866f03c91c06250833f0e1208ac22784490a3a107c1a18451093606dc38081dd0cdf074410c8bef149e1b04399874f0e9a0dfc3374701836e06540c9819109420ccc19f87090456113c224851d083e114420d849b03ca254c654887b044e160c2c083a507b21aec366870090f7254c710844f1bce360c79941438536050a3f3c1fb17c50d8614282af0ad60d841b587008e5712a4255887a8d7f1f9c288850f177d1aee32a836a883f1c2420f841906860cfc6d6822b0d7e077475b81b31b26254c71086bb0af6066409a872a8d7f0ccc19f844f089214740f281d30836105c75b8d93060a15e42bb8e7d115d0dc61b883870d7d0dc65d3837116492d3e0968cbc82671c5c099417f91523a2c10281ff02fe0c6c5bd4add88b60d6a283cb8b0a0e2b8a54cc4cf15b92a5e54c8aa503fa2a5a3a8c8930ea11e962ca81a1093e1e92579cdab15e52d261c68dc896830fcc6c94b3b8f3e0254425466f9daa19ba544c317151119be3bc890b0cde235a59cc3bb0fb51c063d38ab50e021de2560c8490eee21141a9883a95130c2454448899216235c47d83530f351c0638083e30a4a22223abc59707f21284560470d8e1a05fe0bf82050ead2cde651834a963f18f41ab4ad39baa292a528c53b121d) (q (ReplayFast.packedGroup 6 0xc9c05b842112ea27fc4fc84191df20cd44fa441988420c8c20c89f8884302dc1c284208907015c02a82b88843120c1918327084228644d9803f07ae0cd45064421864e10846e489ba884302dc2218ef106021084329803f0c360b9418489b71296389c4d64483816e0c8c046897d0716120c01f89688603110c1804483816e110c0468327130a25f4180c3011de1105e0428083082d10f6019803d128d0f5e3388eee864702341938341066226144ba89791dde188430a84930905023628b8323016e02342818331087a0f5c31545ab880623ea281c039087a0bb42d5861a864702341918503065e18ae10489ae8a070c8c4fa8517011a0c9c05b84030a0627e429d820313a2377c35689288a07140c191c517016e023420183230c62194c778862b13f2100c1ff83ef124518ae19c8403064618c42d5c6531de2153a28bc08d0832145c2a7c2091365145e04680b7070a0ce42504503866227d226fc95d03c6285a17fc40308020bfa20cc381016d0ef603d840307fe399c20c408d864e02344ff83bd064e02dc1c084de877b0c9c04689ff065e2844281844d143e26ec28b83bd0bb1145e01b86568a0701ec193808d13fe100c1ff83210c62194c77f899b0832137e19c8a18877b1884775408d864e02dc01c8385011a287c1de841d89be282a1dec327016e0e142008309083a186c32383bd0a1e27a226fc4031c4e258418b88fa894308244d44493870a02da046c385011910de29c8436882f274403ec07d13e90f9e4e281e112a90c9e20b833b068602dc0ce833f07ce110c1c283d712fa0c9c241cd2b12d11086200850b062a0ef432287e487cf06741ff897513f20e0477586310ca60f9c29c89a91bca07ec4e8441786760ccc1a180b712f227d420b833f1419105e20b89af0a7206746f281fb13a90236200808c88330ffc77443278c2a186c310865300fa0c9c4b885391bc9105e1ff84bd071619421ebceeb0c5638721e4c44309bd023618a808d08390e7e2cd8024864f0ffc1f3430b8616370a05bc9bd073e288405b8963067628041998a130686261c18b8326816f0e7c5108eb1140226f41e48a13067e0d0c50d89871dd6188430a837f016d0f261cf833314410c9e2238326873f26f41eb839f0bb2188477783c8861b100c2008051061a0be21cfc441073e011c6fa8a3087af08244c343c9866a284a1cfc40307fe07f4103833513ba27c45098567067a05c43768483028a280450d831f0b563bea15dcccd1ae206dc2cd83990e3909de0f982770e2a108421480ff05750ade2888466853b1b4415b417d826a0a740be4319835a365215bc01700ea01cc18c42ab85560c5454442ab85560c441878a82855729746314221856e1f2411082ab07ae21c412f886309f60f241cf888287eb272401342ab855621c41ebc3c91a32220a1e4c8790efe029415b87c910e611d443f858b1aa50aae3bf82b70f9206a415582c30c1e16e443980690d0221e215bcf3d110621fc110871d07ba166c439877f093a3adc4108341012a0a6465982b70cda11c44b542b78a3e0ce419f88a91e5e3922110c2210efe21e405282b710fe12a468c8eb7110635b441042b791020adc43943a78d8e373a15bc87110f21dfc43f8473075e329443e80671c2d0aae14a829311060ff441042218f9222041dd8872838321643a4401587f2165c6768014813b0884115401583820adc2a5809d07f2165c204832f0322064c1fa8c97002200542818f2b074213ac3fa41c1813a0fe42cb81c10676158c296853103ee004c64b41c183820fe468c859704560aac2c0854f044d0aae1fc85970555070615b809d002e0fe468c8597045608840ea84c70d2e07042b1437587ae2d7451842b7813a005c1fc8d190b2e0cec2b2855d0d5e0adc11542ef904e1d8215bcc970026133c053c54f014d09e654b820304122c7212cc6570e8d08b65c68b8f07922e420c1c0a7045503361fc85971d1d029e2588ae0813b113425083f908a633d417780171a3202741158acd0d5638a4116409d9a3212841fc84530b2e060c12c8cf5014e113419e85170aca165c2ae83fd050a33d420d8417048e1d6c0688279003a032418283a701a212cc2338af5019a027415b882d0dfa229c04a84731b3e23ba15bc49306ea07ec10488908307096425083f90b2e114c2ae85310aca0a1467a80a705de11341fe8d19067a08ac28b824701a2060c714827908ce22642eb841906e9060e123801706fa060c3558acd045b38840f2418381a208b439982b70305106604a8ac1108e0824249418391ae24240c188ba856f124c414837484b30ff417784a107f2114c2b2823b0b2e15742988cf5089a106420b8d19067a0adc79e8e7b140e35d40fb825908ce1ccc1828af48b5f37e401885ae91232cd45ff837717f920a610486d28fa736b455a47a59b5a1e9234ecdad0d39151e6d68546811336b404447d19b5a2b2a3ddcdad1cfd11466d68450844b36b411247b99b5a2a62086cdad021914fe6d6853e8f1736b4562415f9b5a057a3bccdad0f7109e66d682788e7336b452d44919b5a12420b2cdad02c91bce6d686f282c336b40b0448f9b5a123a381cdad0e05154e6d68552860f36b418345039b5a140a02dcdad00b50e666d68398838336b40e046c79b5a1b1a390cdad1c991c566d68f148def36b474244c79b5a) (ReplayFast.packedGroup 6 0x48402387130002048420183ff08020cd469586150c4218f41ab800d01720c8401580591405085e18b800904070db426f4003829200fc09080bf000607862008ddb107102fe200836d017e0efa0a4c009080226dc4d8836d03c6252c0198317017e0efc08c89a2817f0ffc20086430c8e18f430d8355081e0baa004c315001226c41b685aa8013002418a8121008e00fc05f82690002190450240bf862a10e4200810f05d2186c32383bf07860db428889e480130c54046800912ba0db44a588390c2a18f405f823f129d002618a8439080200cc00482eb0c36191c1df81190d1e268a004c12106da000e1bf834114290006000817b05e600241558003064d0026000820302920784004420380120c2c0f0c30900070024090820306820cd4001414985fe07744e54009800205ec4fd830f1b8618943178188800305ec00081890c5a188c0a4400182420cd41a0820300020c24001c5a30c2a0024312862f08060ffc001840d063d00265088a0d087e0dfc172400182420cd420183ff08020c3417f830905f20bdc004800108160ba430a86210642256c0f089c684070d0c09040b78d52112c4b780b7086506260908343066a27fc77789f482f70cf4090414985fe27140a48dc3064627ea0a4c311061e25540f089fa8243085c198818902f60524090831506120c5c4cc89911c4e251a090c48903120524148821702f6048410189990666266c66586150b460a2c15d8990851702340c481490406266422582171cea04fc232835f0651080e0bd8291083105266a78291031205ec09085730806080c09b85ab109e237c0a4892484070a2c6a7821702f604842b9840307fe377c47f88e3125e080c0a4c149062a2fb2101c29102f60484665861b0ca60ffc1f4820313ad0a2e182828b0666085a145c291024205ec01c83ff1432287c1458f0306010c16148821702f60ffc1998a1905160fa4329861b06b20c2420e42bb861a0bfc4a381e113150a460c4828702f5085e0c4817b042e0a44143c387050d0a46090821705223bac3108615031205ec69583bd13110a4610b818902f604841ff8a0d13260a440a583e90ca6186c69589ae842f0fbc10b840307fe248a148c18902f60e1c4c94217831205ec090808d042e264c775836d0c42265419f861509960d9c4cd8db71b0e00744cc8dcf13210a2e0c481211336052c50c428786fe265a10bc38702f5063631f80be8313023420183ff0802085c0db81891b4624ac08086c9199a140470f81268313023410b81b70312132c6728101050e0f3c21181271c3e0fbc6ce4189831a085c06983ef1a423adc6e383d3031215fc666428789f20aea10bc40307fe085c1f78286842f0234120840307fe085c143c80311fe0edc4914217831a100c2b58d5b19860a1c0bd812113de26947758c8b0c690636199833107ce034c04682410516093c6ad8f010312063410b871d15f2385a10bca071b9e17cc2118304831b034c199808d04820a2c1278d5b07ce3c040c48331042e36745034189811a13642b88403031a06242b6840112422144496829111850a2e6ef8704842f0cc4199832b011a090466183e70806093c78084210ce6085c3ff88df111a228412f89e0842f0f9c04682411e020ccc12783310656330c06984d90ae2100c0c681890ada085c145883d11ce3a7468b4217811a13642b88403031a06242b687bd1012085c68b428b87ce02341208cc306620ccc195824f084219cc780817b05c6100c1458855114a0e4412f839d12090a2e1f3808d0482330c19883330656093c21086731e0205ec17184d90ae2100c0c684fd079a20cc415828b04be0e766ba839c8843023426c857108060634200892110a2238440084fd12590cae046824104da100c1ff84011b3a03b4195892a85230a4468b43e7847e02320bdc12102f60cbc19d808d162a0f9c19c8421085a08241dec9b3077a26ba216ca19077a2842210c38308410fce6f0842d003231a21aec08d089611fc28a8513091e063a0bdc121135212841ae89fe826f0fcc09b81b302f5122620183ff11fd10862a78a1887cf266c1048988879b100c422435d811a08140fd89eb1bc62742191c2ff06460f9a193cdc30646257a090c08d024225941938b1512e90c9e4b4835d064e25dc2448d3a86bb0dfc4be836d12f6108431a85e106b90c9e0908965011a0c9c312862f09260dfc1b6897d079a25ea249c3270b461854184883912d10c9e18482ff061a370c4b683271289122618a83171302389c4a244218242259404683cd89960f344bc8eef067e26121aeca1d12d10c9e0f08980817f131405f835c86030c5421c82ea82430c044be8383064e25d4090898108330c542d5412183c60c9c4ba830112fa0e0c0698401128a0c5c08a890702421fca193c30112fa0e0c0468db308a6251420c8977192e00442d5831b1b9e2602180c301067225d2180c387067225d401e833f066226141eb8978816f12242f1408d89260c0404683270842261405b8339065e25f477c897889271084180808d016e0ce41c0897c88430cf418044198802045418886270647100c2008e52860302dc191830108320e044fc441989260c0620c8323016e1084221803306020bb430f85e10c050c0619380b713660c044dd4421816e0c9c4ff832313f23be44fa808d066a25d220cc323011a))))) (q (q (q (ReplayFast.packedGroup 6 0x8f43538b910e9e06c45c080bb817621ec21c81ff87e611aa0fcc74f02be05d45c88b71095a06c4233837b029219a430a8b810c420ccc5c68da9078e03441164175867e119a0afc467155a0cfc19d8ae915c600fc223837f1a5904c62a886de81e31634308817481c706cc0bc40c597d607fc0fc820515a103061368cf10106056c0b380c50056171410d80c0819f36cc12480451d9e09b4067833d01e2047408d807314861eec38240cf84da033c0b3815b012e1a2c0718202819f01140678073067204c2067c05d008a01dc02a815f019e06cc0cf40cf81d619642be8045192e106c06783a1008a369454987f4853b0a7470942db918a0b6c4898bbc85b7081c3a5429d8c3e16c430c4291862a26846b0830082d336ac144415d82ba05a40cf4279927204b43ea42638b2216344a0425984f22a5c59581fb1669087640c891b00d21eba067c0cf1cc5075e11581df0ad106f610e81d680ff020c03f81828343298c2b3869281bf184c2ed403b81be00ec19e8aac80770ce419e803b0362037c5748ae706ee06846d98262807706c406f81dd1b4a3ac46d98263037a00ec2ee865b067a2ba41c7853b069a2b5c068836519fe138201dc03b04b106f6758833d15d9037e6d28eb1036236cc131833901be08243698035188e310c32b82910296177c18785c11872036c087865881bf0ce47588b95065e037c6d98263012606c45c886a7171a0e3c29d807b05e2106c0de895306ce0f1c6bc864f07d506f604984f3002a216a06fcdb301be07746d2826306720cbc14e820917222e4c5b68b8d037a2b7214ec209171d037e0d88eb1187a0ce41978c4301be30ea131cb97067a2bbc1bd8209011631220d8c26315360d040d88a9b04c72c841048263168d06c614e8b45067a06c4590429d96860cf459f837f062a2c8419e8d3b167d06c60d881e31475098e0fd808b166106c60d88317167d06c66ea8b3e82fb06c40be4033807200cc01f8a24843b1f34132826283af1f7c45b41c389d6165467a851a820f075c083410b825607a408541178e2e3342045c117091a022c0ce84a2811735f4045822b091a07cc2cc829d19b5045e16e848d033a128c19f81c30b2e045a0e1c48d033a128c6f38cef1c41045e10e819d0a62070c24687030b0a1ac419f8116857b281c6ba429d8a6212340e18271053a08ac10e833f0ac2113c4ec8703022d0aee19f8560853b09c466142918a1600ec26089cd0bba104432d8dba85170a2c18b831515210a2e638831b15090a1e48f8b0884d336cc28e4217946628941038a2a8407388402e8d7500aa026a0f0c11d0765068601d84c10bbe17042ec863d0cea3c241f18c9a831b38840208785031338d431c868a82f706dc15e414988863aa2090c0831af5045e67687f4817f06842c240b98422008c34f408d843a39da042cceb1e6a0a72000c0010ba5020600085d080fb00042d0405d80ae35d2017c52f1add00362c680058a66062c3ea40038896131c2194001800a000c01e8387001a0c5c2008115077e191c30d82eb087e0004090834313750036000800d12950006017800d0002000c0028387011a1004223805d12be254408b80090a1237d432483c080bb000c0028387062e04540f0402f8006017408a800d000a0e1c4b3894a801b00bc0f181210002003408789b700bb000c0028387007a100418a8ddb060100be090833503c604840008003000a0e1c01e800d021e078418a8a0f07ae0d0c50f4001800201740178959000a0c540f18a0880bb00040018005070e26b40f0811713c500be0008003000a0e1c18b811503c226b2002c001024200140bd802f12aa000c0f189a913f60204118402f82f6000c090808d005e01744fd8465135202141a18739002e27fc4e88e8d0bb218841ae807c810b0024046405d82f60172040c5d90c42062202ec1890c6a17846fc89a880070484046800300ba263c2298dee80bb000c02e812102ce02340db80be80bb000c02e81210172005c040808502b61b1c0714085800602e400b8121008e020433e84d481030484046807f010a02042ff823f1aa205241a2841713ee06344ef414988060ffc20083d5125502e609080b9012e39ea05cc08d017202fe58a808d0242011c45689f7047e277c0c6818881730174090817104da0b6a02ec0010242001619e89f280070004090808d0006132c002804719ca017405f86f7017204041cd89ed02e222b205fc121008e023402e84cb19ca005c063802b017e32dc34e805906c502fe00b804700ba38fc456840905b615e473240b9824202342658ce50002020c37b839b135a07e44e9405d836e06cc4564005800a251c18b805d00022644001840307fe23fc47d8287080e10141cc405d8806100447e4005800a078c4cc4005824200141a08286800b0c5409080011322003408781e11311000e000812107fe1004001899513220db402e800d021e02e44cc8315017e0efc0028b1f0c8502e60008e27132101760018995087a251c18b80bf02322632006c0590f090026225897280070024001800d02320004090805d13c50026001800d023200244f3400d80120524001810f04060004090800d12be256402ecdcf00360172006c0011aea01640068a04800705240048003062e085c26f800d007e048419a834312b60f5c4b0405d80c2017404d400d802e) (ReplayFast.packedGroup 6 0x1674114802510b5055667181ae811f023c057822919be08843d68d2f084e232a05fc7190a36117c05f8cf4811f051434281b50b3a08a4012c221015e127438e833f07ba0a1410884ab0cf22a9c33385230a4a197416b854309b2009428e8d990526078c19c84f51c86049452c823b0de6139c0478908815f02bc463829f11da055440682790b360b9442b87a9121601a4168893d0b1a343a168c4eb0a620a8c15d86d4815f0a7c0aa880d04f202bc49e84eb073e24d41d8890a853f055440682790f5206e4114822101460b44034890a82ab09e417288570f52025438e83dd053e23b434d830b118e04ac0aa429f84f21c741ee82e510ae1ea4002858d075624f2057c7a911da009c30785b90b960b9442b8095053206940958151015e044414f892484f30b9442b827905321ea404a81a505f223b41148221014634f42d9810b0d36231a17cc27905ca215c3d48095034a009c30785b905f202ca13cc93b127a0c8466f88ed0b2209e46774321927620341dd890a84f30b9442b87a907ba0fc413c431f88fa3cc2172c2e51d6e2032172c90b04f60eec49d42d18f52167476e82d110ae0a1414d867705ca231a185c29919be24f20aac7a9034a05542e485b71a7a06ba057c8ed05f202ba17ace31017101c60388794819b0eec477407191da11c446b88df0952029417a87db06160ec423a88e90b6616e431b866d069e18cc17988f1019a01c217ac1b705ea3cdc47842f5814a12a423886330cda181c0f182f51c2e23a2186c6e31c3e3a2a174c44d12e50b86296852b0d85000e00185151e450a4e6dc8caf060d05ee2ce817a81b7293c62440b78b860e1c06d401980320a4c05b847b084502de4b784e5016d0a4e1f9826c8033151c2ab826d0031055e1f2809502ad099613288de816b02d4033820105d20884255823101460c2c14986cf05c10c2e47788d70d6e1f6a174c1c1052623bc59c88d685270a4c407893707622432149c2650fe60ebc40542018f561da41328794816b08c405a879b0f56288c6b986fa816b0a4c0d680670b260ba405a85b70c1a34142dc866d0b6617c41858221198208046d0430b852606b4033859305d202d42db860d1a0a0a1400b8eb7046203fc71586cd07f21c446a642e99d6e019c0528d0f109d0a4e3ca8293014a237a149c7951d6e20fc0d2806711be23bc46b84a90c5108c645382310b261d2437c81ad1d6e20b404a8e190526183c2e585b90166343c0c5806702a2034c09242318e9206dc79b88ef0b1e1d2437c88ab093a08c475b882d096a237a118c4a911bd07662de82488297007c1048aa2807f00fc19c803f1b4a320c174830f18f6196408781d916362f04640830b146208c41c1814b0b0d0c2e01f8da519060ba41878c7b19523bfa174cbc103b22c6c01b803f1b4a320c6c581dd1d222f4a0ecc33d007f31d401f831503b100fe5e08c75007e04a417486170b4a078c0ee8c49190626845e941d983c6320a099c6d90dad017e1508a27045e39bc0ec805f0a6a04ca166c2cd04550c164a18818835f08a4110417b8d62147a055c0ab02bd05e609e8259071a2b220b1ccaf14b205ea042c0eb035e02140b1817881f303ac07c41ff87720882003c45b000e2af209ec13d03fe07f41048ace85d70dac396837485af13dc3e9422584320892065c0cb05d50a460098290806b0b5c01a42638b26098a0cdc19103350c06225845085ff09b43ab42f9814a249217bc22f04a90bc61578273048d0bb63e88a0685d70e6c3858ed885cb042c2d942b7856e12ca169c39508ce044c12c4217842e2a84104820514f90a4601080830d2509a61c381b084bb01040908dfb09060302116c4390521030e7598de5018506ce0d983fb19b907fe58981fb17fd07e62cd847d0bc612ea019c38114a100b60198d43149a00b45584089811203b205fc595017d017608d805c838b0b5c01a8a371b4a0b5c01a8269146d00d64498ab1006a2c92085c5f10c02042a0dfcdf7002e35ec02086a3031906260c48a3b067a270c535418987b629cc1038dfb14d105d62c28cd10e72146a0afc4c906cd02ae12e869880f7006c00881888073057c4ed80bb007209041bd403988ce02ec19d874f02be05d40df81fb17c2111c01c838b097a185431080ab08d60714240842909162f7403d894d064a2f7c1e3836907260c542858ef4838b12f430b85a50c36196c1c581fb033a1c0418a850b045a128c5ea85750a9a15540e28843178502ae1998bdd097a186c32d86150c420e2c0558bdf129a11bc2408bd51e1607142a685550f4902ae0fc84810156130c11d8bd483f3112478585390a9a15541a686b31cd22f52055c449088e06ec16985d508ae02ac284847e837f119c05d833b0e9e0b4c0ba815f16e22e441998b8d090a07e40ff8b8f04820dec221838b097a185430d865b05ca2dc40df823b1702130c2ea845708fe14246d342e5971a2dc425e86150c4236a41e3861b0cb60e2c221803908d61afc18a822d06d20e4c77a422d897e10dc44541ff80720dcc1e586210c2a0bb40a4843903fe0dea0fccb8d02ea2e440af846706761d3c5b8841b089e0dec25e86150c4236a41e3846d045902ee233833b0362119c0ba815f0e9e07e422381fb17c20e3470e861f0bc202ec260837a817706c40fd8be1029608f405d8bd483f3119c0ba815f03f2)) (q (ReplayFast.packedGroup 6 0x55a1b3cf371e150d961768d7486c708ac0ee856886bf2a7c37740178962005a019c033173105760ae8a0686bb1ecc3d083b50f59005e00b843080df005c037417b802e05ea1acc01715f50b8600b82e080bf005c02f4357802e1092044c017011107e600b81f88187005c0614117802e045a1aac01709750d4600b87588273005c09c434f802e1c5a076c01701d90cae00b86ae8653005c4fe4327802e1c92192c01709e1063e00b818e8647005c35a4313802e1ac2185c0170cd5024600b809085f3005c34b42d9802e1a5215ac0170c9500ae00b802a84ef005c21940db81b62e5a132ce47038d085649382650ffd06060c0839e834f2c5401d417d8fda0ec44794157867e3b32088c111042e022c386414d893a0202088c111067a29dc7458ad28223292c0a6811114ed05360018a7f14960e146e4414b845605f46da4111867a0cec515820914f9007e00f814b042903ce0d482f91d6e1f8a040c081022203cc4248edd0ff223640ab891d0f3a24040a682e481e7055c48e80810ff202bc0a280f28303000c2f9415787f20444046c017011902060888eb70e3a02bc0ab891d07de02020abc3ab0223055c129891b022221240ab88d91372183c2dc879d034e240405284790165055e0ab8d191239055e0888849123602bc2c484db07ca330c142879d034a11e4294829b1179044675b8e590ff103ce14c81a30f3a240405284791932055a040c849122e04b448080f30ff2044404088d90c9a17341ef816b850a330a079c84907c604b448085390f3a029407984790b9d03ce142868502d502064248917105e0d442928901015e1d4448882990346149409683df0b8e172c341856f12361984282879d113603cc05282b50101044642481a307c604b42c682971a1a183c3ce85b9014a0e5c340811105b105360878e5704f60872089c00303c901ae10382051609012e0b88740806700cc19d8ba08067033c525811300d6012c58a8ed7018a0c6c19c8ba3093600cc5ce411382262e8c1c480d306720cf45ce8181092a0532089c27708a637bc06980cf14960f7408940338aca00ca13bc3391739053624d84d90a76159442d4113892a06040358b9d00ce0e0c08a866e818b30940898c4f018a01ac1c381130616313a089c0cf14f60314092806b02260cf4035833918b605340c0868c818b09dc0628313067a313a189c2e31d160c4a062c20305b6080c0624321801600a2189cdd5173d0c2e6e48b9e84ef0b6c062c08b0189030602380c083c3005c02e81e0836b06d413b43018e4608c20f0c04303c10bde259830f082909865648315096508b656484b301be09641c3822c84070984101413b802e04ec6858ddc84c303ac3898d7a811b13ac0464253804608aa08fc65502a5008e108802282071f8c3b287f90fe2094c1a940238046003408188590fe9040e0e8810301fe38a40db8583023e004c3dd8ade823f38a42c181d101fe0bdc0818afb023e07dc63481e4801b0c2c130872906022aa400683e50461003639485d704c20c040068aa884c323642eb830b0e520c0417c88db04c20bea185cf3d0e650c0675b873285f70a9446a42618d8a0254130406f889e155c6f18eb300dd0be60d281ad10750b960d680270bda1a0216bc3430e0d0b261c283c484ff0d042b5426d85fa2a1c1c48a3e83db07b43dc424f872a0c4420a41f5916213ec0018d9882a7135c0a9820902dd037e2ed80df0bed075e087826a82eb10bc15741338e6e144416d41059062325a05fc3130b5d02362ca80be8033125c2b4400989560bea001c08d0032112c23f84631e4a04cc004800309fe1fd41278104826702342a984fe811b11ec28a801702ea063c04681331db6039c077822b0152075a099c2410032000c3a08704811b02340f1801902ea04cc67482d2826711ec00b818f09d602340f18515089608ac0eb84af033206542f1840907f61c5c037828f026505d600b849108f61454289889502e906461ca811908cd03c6333865d0bf50236046847b03c6144c225827b01e233a41a0801704563b3416b81f5032103c613d847b08961ce40788d4f1d9a09b400b8191832201ba136c0170032144c28a8549002a123c1a540f184f60a1400c85150006136423883dd0482156419c840707de071413f84a505ca0df413682f901e2206c5f687c481e3163407882c9102a1db468f880285f31fac3f787db0fd218cc65f8cce85cb1424172427f80321454284827f05cb0b04114802501562d641b88545088209aa13fc0170bc6045c157426d8ffa1fdc07887e2811b09b4661847b003214540c7849103ae065471e870480071efc001808d1b1e3a22046c003011a31a429685e2811b000c00b830119dd000e0f18a59195e077c27f82e50006160423d823f002e090413f822b011a15a40c7400383c613fc23d8a59002e000c39c81d7024a0b961208cc285af138c05c868885a323ac035429f9b3e0a9436d40d9900e03644294279803209e45394189949206243a14279949209e4149c209145109e600c8189149106be1a08a6e82ab0cf419d8742811f1aec1b580c70e45009613d8d19015e330c14d80250f5a05543c64025858200943ed808f0346330c14d8d19015e09e44658d2f035d09e62c58095093a34fc0d7408f99860a6c68c80af10b6055441a40258756023c75b8685036a) (q (ReplayFast.packedGroup 6 0x2dc15180051a9e060c166801507fa077404e8f130686155c5f786e505560bac1b640378b2e33b42cb83fd002a054404680711a3200dc1fe80b50166094a05ac071002a03d42cb8cff029a08f412b4071802a346401b8285015e070c5308231040202d410a8a2305563b04038403781ea165c1fe801502a2070c00a8037015e00540d880d3006e03343b483bb0f5500de01b81b0819b06c406982851a32005406c80cd006f1bac2a981e504d200da066c0cd0575054612087411cf6104a06cc593050a0ff468c837d0586034c68f815101b2249a069c3fd050a346400a818b111213b4069418b8dd6154c3a681e5071a00da0a8cd1f07760ed43ff40f581ea005468c81df02a2072207ac0f503a60aa411540f5831603d42cb854b08d2076c1ab84af0432126419a803881eb165c2a5846909d6062c1fe81cf03b608a4118800d19da02ce142837d0856061c3b085a7054612a476080a505de06f4059868701e9073e0e98d19045507262cb84550655062e0e88ec682a30754115414d8aba134c1bc412f81a23cac12340f58f2e025407a88f5025e0f842e780a511c9050604982a481eb23dc3cb88e5014a12a407a88f902821fb446d879711ee3ce423a414191ee239425487971d6e210407a85f911f103d607a88b707fa21040958797034a165c47280a507de339c04a80b30b6a171c0a88ced0eb903d63cb88f70a6e05041f788e507b2029418e8d030c7616ec07a83fd1082069478f40f591ee23943cb81410a6e0fbc1ec831d1a0618dc33284a91c0623e206bc6db0f6e073a06ac85d012a1eba03fc22b0106025c03f82af064e09cc11b80b904b9034e057807d0f3623ec68c8eb511ad0286776861f0142148205bc55b19dd028604a80b6813f1dcc24e876e80fb0534000405f9022127405740059bce388416e400181021e8400087fd1d6e213400788dd0b26017c38e83dd00090046008801b00e60c2a02fc00f04a6003c46e80010ffa3adc42687a101023c84482400f80021ff475b884d0f42020411488770d3634bc460400180021a6c000800f021e1e8404088dd0f9e1cec02f822f109a389470c81c903a2182443b85f11dbd0006007810f0102230403e884d0002237439d8d070c1217c4487825f075a245203ecf17001e043c3d0808111ba1f3c39d873504fe024c27d822b159a38ac71283fb0afa08ec706400f801e0006114800110ed003e46e87a10102003c42686c1012a09fa007c00f0f42020446e82cb0c1a198c2c981a9045603d448280a51b1a0c64105828300f9003e3d088dd03520a1400782a1045603d403e80a5120901f646087a101020b2c3048593056201f40978919168215dc73e8d1d1946024c01c400f909a1e8404088dd0596183c2e581a90e621cbc04a82930316027c0508279022a034c06b80d5001e00ba149c0810b2614cc3d04283836602043d0809304ff3ad448240018f42028c0408cc305360a9c0004279909a1b040a8425f8f42020467f885903923b7c43b40098952002212ec49904ed095616c825483d7149c0f5422d857e0aba102c269005d06be08481611bb9069e285880e82db31dc54641558636085a0a5c06b1561051619a827e81a7034c1348115005d048e2338121806a08b2082c09706a103de28587d6800306a442688c1012a0acc694812b10ee000407ac0f701ea245442c889e818f097c3c38353112d02f61be82ef0ec2061c14f85a680f70cec0fc87091d66147403d819d06863794738803904a608ac01d85f5040a1bfa03dc3430a3a1c24759819d067e36046f284a31ce200e4129830d045600ec03d82ab1d6e0d8c1b288ae80f71c241298eb300760aac2fa83630332048c14182ee80772fbc7418226805f00bc0f1814e805f00bc0a78037806e0d0c1b3403797163b2c618850712fe081c020825d010604846108341036205140b6807b185a052c015821b0d3202f4615402f865e053c6d281a70a3a0ce419e8037005e1afc5568b97172214ec1c0893f07fa37a2017c14f00760ce401b833d1b4a069c28e81dd008a06ec0aa835f15d62afc5778ae515d2116c29d838106b62b9c06780c706ca24fc082802f06b105561048037829e3ac401d833d15da0ce46218b15007e369428e8d8b070200dc0758de8806f36947588c4703ba2f2c22d803b162a362c5ca833d15da00dc32c8c39061e27320a7c14f02aa29aa0a7c1af14e60cfc0d78a73029e0d0c3f38038829f09e453a8a6f071614e41498a29097a186c32d865307da2b540a781b1022229241a6823b14c909e6524827914e20c546ea4293835e0d0c53941af852629240d78207022106be0d7849b1bf60f6a149c293149106be17181b1093629ac5248743169206ba09ec50b1c26191416440cb803e04f41c58ac8811f08c4006808f05560c1c065842306d5023e79284ff011d0e0e23d84f70a3d0aee05782bb0fb50b86008801b140e06dc18542bb9d821ffa098c4eb0b2a04c417082ba86f70d840c14377808235ec2b3871a86e71bd466941f9800607e2194c0eb0d7103ce0d680f2807f00fc54a416982d20aaa119c23306510a366fd870e82170a3408541fb960e2ebc0fd8bf681770c0405d436d921a13b41af436989521e621b3c08b007107e622481df0e1208ac0f181f908c231a41b382dd1afd07e622f871903f212340abc569032a) (ReplayFast.packedGroup 6 0x14000807d009a014404a827b1581014604087930f3212a468d80e10eee031c75b8086809b020410685ef0bd616e433380b106d2380a01ac00500fa01340404015800a0004040802d08e200d400a879f07ea236a00ac181000a014413d8003048e0a14115807d0056076415782f1046e222417a832309321d5419b801480a3273c2cd8181000611c4002800100fa020401587190a7e135c46b83f50f3500d60168003000a01f4015800b049201445d08c2702222f3401a8c5e80a308ac002800100161b0414a873511b6388c07780e711720c8a026c79f11b60d4c4814035809e366a016c00b03c900ae0158709045500ae002802b000a3acc00580af089e063c6f28156805726ac0574029910e21844698d2f0f6500364668028801700b426c800500f600ac0ee800b072a119c01684d903be12cc286851d032222cc3fd813d02c62b2416f800c805b00d4005804d005600b4382801f000a01f455c8241005a00ac0058051159200d4796825880a300d4016800b009a00ac00f8003086a119c00281dd072a2fbc20a805100fa2c5455c85ad154900d6005802b005a007c00181dd116500b6026833b015e000c5f7802d03ba0b5a016c04d015e000c002844f0946018c5f7833b043e00ac0058035155a2adc5588ab308b21c243938363005900d60018005089e128c240833b014e0b54015800b037637545818aff1d4a10ec22c8af1047a090456d80350cae39442ec85090baa36fc2628b0080c70134015800b03be0774031833b00de269c55d8a3512ae07ea037c22b00c6001400e89aa80c707741158cc3009a00ac005801f04820b4c11e802b001607741ca81df09660014031841515ea02fc03e8ab8809b002c026806f0056007c120870480df00ac02680050016077c0ee80af048208fc2278b1519861c34061822b17de09f439a875300462abc08c8102809b00ac005804d015e007a026c04d0056002c037823d06761c12037c003009a08f401580050016330c5558acd15b20774092817f01021b143608753018e040a015c2190056330c115404d848e000c121800b03ba01fc026802b013a00140058709083e0c94563806e813b392c0058259113a0e5416980a1159101fe002833b0486091c0ee8003050a002c09282df0456086416988b3020501260a58af080570864115829b044900a60788e02801700ac1a1800303ba002c10c87890d3636d2005c1dd0056000c053800b14720c7c0c7817b06f5002e00581dd067a00ac001824119d200a40d8804904a500a60ee802b0006002c6748241067a392c014804997de1d12014c25307b625fc134811506420372005ccc30686002c08781dd04560864015833d068613a40018e4b05ce001475b8bef0e8a00a403e86c10d95002e11582190056077420f833d09d20b9c39e80031c96046418b80290016012416881050e81012618b83f680570cf40158ce9045608640ee81df159a147405782e70e7a13a418b800c805707740ef8ce90456107c5668361043201fc0b8817702c2091c0648125015e00ac39180aa8057012404b802a80ff0cf404e80af008e1b740ef8df719d208ac10c81dd159a029c22a807f068214e4057851d016608c40a780db133a06144bf40b3815e02cc1d28381175e02d663a81fd17ed02ce1bf83851776157c6ea40af800a01ea04ec1dd024a091c674822b0432075404e81df014e001415782f1046e02bc1a48345016502be1238ce9000a0abc11b82f1014e08ac10c8acd03ba077c05a8347015d02d6115821903aa077c04e80a7068602ce24c845504ed02be531824701561c8c1ba8049025e29b409d40ab8a3a08c41ed81b101b6267408a81a6814f0ccc19a80a70d220cc419781791592119c0ee82d3072a09640ef84b3113a392c014800b1305029e1998691066a077c25984670e0a0cbc1988241003e032c28681dd09662b2444e802d0791009e04680af000a206c05580a70f82025414c8027102a1494163812d0fd63b9c00e85cb10321a0c2b74027800a206c05387c10532023404a80ab07de20140528cb30b9e183c09580270fba1fac2b5829b066a2bda055c005103602bc1f287c1014f09ec04080af076a206204fc00510390236043875f0ede00143b9809f05321d9c25480a7003a1dc470186670cba0232053c76f0ece12a4043875f000a1dcc14c809f0ec60df4755408d8d421da2043c08d04f63c5c115876110b2021a046c76f0ece12a478b8763000a1dcc14a809f01c1021e3b4876b07521d92038c1710489016e0d28cc3050a327201bc3b5015d0096659866c803b00dc0dc859f1a9e07d4661833f068208a40c0850905820fbc1fd8339066202ac012802d003a000c23e845f0e3219ec094816f028e0d54170826b0932043c043819b0e41007666881e5111e016c00d801d028500de2cf8d4f070606e40fa8cc3067e0d0411481810a120b0403381e319a23a7c28e829b0482063c0128339040a071472583ef06621de424c837103ae0432008c01101d900161fc8004802b09641c4801e800b00142cb8cc3006e15942b18d4b09de14b417c8015090e10240ca8182806f00146618597045600dc04580a6806f127c1ab82fe800b00dc0ce8015016e0a8c00283fd0686165c20481951a9e155c0fc82cd1e2601c42b4823301760af40f24071806e07e42cb8409032a)))) (q (q (ReplayFast.packedGroup 6 0x5c36282fa802f3adc3f180070772235a004c009000a0002004c0090102001c2848023002d00ce00480070a12008c0408793000a000400bc295058a1834331860b0cba03dc25b4009800a01f2003c009006600d411580050b3601ac1578007063e018a003c00b006a00ec0048005006601ac0f28181055e166c115800700560c0c18f8017022e147c17b8377062501ae13d80088077002413d8009030200d423e81e30006166c002822b0066001c01582af069e018c181806b161600ec19a8247046e02e424c832280d700ac19e824e80c707b40f7831280932ef44e18b648077002c6fb8719052100d600e8008806700ac01981e300760b6c0048007062a00d428e8db3007f00ac024403b8066002400e822b009a3adc2df87848067001c0158033007600fc10b8317009301ac024820b175900fe01d80330012002c01f81130492059c0b98ecc807f330c098834100160a3c366814502260914068836a80770cf4003802b02aa00ec16d4033800e00ac019833d02aa031401dc003089a3bfc1244033822200240038e8b00da000c66184650e3209241158033007600f610d803f19e100ce18b802880130014004400d8016044a004c00d006600240db8126801300cc0068009000e00f4092810101fa03fc0c9819715e6018c047816880c7002c373403d80660034092810101fa03ec07f803d0012001c5798339005605a403682ab046209047928341023d00f6019800d0012001414284dd0fb21e9c19440338012001c01e80050066018c0348797052a1eca031c7ed052a2072019c007007a087400280630066002411582110056002c5e6804f00de03140018ba118be309c30185d9192a072c0e6824b08ba1d840348ec90fd901be003831b007900fe0b382b900c21a9201ec033001a002400280070056085c0a7811109ba08ac015800b012e026427481130436092415c82b505b205f414a80d6806700140378009045600cc142800d0422001c015800b00ea2a2c52b8dd30bce32542d485d900f205f4131803d06fa00fc049833d041e2874542403f805628cc01f80d50dc22a44755832f02da129c254899e807b002c0158a57045608445458dd3192a17642f3861d007901e6005802b14ae08ac1088a8b1ba632542ec85e70c3a01e401ec3fb151e00f401f8a9114a610ec132403f8056000c529803f088a099201ec02b02e20cf45208a850dc200f40a48003007d01e6005828519fe01440a7407580ea01e43d788f705ca250203cc49d11f23b043d9407592621274499406f80120a14003821d00de1e5c04687a3035612a4755800500c501be03487ed1d82201a031c49d060a01a43d94033801a0024115800b0226079463482e9003600cc1a0806f0602018a037c73f1bed018e006802b031200cc00581e505d20d0408981b10dd204544074033801208ac006800b03ca31a400d82e908e2001c01580330087062418b85068037002c67f830315e6006c6e5810680670bcc0c38761006601a40d48cad0b4d00ce3b081870fda0fd404f400d800a00240198043031a003414280070016018c67f87f480c7078c033802b00ae014605e8761014a169a021c00d001208ac005807500860684022c57b036e38f2021c1e3000e00ac0218261001201cc115821b03c2010c006803300120114028806300562cda031c22b043601d40db82be80a308ac10d80750ab206dc1164045801a00cc00480050b79010e00680330012010c00282ae808701d41158139008600140db832f0122067c69b83d1046a02a2021c139043609c435e8db3048d003675b8033001200340218045031a38840284057805e0c543e14051845600ac005813707f60d2c457801980320cb2006c033031a38844a9828503c60024033822b000e00ac00580770152016402b87d102ca0144123825509b20bdc26782ad0542328c6858063030e035c2d384a90019018e01782e31145014603b803300a20a84019818d1c42254c1428009000e08e46de842909a230040fb817d0072061c3b08ec10b4d014603b805700660024115895301520594005825b0af2364a019c0090456001c005803304060924121804d010a297c4a984cd047204d4071404d8406090c12484cd0082002c6bd8a631bba068471085830b0234441404033806600ac0f182db0012001c18a8035000a137201ac0cf005100ce004802b0e6e0ff407c822b000e002c4098d5b19fe07040c380d70ec20edc24e87ed102e0a540d680e8805300ac0198af10412314200ac02b02aa0b6a004c2291e2e002444280d510ba1ebc0d280a31a7a16cc085869b119d002678b800919860a1434d8005119200543958e02802b19b4333865d002a338c2a083e51045005641b878f012a0f946594009800a250434d8028800f02040028001000e00742cf800904a222fc1148ce310e90026003801d0f3e0014000808110962cec0d282a51205001e004801503c608ac1088005000201f404080070d820a5439a879311aa06cc0798140800f00ac0058ba1018a2f34067843b000e3142004c01503c608ac1088005000201f40408285006a06046ec804d00120d0438e818c8013162c015800b0966119c06f841508b6374c00485e5192a12e42f4865f0cce15d433f84770cba2ae45be853d081a01e40f5404d850a00d400a81e303ce146427d828500ce) (ReplayFast.packedGroup 5 0xd8c2514019802e00546ba80550406017471081dd05da0af43c58cc31ab60d2c00c822a802b005c0f18027002a004c34d8cc3000206d4015800b19d2048a013c0271986004a013c1e3004e063471081dd00261a6c11481f100560482013c067005e08146e4402184520082012c095034a028c69e810b0b65007e015800b0072007c06f8395053a2b22010c22b0d36001478b803302d6353c1a083dd003a00ac0138025198600ec01a87b50042208a01dc02b004e1e040468021836a006c0018020806b04ac293802b0016069404a8c9d1966019c3028683022609bc2a081e700362212019cd4f06820f7400e802b0016009c01287cb0f06221c412812b012a330c02d81b500ce044c00d402783fe001a012c01510da009440f8eb703fe1f1a012c77d10d60014437802500662192012c867004e0054436800510de21ac3be847302d60254012896a804f0014013886e80670a5c4338ec110d1009e1f28220804714246348e5c802f0ce46a78012802b14240034013800208aa004c1a503460232000c013002a0004015800b03ca019c02b8007002a004c005822903ca00041da8009005614442878017004622d46e4823d000e002c1da85090dfe02b41184023800e14442878db3002d008601582b680270054003802b0006004c00dc01f0a1e119a009c00700020ed400080150452078c0098009000e142411d89cf0036002c1188cfb14bd006e015804280270024003850918d2000c79281e3002a0004015800b024a091c13881f70026008411c8cff00363b5c3aa8e331c86082400286f100bd005600480070a1200546348003004637ec0ac8e0080470cf400a800303c6002414280010056002c01380230522089c6fb8199032a0e9c7198e4303fa0d041b9872305760232011c015004e08a400181e30012000411180330046373c0d78302804715ec142802b05120d046c98dff004500ce0258008804f000c11481e3001200ac0058125195e2964113857b0b020d042ae828c802b0024005802d037e063402282908013001c0198027067a001c0198009004e010401a807700b2080c000802b0dfe1b8c103801508e6012463840358012001c01980271d6e0132013c02b026500560048001009a3adc0138006801300cc000801500123a2a013c3bb004d00260158009051500560008033067a0052019c0070056000c01987370a1e1dd2019c007000208a40f180330436000c1248509010633c4060803d1de6026c0b3815b07fa0424032833d011e0a22019c02b0e0a13a418b833d05cd008e00385090e3e014200bc02b06de2efa004c207050d000611480050002002401980f30102)) (q (ReplayFast.packedGroup 4 0x7e0088001029e005452a8a6700a62a02000c02b000200c400a80170032077c0018129038e177c2ee861d0bfa007c6f88001002a00c409481c70bba17f418b801f9862305c5e8802718e9003600a80111c8637546188c1718ca014c5e840018002375400b80311d1a17742fe800d002a00640ef8003048a08240fe80291bf600ba000c017006600640018001002a0914008822b059a33a41678275003d00ce00b80311d1a176464a801500220aac01a821103be0c5c1888032806b005c00882ab002a000c115824519d20a6c58681f3003a31a2019cbcf1852304c027824d039500be00a8bf7178a2f5c0138bda805300545838ac315c62b6c013c50f0232099a006c011002a00341234015802e0004013823f002a00441158ce90e12350c09481c70bbe18740088775042e384c01f8028804f005412480110019008e0138a2c802b08ec11e80150026008c34d82291b6a00ac003897f0a1e02d200ac02b002a00bc18b82fd1a75008e6e480230e4500be008826d1b91009e1848a2e802b005400c40238cf60fbc0684019802200b200ac001000e008c5644011802e078c00a80190026330c120851d059e1c2408d811d01d613540728073002208a404487bb06960fbc0af83a31bb22c340a9836c803300546ba8055000a00640458709033a) (q (ReplayFast.packedGroup 3 0x1274333800d0cba143c6c440098026001434d800f0012001c66182a7003a007c697835c80131f8403487908003004c0078007001600842558473003e002401181e318d2000400a801103d2084c3148790804700ac00581e5031a38840ba84b2803f12ac3bd87c501461ada00cc01305b612cc14d8017842206d200ac21103e500060008a4480230004523400d972a0006008802d000200540ef8003048a091c038804719d238d411581a10b0200141464001803207e400a8019000211940018247048a00447418dcf027e018470b815c8003006400b81df0022350c0018129038e176464a801f0002375400682090045) (ReplayFast.packedGroup 2 0x4c66182a70d360014010800b00021ec4468802510bd000600980050016003c0038cc319d21c24010869b003a11cc00080170032000c00d40018026002c0108cc3054e1a6c00e800500120002005c0131a9e0f746618021050a001c00580370101002e00987090cf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19154 : (runProg 6 (evenMask 217) (s19154,get4 s19154 0) p19154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u108 := (R u44 Z2242 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5030 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1085 22),Z6567,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7486,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3589⟩,⟨⟨(R u65 Z225 65),(R Z5492 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1497,Z6839,Z1497,Z1497⟩,⟨Z2700,Z7851,Z2700,Z2700⟩,Z3875⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5765 u100 100) u103 103) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6995,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u127 Z3061 127),(R Z4502 u120 120)⟩,⟨⟨Z722,Z6091,Z722,Z722⟩,⟨(R u44 Z2148 44),(R (R Z7215 u82 82) u92 92),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3254 127),(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5095 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1162 88),Z6711,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2530 113),(R Z7633 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3642⟩,⟨⟨(R u15 Z305 15),(R (R Z5625 u103 103) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1532 90),Z6895,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u102 Z2796 102),(R Z4030 u72 72)⟩,⟨⟨(R Z613 u108 108),(R (R Z5817 u103 103) u106 106),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1893 u38 38),(R (R Z7041 u82 82) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3123 u92 92) u108 108),Z4552⟩,⟨⟨Z758,(R (R Z6186 u82 82) u92 92),Z758,Z758⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7246 u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3317,(R (R Z4867 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1333 90),Z6746,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2548 49),(R Z7682 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3703⟩,⟨⟨(R u65 Z434 65),(R Z5671 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,Z6921,Z1606,Z1606⟩,(R u49 Z2920 49),Z4118⟩,⟨⟨(R u79 Z660 79),(R Z5872 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7112 u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3201,(R Z4656 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6250,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z7292 u82 82),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,Z3418,(R Z4918 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5192,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1401,Z6790,Z1401,Z1401⟩,⟨(R u113 Z2621 113),Z7733,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3794⟩,⟨⟨(R Z485 u26 26),(R Z5726 u103 103),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6971 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2990 u26 26),Z4322⟩,⟨⟨Z705,Z6023,Z705,Z705⟩,⟨(R Z2130 u106 106),Z7162,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3226,(R Z4738 u72 72)⟩,⟨⟨(R u84 Z1006 84),(R Z6451 u92 92),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2355,(R Z7430 u92 92),Z2355,Z2355⟩,Z3496,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5035 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1095 22),Z6591,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7569 u92 92),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3614⟩,⟨⟨(R u65 Z233 65),Z5587,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1503,Z6853,Z1503,Z1503⟩,(R u113 Z2731 113),Z3881⟩,⟨⟨(R u79 Z556 79),(R (R Z5769 u100 100) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u44 Z1820 44),Z7006,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z3071,(R Z4516 u100 100)⟩,⟨⟨(R u15 Z730 15),(R Z6103 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z2152 44),(R (R Z7227 u82 82) u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3265 63),(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5117 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6719 u92 92),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u113 Z2534 113),(R Z7643 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649⟩,⟨⟨(R u79 Z340 79),(R Z5636 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1539 90),(R Z6901 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u63 Z2814 63),Z4052⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z5822 u103 103) u106 106),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u102 Z1905 102),(R Z7049 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3140 63),(R Z4572 u100 100)⟩,⟨⟨(R u15 Z763 15),(R Z6195 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2244 44),(R Z7253 u82 82),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3326,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5154 u100 100) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z6752 u82 82) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u113 Z2568 113),(R Z7687 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3732⟩,⟨⟨(R u65 Z446 65),(R Z5691 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),Z6935,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2943 113),Z4148⟩,⟨⟨Z688,(R Z5962 u82 82),Z688,Z688⟩,⟨(R u102 Z1970 102),(R Z7117 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3209,(R Z4672 u106 106)⟩,⟨⟨Z917,Z6278,Z917,Z917⟩,⟨Z2300,(R Z7320 u92 92),Z2300,Z2300⟩,Z3455,(R Z4959 u106 106)⟩⟩,⟨⟨⟨Z159,(R Z5446 u103 103),Z159,Z159⟩,⟨(R Z1419 u20 20),(R Z6818 u92 92),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2633 113),Z7757,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3829⟩,⟨⟨Z496,(R Z5732 u106 106),Z496,Z496⟩,⟨(R Z1735 u38 38),(R Z6978 u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3002,Z4362⟩,⟨⟨Z709,(R Z6035 u82 82),Z709,Z709⟩,⟨Z2135,Z7172,Z2135,Z2135⟩,(R u63 Z3232 63),(R (R Z4744 u72 72) u106 106)⟩,⟨⟨(R u22 Z1025 22),(R Z6487 u92 92),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7434,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3521,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5041 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z6623,Z1129,Z1129⟩,⟨(R u49 Z2515 49),Z7582,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3619⟩,⟨⟨Z244,(R Z5601 u106 106),Z244,Z244⟩,⟨Z1510,Z6881,Z1510,Z1510⟩,(R u113 Z2739 113),(R Z4002 u72 72)⟩,⟨⟨Z567,(R (R Z5776 u100 100) u120 120),Z567,Z567⟩,⟨(R u44 Z1827 44),Z7031,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u44 Z3091 44),Z4530⟩,⟨⟨(R u79 Z742 79),Z6135,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2156,(R (R Z7234 u82 82) u92 92),Z2156,Z2156⟩,(R u63 Z3271 63),(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5127,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1264 90),Z6728,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2538 113),(R Z7650 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3666⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5653 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2850 127),Z4078⟩,⟨⟨(R u79 Z645 79),(R (R Z5835 u103 103) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7070 u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u127 Z3154 127),(R Z4587 u100 100)⟩,⟨⟨(R u79 Z787 79),(R Z6211 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z2251 44),(R Z7262 u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3359,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5166 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,(R Z6761 u82 82),Z1364,Z1364⟩,⟨(R u113 Z2573 113),Z7695,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3745⟩,⟨⟨(R u65 Z452 65),(R Z5706 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1655 u92 92),Z6943,(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u113 Z2953 113),(R Z4162 u106 106)⟩,⟨⟨Z692,(R Z5983 u92 92),Z692,Z692⟩,⟨Z2083,Z7125,Z2083,Z2083⟩,Z3215,Z4688⟩,⟨⟨(R u84 Z948 84),Z6311,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2328,Z7360,Z2328,Z2328⟩,Z3462,(R Z4983 u103 103)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5457 u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1478,(R Z6826 u92 92),Z1478,Z1478⟩,⟨Z2647,Z7766,Z2647,Z2647⟩,Z3847⟩,⟨⟨(R Z507 u106 106),(R Z5737 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6982,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R Z3012 u106 106),(R Z4432 u100 100)⟩,⟨⟨Z714,Z6043,Z714,Z714⟩,⟨(R u44 Z2140 44),(R (R Z7190 u82 82) u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u63 Z3239 63),(R Z4749 u72 72)⟩,⟨⟨(R Z1070 u86 86),Z6531,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u112 Z2377 112),Z7449,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3536,(R (R Z5013 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5054 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1156 88),Z6695,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u113 Z2526 113),Z7596,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3635⟩,⟨⟨(R u102 Z291 102),(R (R Z5610 u100 100) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u22 Z1520 22),Z6886,(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2750,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u44 Z585 44),(R Z5782 u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1834,Z7035,Z1834,Z1834⟩,(R Z3119 u92 92),(R Z4544 u120 120)⟩,⟨⟨(R u79 Z748 79),Z6159,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2229,(R Z7238 u82 82),Z2229,Z2229⟩,(R u127 Z3294 127),(R (R (R Z4860 u72 72) u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5137,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1287,Z6733,Z1287,Z1287⟩,⟨(R u49 Z2544 49),(R Z7658 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3686⟩,⟨⟨Z406,Z5662,Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6915 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2883 u24 24) u40 40),Z4098⟩,⟨⟨(R u79 Z656 79),(R (R Z5844 u106 106) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7098,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3177,(R (R Z4638 u103 103) u120 120)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6226 u82 82),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u44 Z2258 44),(R Z7288 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3397,Z4909⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5176 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1390 u92 92),(R Z6781 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2597 49),Z7722,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3765⟩,⟨⟨Z472,(R (R Z5714 u100 100) u120 120),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2965,(R Z4178 u120 120)⟩,⟨⟨Z697,Z5995,Z697,Z697⟩,⟨Z2107,Z7135,Z2107,Z2107⟩,Z3222,(R Z4722 u120 120)⟩,⟨⟨(R u84 Z952 84),Z6338,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2345 u111 111),(R Z7423 u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3488,Z4991⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5481 u103 103) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1491,Z6830,Z1491,Z1491⟩,⟨(R Z2673 u20 20),Z7794,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3866⟩,⟨⟨(R u15 Z531 15),Z5752,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1787,Z6989,Z1787,Z1787⟩,(R u127 Z3050 127),Z4470⟩,⟨⟨Z718,Z6071,Z718,Z718⟩,⟨Z2144,(R Z7198 u82 82),Z2144,Z2144⟩,(R u127 Z3249 127),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R u22 Z1081 22),Z6555,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7458,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3578,(R (R Z5018 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5031 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1086 22),Z6571,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7487,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3591⟩,⟨⟨(R u65 Z226 65),(R Z5493 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1499,Z6845,Z1499,Z1499⟩,⟨(R u49 Z2706 49),Z7852,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3878⟩,⟨⟨(R u79 Z550 79),(R (R Z5766 u100 100) u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6998,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u127 Z3062 127),Z4506⟩,⟨⟨Z723,Z6094,Z723,Z723⟩,⟨(R u44 Z2149 44),(R Z7217 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3257 127),(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5100,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1165 88),Z6713,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u113 Z2531 113),(R Z7634 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3644⟩,⟨⟨(R u15 Z308 15),(R Z5630 u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1533 90),Z6897,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R (R Z2801 u86 86) u120 120),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5818 u103 103) u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1894 u38 38),(R Z7042 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3124,(R (R Z4558 u100 100) u103 103)⟩,⟨⟨(R u15 Z759 15),(R (R Z6187 u82 82) u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7247 u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3318,(R (R Z4881 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5147,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6747,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u49 Z2549 49),(R Z7683 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3725⟩,⟨⟨(R u65 Z437 65),(R Z5681 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u24 24),Z6922,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u49 Z2921 49),Z4130⟩,⟨⟨Z669,Z5954,Z669,Z669⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7114 u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3202,(R (R Z4662 u106 106) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6254,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u44 Z2267 44) u48 48),(R Z7295 u92 92),(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,Z3420,Z4919⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5436 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1404,Z6791,Z1404,Z1404⟩,⟨(R u113 Z2622 113),Z7738,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3823⟩,⟨⟨Z486,(R Z5727 u103 103),Z486,Z486⟩,⟨Z1712,(R Z6972 u92 92),Z1712,Z1712⟩,Z2992,(R Z4342 u106 106)⟩,⟨⟨Z706,Z6027,Z706,Z706⟩,⟨(R Z2131 u106 106),Z7169,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3227,(R Z4740 u72 72)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6459 u92 92),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2358,(R Z7431 u92 92),Z2358,Z2358⟩,Z3498,(R Z5002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5036 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1096 22),Z6595,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u49 Z2509 49),(R Z7576 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3615⟩,⟨⟨(R u65 Z237 65),Z5596,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1504,Z6854,Z1504,Z1504⟩,(R u113 Z2732 113),Z3885⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5771 u100 100) u106 106) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1821,Z7007,Z1821,Z1821⟩,(R u44 Z3085 44),(R Z4522 u103 103)⟩,⟨⟨(R u15 Z732 15),Z6107,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2153,(R (R Z7228 u82 82) u92 92),Z2153,Z2153⟩,(R u63 Z3266 63),(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5119 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),Z6720,(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u113 Z2535 113),(R Z7646 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661⟩,⟨⟨(R u79 Z343 79),(R Z5637 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1542,(R Z6902 u82 82),Z1542,Z1542⟩,(R u63 Z2815 63),Z4062⟩,⟨⟨(R u15 Z621 15),(R Z5823 u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1906 102),(R Z7051 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3151 127),(R (R Z4578 u100 100) u120 120)⟩,⟨⟨(R u15 Z764 15),(R Z6198 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2245 44),(R Z7254 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3328,(R (R Z4887 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5155 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z6753 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2569 113),Z7688,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3735⟩,⟨⟨(R u65 Z447 65),(R Z5692 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1631 u24 24),Z6936,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2946 113),(R Z4150 u100 100)⟩,⟨⟨Z689,(R Z5963 u82 82),Z689,Z689⟩,⟨(R u102 Z1975 102),Z7118,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3210,Z4676⟩,⟨⟨(R Z938 u20 20),Z6283,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2318,(R Z7341 u92 92),Z2318,Z2318⟩,Z3456,Z4965⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5451 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z6819 u92 92),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2634 113),Z7758,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3830⟩,⟨⟨(R u90 Z497 90),(R Z5733 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1736,(R Z6979 u92 92),Z1736,Z1736⟩,(R u90 Z3004 90),Z4364⟩,⟨⟨Z710,Z6038,Z710,Z710⟩,⟨(R u44 Z2137 44),(R Z7173 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u63 Z3234 63),(R Z4745 u72 72)⟩,⟨⟨Z1049,Z6495,Z1049,Z1049⟩,⟨(R Z2373 u38 38),Z7441,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3528,(R Z5009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5045,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z6627,Z1141,Z1141⟩,⟨(R u49 Z2518 49),Z7588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3620⟩,⟨⟨Z247,(R Z5605 u120 120),Z247,Z247⟩,⟨(R u22 Z1514 22),Z6882,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u113 Z2743 113),(R Z4006 u72 72)⟩,⟨⟨Z579,(R Z5777 u100 100),Z579,Z579⟩,⟨Z1828,Z7032,Z1828,Z1828⟩,Z3099,Z4532⟩,⟨⟨(R u79 Z743 79),Z6139,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2189,(R (R Z7235 u82 82) u92 92),Z2189,Z2189⟩,(R u63 Z3273 63),(R (R Z4849 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5130 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1265 90),Z6729,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2540 113),(R Z7651 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3668⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5655 u103 103),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6908 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2855 u103 103) u120 120),Z4080⟩,⟨⟨(R u79 Z646 79),(R Z5837 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7071,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3163 127),(R Z4588 u100 100)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z6219 u82 82),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u44 Z2252 44),(R Z7263 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3392,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5170 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1387,(R Z6762 u82 82),Z1387,Z1387⟩,⟨(R u113 Z2575 113),Z7696,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3746⟩,⟨⟨Z459,Z5707,Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6944,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2955 113),(R Z4164 u106 106)⟩,⟨⟨Z694,Z5990,Z694,Z694⟩,⟨Z2084,Z7126,Z2084,Z2084⟩,Z3216,Z4692⟩,⟨⟨(R u84 Z949 84),Z6315,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2342 u111 111),Z7397,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3464,(R Z4984 u106 106)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5466 u100 100) u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1480,(R Z6827 u92 92),Z1480,Z1480⟩,⟨Z2664,Z7767,Z2664,Z2664⟩,Z3848⟩,⟨⟨Z512,Z5741,Z512,Z512⟩,⟨Z1765,Z6983,Z1765,Z1765⟩,Z3018,(R Z4444 u106 106)⟩,⟨⟨Z715,Z6062,Z715,Z715⟩,⟨Z2141,(R Z7191 u82 82),Z2141,Z2141⟩,(R u63 Z3244 63),(R Z4750 u72 72)⟩,⟨⟨(R Z1071 u86 86),Z6535,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u112 Z2378 112),Z7450,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3538,(R (R Z5014 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5055 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1158 88),Z6699,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u113 Z2527 113),Z7599,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3637⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5614 u100 100) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u90 Z1527 90),(R Z6889 u92 92),(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2753,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z593,(R (R Z5786 u100 100) u120 120),Z593,Z593⟩,⟨(R u44 Z1838 44),Z7036,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z3120 u92 92) u108 108),Z4546⟩,⟨⟨(R u79 Z749 79),Z6163,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2230,(R Z7239 u82 82),Z2230,Z2230⟩,(R u127 (R u112 Z3296 112) 127),(R (R (R Z4861 u72 72) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5138 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1320 90),(R Z6736 u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2545 49),(R Z7665 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3688⟩,⟨⟨(R u1 Z414 1),(R (R Z5665 u100 100) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6916 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2884 u24 24) u40 40),Z4100⟩,⟨⟨(R u79 Z657 79),(R (R Z5850 u106 106) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7101,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3194,(R Z4642 u103 103)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6227 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2262 44),(R Z7289 u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3399,Z4910⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5177 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1392 u92 92),Z6782,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2598 49),Z7727,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3769⟩,⟨⟨(R Z482 u26 26),(R Z5715 u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6961,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2977,Z4184⟩,⟨⟨Z702,Z5999,Z702,Z702⟩,⟨Z2108,Z7136,Z2108,Z2108⟩,Z3223,(R Z4726 u120 120)⟩,⟨⟨Z969,Z6342,Z969,Z969⟩,⟨(R Z2347 u111 111),(R Z7424 u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3489,(R Z4995 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5486 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1494,Z6836,Z1494,Z1494⟩,⟨(R u84 Z2682 84),Z7796,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3868⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5761 u100 100) u103 103) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1788,Z6990,Z1788,Z1788⟩,(R u127 Z3051 127),(R Z4474 u100 100)⟩,⟨⟨Z719,Z6079,Z719,Z719⟩,⟨Z2145,(R Z7199 u82 82),Z2145,Z2145⟩,(R u127 Z3250 127),(R Z4767 u72 72)⟩,⟨⟨(R u22 Z1082 22),Z6559,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7459,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3582,(R Z5019 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5033 u103 103) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1093 22),Z6579,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u112 (R u104 Z2494 104) 112),Z7488,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3595⟩,⟨⟨(R u65 Z227 65),(R Z5506 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,Z6846,Z1500,Z1500⟩,(R u49 Z2719 49),Z3879⟩,⟨⟨(R u79 Z551 79),(R (R Z5767 u100 100) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6999,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u127 Z3063 127),Z4510⟩,⟨⟨(R u15 Z726 15),Z6095,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z2150 44),(R Z7218 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 (R Z3263 u111 111) 127),(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5101,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R Z6714 u82 82),Z1167,Z1167⟩,⟨(R u113 Z2532 113),(R Z7640 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3645⟩,⟨⟨(R u15 Z309 15),(R Z5631 u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1536,Z6899,Z1536,Z1536⟩,Z2806,(R Z4042 u72 72)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z5820 u103 103) u106 106) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1896 u38 38),(R Z7043 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3127 63),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u15 Z760 15),(R Z6191 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7248 u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3320,(R (R Z4883 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5149 u100 100) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6748 u82 82),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u49 Z2550 49),(R Z7684 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3726⟩,⟨⟨(R u65 Z440 65),(R Z5686 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),Z6930,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2932 49),Z4142⟩,⟨⟨Z671,Z5955,Z671,Z671⟩,⟨(R u102 Z1968 102),(R Z7115 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3203,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6255,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u44 Z2268 44) u48 48),Z7297,(R (R u44 Z2268 44) u48 48),(R (R u44 Z2268 44) u48 48)⟩,Z3451,Z4920⟩⟩,⟨⟨⟨Z139,Z5443,Z139,Z139⟩,⟨Z1413,(R Z6806 u92 92),Z1413,Z1413⟩,⟨(R u113 Z2623 113),Z7739,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3826⟩,⟨⟨(R u90 Z488 90),(R Z5730 u103 103),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1733 u38 38),(R Z6974 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u90 Z2995 90),Z4346⟩,⟨⟨Z707,Z6031,Z707,Z707⟩,⟨(R Z2133 u106 106),Z7170,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3228,(R (R Z4741 u72 72) u100 100)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z6471 u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2367,(R Z7432 u92 92),Z2367,Z2367⟩,Z3501,(R Z5004 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5039 u106 106) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z6615,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u49 Z2510 49),Z7578,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3617⟩,⟨⟨(R u65 Z238 65),(R Z5598 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1508 22),Z6861,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2733 113),(R Z3978 u72 72)⟩,⟨⟨Z562,(R (R Z5772 u100 100) u106 106),Z562,Z562⟩,⟨Z1822,Z7023,Z1822,Z1822⟩,Z3086,(R Z4524 u103 103)⟩,⟨⟨(R u15 Z734 15),(R Z6123 u92 92),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2154,(R (R Z7230 u82 82) u92 92),Z2154,Z2154⟩,(R u63 Z3268 63),(R (R Z4842 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5120 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z6721,Z1235,Z1235⟩,⟨(R u113 Z2536 113),(R Z7648 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3663⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5650 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u90 Z1545 90),(R (R Z6905 u82 82) u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u63 Z2826 63),Z4072⟩,⟨⟨(R u15 Z622 15),(R Z5827 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1923 u103 103),(R Z7052 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u127 Z3152 127),(R Z4584 u100 100)⟩,⟨⟨(R u15 Z766 15),(R Z6199 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2246 44),(R Z7255 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3352,(R (R Z4888 u72 72) u106 106)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5156 u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1343,(R Z6754 u82 82),Z1343,Z1343⟩,⟨(R u113 Z2570 113),Z7691,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3741⟩,⟨⟨(R u65 Z449 65),Z5700,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1646 88),Z6937,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u113 Z2947 113),(R Z4152 u100 100)⟩,⟨⟨Z690,Z5970,Z690,Z690⟩,⟨(R Z2001 u40 40),Z7119,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3212,(R Z4682 u120 120)⟩,⟨⟨(R Z940 u20 20),Z6286,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2326,Z7351,Z2326,Z2326⟩,Z3458,Z4979⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5452,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1470,(R Z6820 u92 92),Z1470,Z1470⟩,⟨(R u113 Z2635 113),Z7764,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3831⟩,⟨⟨(R u90 Z499 90),(R (R Z5735 u106 106) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1737 u38 38),(R Z6980 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u90 Z3006 90),Z4366⟩,⟨⟨Z711,Z6039,Z711,Z711⟩,⟨(R u44 Z2138 44),(R (R Z7176 u82 82) u92 92),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u63 Z3235 63),(R Z4746 u72 72)⟩,⟨⟨Z1063,Z6499,Z1063,Z1063⟩,⟨(R (R Z2374 u38 38) u48 48),Z7442,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3531,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5048 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z6659,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2524 49),Z7591,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩,⟨⟨(R u22 Z261 22),Z5607,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1515 22),Z6883,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u113 Z2744 113),(R Z4008 u72 72)⟩,⟨⟨(R u44 Z580 44),(R Z5778 u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u44 Z1832 44),Z7033,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3108,Z4534⟩,⟨⟨(R u79 Z744 79),Z6147,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 Z2191 44),(R (R Z7236 u82 82) u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3291 127),(R (R Z4852 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5131 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1267 90),Z6730,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2542 49),(R Z7656 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3670⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5656 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6913 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2870,(R Z4084 u100 100)⟩,⟨⟨(R u79 Z647 79),(R (R Z5840 u106 106) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7080,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z3165 127),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R u79 Z790 79),(R Z6222 u82 82),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z2256 44),(R Z7279 u82 82),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3393,Z4906⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5171 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1388 u92 92),Z6769,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2593 u82 82),Z7702,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3756⟩,⟨⟨Z460,(R (R Z5709 u100 100) u103 103),Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6945,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2956 113),Z4168⟩,⟨⟨Z695,Z5991,Z695,Z695⟩,⟨Z2104,Z7131,Z2104,Z2104⟩,Z3218,(R Z4698 u120 120)⟩,⟨⟨(R u84 Z950 84),Z6319,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2343 u111 111),(R Z7411 u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3465,(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5471 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1481,(R Z6828 u92 92),Z1481,Z1481⟩,⟨(R Z2670 u20 20),Z7768,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3849⟩,⟨⟨(R u15 Z518 15),Z5745,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1770,Z6986,Z1770,Z1770⟩,(R u127 Z3045 127),(R Z4458 u120 120)⟩,⟨⟨Z716,Z6063,Z716,Z716⟩,⟨Z2142,(R Z7192 u82 82),Z2142,Z2142⟩,(R u63 Z3247 63),(R Z4757 u72 72)⟩,⟨⟨(R Z1072 u86 86),Z6539,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z2382 102),Z7451,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3542,(R Z5015 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1159 88),Z6702,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u113 Z2528 113),Z7604,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3639⟩,⟨⟨Z300,(R Z5615 u100 100),Z300,Z300⟩,⟨Z1529,Z6890,Z1529,Z1529⟩,(R u22 Z2768 22),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z602,(R (R Z5787 u100 100) u120 120),Z602,Z602⟩,⟨Z1871,(R Z7038 u82 82),Z1871,Z1871⟩,(R (R Z3121 u92 92) u108 108),Z4548⟩,⟨⟨(R u79 Z751 79),(R Z6170 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2235,(R Z7244 u82 82),Z2235,Z2235⟩,(R u127 Z3297 127),(R (R (R Z4865 u72 72) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5140 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1321 90),Z6737,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2546 49),(R Z7676 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3697⟩,⟨⟨(R u1 Z415 1),(R (R Z5669 u100 100) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6917,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2885 u24 24) u40 40),(R Z4110 u120 120)⟩,⟨⟨(R u79 Z658 79),(R (R Z5851 u106 106) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7107 u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3199,(R Z4644 u103 103)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6231 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u44 Z2263 44) u48 48),(R Z7290 u82 82),(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,Z3412,(R Z4913 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5190 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,Z6783,Z1393,Z1393⟩,⟨(R u49 Z2607 49),Z7730,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3771⟩,⟨⟨(R Z483 u26 26),(R Z5716 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2986,Z4186⟩,⟨⟨Z703,Z6007,Z703,Z703⟩,⟨Z2109,Z7159,Z2109,Z2109⟩,Z3224,Z4732⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6347,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2348,(R Z7426 u92 92),Z2348,Z2348⟩,Z3493,(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5488 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1495,Z6837,Z1495,Z1495⟩,⟨(R u84 Z2688 84),Z7839,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3873⟩,⟨⟨(R u79 Z543 79),(R (R Z5762 u100 100) u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1789,Z6991,Z1789,Z1789⟩,(R u127 Z3056 127),(R Z4482 u103 103)⟩,⟨⟨Z720,Z6087,Z720,Z720⟩,⟨Z2146,(R Z7200 u82 82),Z2146,Z2146⟩,(R u127 Z3252 127),(R Z4801 u72 72)⟩,⟨⟨(R u22 Z1083 22),Z6562,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u112 Z2390 112),Z7477,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3585,(R Z5020 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5034 u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1094 22),Z6590,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7568 u92 92),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3613⟩,⟨⟨(R u65 Z232 65),Z5508,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1502 22),Z6847,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2727 113),Z3880⟩,⟨⟨(R u79 Z555 79),(R (R Z5768 u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1815 u100 100),Z7000,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3068,(R Z4514 u100 100)⟩,⟨⟨(R u15 Z728 15),Z6099,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z2151 44),(R Z7221 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3264,(R (R Z4828 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,Z6716,Z1181,Z1181⟩,⟨(R u113 Z2533 113),(R Z7641 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3647⟩,⟨⟨(R u15 Z320 15),(R (R Z5635 u106 106) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1538 90),Z6900,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u63 Z2808 63),(R Z4046 u72 72)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z5821 u103 103) u106 106),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1897,(R Z7047 u82 82),Z1897,Z1897⟩,(R u63 Z3128 63),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R u15 Z761 15),(R Z6194 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2241 u111 111),(R Z7251 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3324,(R (R Z4884 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5150 u100 100) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z6749 u82 82),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u49 Z2551 49),(R Z7685 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3729⟩,⟨⟨(R u65 Z441 65),(R (R Z5690 u106 106) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R Z6934 u92 92),Z1629,Z1629⟩,(R u113 Z2940 113),Z4146⟩,⟨⟨Z682,Z5959,Z682,Z682⟩,⟨(R u102 Z1969 102),(R Z7116 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3208,(R Z4668 u106 106)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6263,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2295,Z7305,Z2295,Z2295⟩,Z3452,Z4954⟩⟩,⟨⟨⟨Z141,(R Z5444 u100 100),Z141,Z141⟩,⟨(R (R Z1418 u20 20) u26 26),Z6808,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2632 113),Z7755,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3827⟩,⟨⟨(R u90 Z491 90),(R Z5731 u103 103),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1734 u38 38),(R Z6976 u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u90 Z2998 90),(R Z4358 u120 120)⟩,⟨⟨Z708,(R Z6034 u82 82),Z708,Z708⟩,⟨(R Z2134 u106 106),Z7171,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3229,(R (R Z4743 u72 72) u103 103)⟩,⟨⟨Z1023,(R Z6483 u92 92),Z1023,Z1023⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7433 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3505,(R Z5005 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5040 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z6619,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u49 Z2511 49),Z7579,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3618⟩,⟨⟨(R u65 Z239 65),(R Z5600 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1509 22),Z6879,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2738 113),(R Z3990 u72 72)⟩,⟨⟨Z565,(R (R Z5773 u100 100) u106 106),Z565,Z565⟩,⟨(R u44 Z1826 44),Z7026,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u44 Z3087 44),(R Z4526 u106 106)⟩,⟨⟨(R u15 Z741 15),Z6131,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2155,(R (R Z7232 u82 82) u92 92),Z2155,Z2155⟩,(R u63 Z3269 63),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5125,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1262 90),Z6722,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2537 113),(R Z7649 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3665⟩,⟨⟨(R Z374 u24 24),Z5652,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1550 u86 86),(R Z6906 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u127 Z2847 127),Z4074⟩,⟨⟨(R u15 Z634 15),(R (R Z5829 u103 103) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7057,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z3153 127),(R Z4585 u100 100)⟩,⟨⟨(R u79 Z785 79),(R Z6203 u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u44 Z2250 44),(R Z7256 u82 82),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3357,(R (R Z4901 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5165 u103 103) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1361,(R Z6755 u82 82),Z1361,Z1361⟩,⟨(R u113 Z2572 113),Z7694,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3742⟩,⟨⟨(R u65 Z450 65),(R Z5705 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1647 88),Z6942,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2952 113),(R Z4158 u103 103)⟩,⟨⟨Z691,Z5979,Z691,Z691⟩,⟨(R Z2002 u40 40),Z7122,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3214,(R Z4684 u120 120)⟩,⟨⟨(R Z941 u20 20),Z6310,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2327,Z7353,Z2327,Z2327⟩,Z3460,(R Z4981 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5453,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1471,(R Z6825 u92 92),Z1471,Z1471⟩,⟨(R u113 Z2636 113),Z7765,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3832⟩,⟨⟨(R u90 Z502 90),(R Z5736 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u102 Z1757 102),(R Z6981 u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u90 Z3009 90),Z4428⟩,⟨⟨Z713,Z6042,Z713,Z713⟩,⟨(R u44 Z2139 44),(R Z7186 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u63 Z3238 63),(R (R Z4748 u72 72) u120 120)⟩,⟨⟨Z1064,Z6503,Z1064,Z1064⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7444,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3533,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5049,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),Z6663,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2525 113),Z7595,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3633⟩,⟨⟨(R u102 Z282 102),(R (R Z5609 u100 100) u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1516,(R Z6884 u82 82),Z1516,Z1516⟩,(R u113 Z2745 113),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R u44 Z581 44),(R (R Z5780 u100 100) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u44 Z1833 44),Z7034,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z3118 u108 108),(R Z4542 u120 120)⟩,⟨⟨(R u79 Z747 79),Z6155,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 Z2192 44),(R (R Z7237 u82 82) u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u127 (R u112 Z3293 112) 127),(R Z4857 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1268 90),(R Z6731 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2543 49),(R Z7657 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3680⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5661,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6914 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2882 u24 24) u40 40),(R Z4096 u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z5841 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1957 102),Z7097,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3166 127),(R Z4628 u103 103)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z6223 u82 82),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u44 Z2257 44),(R Z7282 u82 82),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3395,Z4908⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5175 u106 106) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1389 u92 92),Z6777,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2594,Z7703,Z2594,Z2594⟩,Z3763⟩,⟨⟨Z470,(R (R Z5710 u100 100) u106 106),Z470,Z470⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6959 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2958 113),Z4170⟩,⟨⟨Z696,Z5994,Z696,Z696⟩,⟨Z2105,Z7133,Z2105,Z2105⟩,Z3221,Z4704⟩,⟨⟨(R u84 Z951 84),Z6335,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2344 u111 111),Z7413,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3467,Z4990⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z5472 u100 100),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1482,Z6829,Z1482,Z1482⟩,⟨(R Z2671 u20 20),Z7774,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3854⟩,⟨⟨(R u15 Z519 15),(R Z5750 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1786,Z6988,Z1786,Z1786⟩,(R u127 Z3049 127),Z4464⟩,⟨⟨Z717,Z6067,Z717,Z717⟩,⟨Z2143,(R Z7193 u82 82),Z2143,Z2143⟩,(R u127 Z3248 127),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R Z1074 u86 86),Z6547,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2384,Z7452,Z2384,Z2384⟩,Z3572,(R Z5016 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5090,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),Z6703,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2529 113),Z7622,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3641⟩,⟨⟨(R u15 Z302 15),(R Z5616 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1530,Z6891,Z1530,Z1530⟩,(R u102 Z2787 102),(R Z4028 u72 72)⟩,⟨⟨(R Z612 u92 92),(R Z5788 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1892 u38 38),(R Z7040 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R Z3122 u92 92) u108 108),Z4550⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z6174 u82 82),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7245 u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 (R u112 Z3300 112) 127),(R (R Z4866 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5141 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1324 90),Z6738,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2547 49),(R Z7677 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3701⟩,⟨⟨(R u1 Z426 1),(R Z5670 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6920 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2912,Z4116⟩,⟨⟨(R u79 Z659 79),(R Z5852 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7108 u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3200,(R Z4652 u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6234,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z7291 u82 82),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,Z3417,(R Z4914 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5191 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1400,Z6784,Z1400,Z1400⟩,⟨(R u49 Z2610 49),Z7732,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3793⟩,⟨⟨(R Z484 u26 26),(R (R Z5725 u103 103) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6969,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2989 u26 26),Z4318⟩,⟨⟨Z704,Z6019,Z704,Z704⟩,⟨Z2121,Z7161,Z2121,Z2121⟩,Z3225,(R Z4733 u72 72)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6411,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2354,(R Z7428 u92 92),Z2354,Z2354⟩,Z3495,Z5000⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5491 u106 106) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1496,Z6838,Z1496,Z1496⟩,⟨(R (R Z2694 u100 100) u120 120),Z7842,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3874⟩,⟨⟨(R u79 Z544 79),(R (R Z5763 u100 100) u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1791,Z6992,Z1791,Z1791⟩,(R u127 Z3057 127),Z4490⟩,⟨⟨Z721,Z6090,Z721,Z721⟩,⟨(R u44 Z2147 44),(R Z7201 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3253 127),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R u22 Z1084 22),Z6563,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7484,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3587,(R (R Z5029 u103 103) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19154 ok19154)
