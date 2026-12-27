import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s33534 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227941) (lf 9002956945263654748180) (lf 90117)) (node (lf 57727112241189) (lf 1135020366734786638) (lf 8707908146763358076998) (lf 57727112241189)) (node (lf 15839346828) (lf 8855446054063609479208) (lf 15839346828) (lf 15839346828)) (node (lf 1117024664621449384) (lf 105015977410608) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476770955) (lf 3178845) (lf 9002956954059747770404) (lf 11476770955)) (node (lf 3288719377) (lf 927833887449874448) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610133) (lf 9150539936938691559502) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 107758515617860) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 138549404860483) (lf 8707908131370195288106) (lf 14429642899)) (node (lf 16711688375) (lf 954848888546885656) (lf 16711688375) (lf 16711688375)) (node (lf 136903762043093) (lf 765688908842614796) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712016089) (lf 1062977062656868447) (lf 16712016089) (lf 16712016089))) (node (node (lf 1826977) (lf 981874339434151964) (lf 945853783786258482) (lf 1826977)) (node (lf 614467) (lf 8264979100320919928860) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 860285396368900132) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 8707745985290935238668) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335443) (lf 3326259) (lf 7231889378995314442276) (lf 1335443)) (node (lf 3959775243) (lf 1008926174237950042) (lf 1098997064119582808) (lf 3959775243)) (node (lf 1071978770998018190) (lf 9150566940944269787182) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389501035) (lf 14966030384) (lf 8389501035) (lf 8389501035))) (node (node (lf 3154239499) (lf 3342691) (lf 972868784883105830) (lf 3154239499)) (node (lf 1466419) (lf 1116988373152940048) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 9298276019115222040654) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724918087124272316500) (lf 122608834805830) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537361555) (lf 113260637044752) (lf 1098981670956531760) (lf 10537361555)) (node (lf 138001260109995) (lf 927841584031383576) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 1044957718492545036) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 6936714439023520940044) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214797329) (lf 1080956277062172707) (lf 8707755018878469062716) (lf 2214797329)) (node (lf 127008023044231) (lf 9298086840443081441308) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 105014367060004) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 1098955282677727244) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1044925280483147812) (lf 13221601413)) (node (lf 7315218469) (lf 1135039058432458864) (lf 7315218469) (lf 7315218469)) (node (lf 102158438020456222141603906) (lf 8043735281518988918842) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 972875382422962226) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3228021) (lf 891806189405732906) (lf 3422724115)) (node (lf 2007219) (lf 1080969471201902608) (lf 2007219) (lf 2007219)) (node (lf 135804250415315) (lf 9150566962934502342742) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443547861) (lf 122610042732624) (lf 16443547861) (lf 16443547861))) (node (node (lf 85835946946058649289785356) (lf 107214061027352) (lf 111056043720752) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 1135020364117164056) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556701) (lf 1004400583371014164) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 7231889365801174908940) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368227) (lf 1135014320695902262) (lf 7969885260326791331908) (lf 1368227)) (node (lf 5973352517) (lf 7600842277067709333544) (lf 5973352517) (lf 5973352517)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 765693306687799316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677860871) (lf 3195219) (lf 7969876235535350530084) (lf 1677860871)) (node (lf 1433647) (lf 783712100156669968) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8043735284817523802176) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184944) (lf 122608163717180) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10182981046451145187346) (lf 3441021) (lf 7305793452179133595690) (lf 10182981046451145187346)) (node (lf 1098981675118133396) (lf 1008923970718318608) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 66526963769431) (lf 105013293342740) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 118760074346584) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 846764701413228684) (lf 131954482479128) (lf 118753430536240) (lf 846764701413228684)) (node (lf 516143) (lf 1117015860944044056) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 105013293318164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056863) (lf 1044912086343614476) (lf 1056863) (lf 1056863))) (node (node (lf 56628540203047) (lf 963875884313002048) (lf 1098986069003305028) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 9150449844055423057960) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642281) (lf 891817740988891178) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 7453331363877431509012) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1098959680724238356) (lf 1106053)) (node (lf 3288670245) (lf 1008922875703066708) (lf 1044950569250865232) (lf 3288670245)) (node (lf 44535523139655) (lf 9298275998224501112872) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 122608700391472) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3318163) (lf 9002983975657512042532) (lf 13624500363)) (node (lf 35737416622097) (lf 1008898681950502928) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 8855401038958056620110) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1062957277017636932) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 107212852920336) (lf 97861903990832) (lf 963870385950048390)) (node (lf 16711688361) (lf 1134992876326060056) (lf 16711688361) (lf 16711688361)) (node (lf 123159866687700) (lf 860290892316508172) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615723) (lf 1099005867393450088) (lf 8389615723) (lf 8389615723))) (node (node (lf 1826971) (lf 1080953531236483100) (lf 1062947375842721842) (lf 1826971)) (node (lf 1663171) (lf 7600923335263932383260) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 882795693293994020) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 972854491232206860) (lf 1958111) (lf 1958111)))) (node (node (node (lf 106501) (lf 3359035) (lf 765702102780821540) (lf 106501)) (node (lf 129205167055019) (lf 1117012562409111587) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 8855301946572114755638) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091627) (lf 129757338239024) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3260781) (lf 7231970444888118886438) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 981884780365135888) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 9298122900026426048596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 1099000917913403462) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627475) (lf 119859854393360) (lf 972885277557686320) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 927847081589604376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868826) (lf 1062972117002059788) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072701) (lf 7969732107153134878732) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 1134999476013858856) (lf 945859281344397372) (lf 6509830161)) (node (lf 1035945575395639430) (lf 9150539909450900865052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1044957720103157796) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 738671705970737172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 882795696851353733) (lf 3342661) (lf 7231970443788607258660) (lf 882795696851353733)) (node (lf 4094042149) (lf 92361661284368) (lf 4094042149) (lf 4094042149)) (node (lf 102158438020456222074355730) (lf 8265105217603160948794) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 3252619) (lf 972870983906361386) (lf 10403094675)) (node (lf 16443138213) (lf 963883575726948368) (lf 16443138213) (lf 16443138213)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 134155384815696) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663780156267462668) (lf 105564055535640) (lf 1062960569982206000) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1080980466318344216) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 882786897200971796) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 765688908641288204) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2751766533) (lf 963872585778118714) (lf 972885277557784644) (lf 2751766533)) (node (lf 729157) (lf 9150368779262130241576) (lf 729157) (lf 729157)) (node (lf 15638257863) (lf 1004421475300212774) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 882786895388868628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204805) (lf 3342675) (lf 891802891542118436) (lf 204805)) (node (lf 91277957943850287122137102) (lf 927827290380009488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972369429) (lf 8265105220901695832128) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347177) (lf 1062972120223285308) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312403) (lf 3383707) (lf 891806190077001770) (lf 10537312403)) (node (lf 65424633258007) (lf 1008926169741606928) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882073) (lf 107764958093380) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710259417176) (lf 1044957723592818776) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 270351) (lf 138551552344088) (lf 127550328897584) (lf 270351)) (node (lf 1564847) (lf 1135043453861691416) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 1044916484390510612) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007711) (lf 7231970430594467725324) (lf 1007711) (lf 1007711))) (node (node (lf 96218610196615) (lf 1080971125838446656) (lf 7969903275824812474438) (lf 96218610196615)) (node (lf 13893197963) (lf 8265069178910537269288) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 972882534281707562) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 8560136008302017871892) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7231871364596804927524) (lf 1597573)) (node (lf 11342766245) (lf 1135023665269669972) (lf 1062968266563715152) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 8264979110216524578862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 6375997488) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263557) (lf 3473761) (lf 9003056033251550101540) (lf 1946263557)) (node (lf 3288670225) (lf 819750793317302288) (lf 3288670225) (lf 3288670225)) (node (lf 119311307530389) (lf 8855419053356566134862) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1098986069003329604) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 95668450738192) (lf 882808885621522480) (lf 1269787)) (node (lf 32439015923739) (lf 963862685005709336) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007636) (lf 1004413776973873164) (lf 136354476007636) (lf 136354476007636)) (node (lf 8255266875) (lf 666609713886167052) (lf 8255266875) (lf 8255266875))) (node (node (lf 1564815) (lf 1135014318951071772) (lf 8707908135768241799218) (lf 1564815)) (node (lf 15369674949) (lf 9150449837458353291292) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 909832139095752740) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 1098955282677628940) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 846766893926055972) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1135026965952036954) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096337) (lf 8855446061760190873654) (lf 7584096337) (lf 7584096337)) (node (lf 16175177957) (lf 882810542271004722) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706439) (lf 3375473) (lf 9002857875967457067046) (lf 13892706439)) (node (lf 12550824083) (lf 927843783054671888) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254343) (lf 9298140914424935563348) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 122609103241290) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698373275) (lf 131954482479120) (lf 1098986069003108400) (lf 14698373275)) (node (lf 35738222026781) (lf 1116998268757737496) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 860277698713649172) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 9002749775282748817420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15101075617) (lf 981891932828155950) (lf 945859282015502396) (lf 15101075617)) (node (lf 7047012421) (lf 9298122869240100470812) (lf 7047012421) (lf 7047012421)) (node (lf 15906676933) (lf 1098968476817285156) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 7748371182666264117268) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 7748479277853414228004) (lf 2617368583)) (node (lf 7315365937) (lf 113254932348944) (lf 7315365937) (lf 7315365937)) (node (lf 133605361361107) (lf 9298167921729048674362) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 882808887433527356) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3449251) (lf 1098971775351783466) (lf 14161240211)) (node (lf 2007229) (lf 1117005965339246608) (lf 2007229) (lf 2007229)) (node (lf 9076798002144061472918) (lf 9298167939321234718810) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 115455097012306) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186381) (lf 116561319460888) (lf 6174670896) (lf 103914386186381)) (node (lf 16980123837) (lf 1008923970718318616) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 1004413777510744084) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 801717702841729036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15369314469) (lf 1008908582051905594) (lf 1098986069003206724) (lf 15369314469)) (node (lf 860241) (lf 7084387486198430908456) (lf 860241) (lf 860241)) (node (lf 16577781959) (lf 1062972118746890278) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 945837291111579668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 335897) (lf 3408215) (lf 9002902910864219226148) (lf 335897)) (node (lf 131403384971407) (lf 1008892084880637968) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 9298167925027583557696) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663541484) (lf 1004413780731969604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670533) (lf 3506559) (lf 972870983906623530) (lf 117108525670533)) (node (lf 12282388647) (lf 1080987063388209168) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 127558314950719) (lf 8120901717) (lf 8120901717)) (node (lf 16712130777) (lf 1098997064119607384) (lf 16712130777) (lf 16712130777))) (node (node (lf 778267) (lf 837759151358033948) (lf 1099005860212703280) (lf 778267)) (node (lf 96718788228421268288176160) (lf 8855193845887406506012) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106994141370981130044981282) (lf 1098959680724262932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 7969840193544191967244) (lf 2105595) (lf 2105595))) (node (node (lf 6715398561535624495238) (lf 963883580894396494) (lf 1062958370958999622) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 8265096200508301541416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388457) (lf 1044928579018416170) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 7748515297854340235284) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 8707610890496253411364) (lf 1597575)) (node (lf 127554691580068) (lf 1080981569252753494) (lf 1062977062656868432) (lf 127554691580068)) (node (lf 131405532684431) (lf 9298023799943902789678) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 118760074313776) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771370446980) (lf 3162467) (lf 801731996492890150) (lf 85771370446980)) (node (lf 7583703057) (lf 963865983540641808) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 9150593980134220103758) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867109) (lf 1004418178912763974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959644179) (lf 102265520603152) (lf 972880879511109680) (lf 3959644179)) (node (lf 103916399648939) (lf 1134999473395925016) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 1004418175020449804) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 666609716838957068) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830105) (lf 963862690173468712) (lf 8560172059089269456956) (lf 2214830105)) (node (lf 1630279) (lf 8043708243428550230044) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 945860936114782244) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 8560262104693537964044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 90165322580004) (lf 4630683653)) (node (lf 3288686605) (lf 1117015865977405536) (lf 3288686605) (lf 3288686605)) (node (lf 12396716473473078771728) (lf 8855301948771138011194) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 105015306485810) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 3482023) (lf 9002983976757023670310) (lf 5435957261)) (node (lf 8929061901273685835922) (lf 954868679756480528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103366625961301253300994070) (lf 9150666041026793046100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114389) (lf 1098989367538212938) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 107212852920344) (lf 108857825738800) (lf 33537050976269)) (node (lf 68723570860061) (lf 981897974504865816) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 105013292957716) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 8707610877302113878028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 981891933365026870) (lf 8707908141265799938108) (lf 319523)) (node (lf 663623) (lf 9298167905236374257692) (lf 663623) (lf 663623)) (node (lf 15369543845) (lf 122606686961702) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 9002749779680795328532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 8707709969688055742500) (lf 11208417415)) (node (lf 7315169293) (lf 131948911722512) (lf 7315169293) (lf 7315169293)) (node (lf 8043744303020015894674) (lf 8265069192104676802624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695729) (lf 122608163618876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944596496403) (lf 3187075) (lf 7969840210036866383914) (lf 15944596496403)) (node (lf 12684927125) (lf 1080980466318344208) (lf 12684927125) (lf 12684927125)) (node (lf 5973401685) (lf 9150666047623862812768) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 1062972121699680338) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 119859854393368) (lf 115454895603760) (lf 103914386137229)) (node (lf 1564735) (lf 1080983764853276696) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 945837291984273428) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256956) (lf 76971183046668) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 56628003282983) (lf 1116999922454822970) (lf 8560262135479863541828) (lf 56628003282983)) (node (lf 58829979639883) (lf 7822284270745919422504) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 860285396771553322) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 1062930883168043028) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033287691) (lf 3359067) (lf 1044925280483409956) (lf 5033287691)) (node (lf 1071961176664227982) (lf 783718697226534928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 7896161339924160348238) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679251) (lf 1004418178778546244) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 92369916026920) (lf 972870984175124522) (lf 3691192343)) (node (lf 1581239) (lf 1135039055815114768) (lf 1581239) (lf 1581239)) (node (lf 6510288921) (lf 1004392886252634124) (lf 6510288921) (lf 6510288921)) (node (lf 16712114393) (lf 129757338239068) (lf 16712114393) (lf 16712114393))) (node (node (lf 1319067) (lf 927848736091652124) (lf 8560136024794692288562) (lf 1319067)) (node (lf 17248559265) (lf 8855220867485170778140) (lf 17248559265) (lf 17248559265)) (node (lf 1876163) (lf 860280998322323492) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 8486322024707295297670) (lf 1008919577168183374) (lf 972886377337913414) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 8265105207707556298792) (lf 15906414733) (lf 15906414733)) (node (lf 9150666052579048063144) (lf 1098983323848310826) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490079) (lf 891794095449096212) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 972858889547218964) (lf 155653)) (node (lf 3288670247) (lf 1135020368882270286) (lf 9003056051943247773766) (lf 3288670247)) (node (lf 129755929673868) (lf 9150593959243499175976) (lf 129755929673868) (lf 129755929673868)) (node (lf 1925227) (lf 122608163455024) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3244381) (lf 972867685640241188) (lf 13624254603)) (node (lf 7583703087) (lf 954855485616750608) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 9298113889528636407886) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 122608700588100) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 10938941456) (lf 9003056036550084984874) (lf 12282159239)) (node (lf 1581225) (lf 963856087935844376) (lf 1581225) (lf 1581225)) (node (lf 136904298930391) (lf 1004396184787566604) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360920) (lf 1062977070374420584) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269911) (lf 981891931620196380) (lf 972875381953134642) (lf 1269911)) (node (lf 680003) (lf 8855274910680699322396) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1004400584444756004) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 891789698207891468) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3359031) (lf 7305676355290286866468) (lf 1597587)) (node (lf 7181131819) (lf 1008926176385433690) (lf 9003074076237361938520) (lf 7181131819)) (node (lf 8781650092016033906830) (lf 9298167915131978907694) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 127556167467056) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723147) (lf 3211625) (lf 1044926379994775590) (lf 5301723147)) (node (lf 32439284424723) (lf 1135002771930857488) (lf 32439284424723) (lf 32439284424723)) (node (lf 972894631594852500) (lf 8043744303011894837332) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 1044943972181205062) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361547) (lf 116559171977232) (lf 891820483057057840) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 981884780365135896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 1062926485121654796) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 7231862344203410636812) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346521) (lf 1080956280485314600) (lf 9002902924058358759484) (lf 4362346521)) (node (lf 1035945575865442498) (lf 8043735265026314502172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 122606553104420) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 8707908114877520871436) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1062939679261065252) (lf 11074183301)) (node (lf 4093992973) (lf 1135043456478969976) (lf 4093992973) (lf 4093992973)) (node (lf 102157552558725185994768402) (lf 8265096210403906191418) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 1004421476105519154) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3277173) (lf 909820588183650346) (lf 5570207763)) (node (lf 12685041813) (lf 1116998268757737488) (lf 12685041813) (lf 12685041813)) (node (lf 119311441748119) (lf 9298140915524447191126) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513108) (lf 14966030416) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127537679366701088780) (lf 107214597963800) (lf 972888576092618800) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 963886874261880856) (lf 12953559227) (lf 12953559227)) (node (lf 12839492374438441861204) (lf 846758098034458644) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245757) (lf 7305676342096147333132) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1400995) (lf 864793393975787578) (lf 8560181070686570725444) (lf 1400995)) (node (lf 7047094341) (lf 7822203205952626606120) (lf 7047094341) (lf 7047094341)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 8560054943508725055508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751602695) (lf 3227987) (lf 8560172045895129923620) (lf 2751602695)) (node (lf 26941189349415) (lf 819740897712504848) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133264076883) (lf 8265096213702441074752) (lf 51133264076883) (lf 51133264076883)) (node (lf 111225898279995991998988336) (lf 1044938474623066172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10182981044251920580612) (lf 3506557) (lf 882798990822244394) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1080981565829988368) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 105014769737770) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872528070710259515496) (lf 118753631895640) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 846763051944411276) (lf 136350381572120) (lf 1044953867785797680) (lf 846763051944411276)) (node (lf 1581247) (lf 1135030259721961496) (lf 1581247) (lf 1581247)) (node (lf 106390194929471083827036192) (lf 81370236551188) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056831) (lf 1062926485121531916) (lf 1056831) (lf 1056831))) (node (node (lf 88859811084653856798556166) (lf 981890282822516800) (lf 8707908145663846449220) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 9298023796645367906344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161833) (lf 1004411579963850794) (lf 7584161833) (lf 7584161833)) (node (lf 3424537) (lf 846758099175309332) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 6272640672762163413028) (lf 1138821)) (node (lf 57727649128485) (lf 1008922877850550356) (lf 1062964968028782672) (lf 57727649128485)) (node (lf 61028331806791) (lf 7822239238048180518958) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 122608834625584) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 1062939679261425700) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 1080956277062172688) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 9150548944137946316878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1062957271447494724) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910037) (lf 92361661374480) (lf 972875381952888880) (lf 1677910037)) (node (lf 136352328237224) (lf 783718697226534936) (lf 136352328237224) (lf 136352328237224)) (node (lf 1117015867454570708) (lf 882810539720867852) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8389615707) (lf 1099008059235991647) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237135) (lf 1116982328255512604) (lf 7969939293626715226162) (lf 1237135)) (node (lf 1728707) (lf 7822284264148849655836) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1004410480049553444) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 76971988615180) (lf 1958079) (lf 1958079)))) (node (node (node (lf 172037) (lf 3391803) (lf 8560054952304818077732) (lf 172037)) (node (lf 837765199679471754) (lf 1117012562409111619) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 9298023804341949300790) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 134153237332016) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 3309933) (lf 7305757421183091310630) (lf 11745222795)) (node (lf 12550856883) (lf 1008906378532012048) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070629994644) (lf 8265123246295321624660) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664576213) (lf 122609103142986) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698111123) (lf 123156241842192) (lf 107758314094640) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 981890277923356696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331803290) (lf 1098983321835044876) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084829) (lf 738667310877016076) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6510092321) (lf 864786796906020910) (lf 103360267681852) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 9298113862040845713436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 1062954526426628132) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 6936714443421567451156) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3457353) (lf 7305757420083579682852) (lf 1105927)) (node (lf 3288637453) (lf 95660598820880) (lf 3288637453) (lf 3288637453)) (node (lf 120410953392339) (lf 8265123232001670463546) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 1062972119552196658) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3375481) (lf 93464662769706) (lf 12013707411)) (node (lf 16443138197) (lf 981897974504865808) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002144061571270) (lf 9298239994716249522262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 972892981051457618) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 107215269134360) (lf 1098989367538040880) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 1117009263874179096) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 8560054939110678544396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6778331173) (lf 963877535123947578) (lf 107758314192964) (lf 6778331173)) (node (lf 860229) (lf 9297942731852075089960) (lf 860229) (lf 860229)) (node (lf 15638257831) (lf 122606687322150) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 891794094777827348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2751668241) (lf 3391829) (lf 7969885242734605287460) (lf 2751668241)) (node (lf 91277957943849737030778894) (lf 954848888546885648) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 8265123235300205346880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 891820484734795844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108525670547) (lf 3408255) (lf 891806190882308138) (lf 117108525670547)) (node (lf 65424633159703) (lf 1080983764853276688) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 122609103093823) (lf 6510288981) (lf 6510288981)) (node (lf 13872528070710125199448) (lf 1062968272133914712) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 778273) (lf 756694358065217564) (lf 129749620588592) (lf 778273)) (node (lf 1581121) (lf 6420223628153316507676) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 1044957719029415956) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 974943) (lf 7305757406889440149516) (lf 974943) (lf 974943))) (node (node (lf 127005338443943) (lf 1116998271643877440) (lf 945864778902536262) (lf 127005338443943)) (node (lf 15772377291) (lf 8855364989270316662824) (lf 15772377291) (lf 15772377291)) (node (lf 132506789404841) (lf 972870984376451114) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440925) (lf 8707709960891962720276) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 747687703466000420) (lf 1138823)) (node (lf 128104447402149) (lf 981902379597906006) (lf 1098997064119550032) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 14965932080) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 9003074047650059616292) (lf 9887580933094851559428)) (node (lf 7583703081) (lf 864786790262095888) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319301) (lf 9150566958536455831630) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 1099000917779185732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 107214061027344) (lf 909830483788398640) (lf 1946378259)) (node (lf 67623924949035) (lf 1008898681950502936) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 76972189941772) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 666609716033650700) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826959) (lf 819747502097350696) (lf 7305793462074738245692) (lf 1826959)) (node (lf 14295801989) (lf 9298023790048298139676) (lf 14295801989) (lf 14295801989)) (node (lf 7315726437) (lf 1004413778584485924) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 945832893736435724) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 882795691481890852) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 1080987066810892384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 7600923351756606799930) (lf 6510223377) (lf 6510223377)) (node (lf 16980517101) (lf 1004410480989077554) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 3408241) (lf 9002902911963730853926) (lf 13892968591)) (node (lf 16308986035) (lf 981886979388424208) (lf 16308986035) (lf 16308986035)) (node (lf 48934106488855) (lf 8855446078252865290324) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 1044946171204460618) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8043618171440365453450) (lf 136350381572112) (lf 108857020432432) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1135012667535654936) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 1004392886789505044) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 6272640659568023879692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 123158188531868) (lf 837769597188259894) (lf 8707809062073997606972) (lf 123158188531868)) (node (lf 581701) (lf 8265123215508996046876) (lf 581701) (lf 581701)) (node (lf 15906676901) (lf 1099000915631702052) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 7969732111551181389844) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 7969840206738331500580) (lf 4765048839)) (node (lf 7315267597) (lf 116553869885456) (lf 7315267597) (lf 7315267597)) (node (lf 133605361377491) (lf 7822347334334842257472) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 1004410481660166204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3473785) (lf 8707664936990316838954) (lf 14161436819)) (node (lf 1351829) (lf 1135020364117164048) (lf 1351829) (lf 1351829)) (node (lf 9076798001593970114710) (lf 9150666044325327929434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 122609640112210) (lf 16577880279) (lf 16577880279))) (node (node (lf 88521223348365) (lf 117658683621400) (lf 127550328799280) (lf 88521223348365)) (node (lf 139101174472861) (lf 1117010363385823256) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 105013293219860) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975676) (lf 846753699786522636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1026913085091496068) (lf 1080966176089964602) (lf 7969939303522319876164) (lf 1026913085091496068)) (node (lf 860249) (lf 7822257249148155150376) (lf 860249) (lf 860249)) (node (lf 16577781927) (lf 1099000915765919782) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 972858889278455828) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3424599) (lf 945846087204864036) (lf 2885787659)) (node (lf 855780147877691534) (lf 1080949679992307728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 9150666030031676768320) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541480) (lf 122608700489796) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295474325) (lf 3539327) (lf 93464663031850) (lf 14295474325)) (node (lf 12282290327) (lf 1117015860944044048) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 860268902083624972) (lf 5973385241) (lf 5973385241)) (node (lf 17249018101) (lf 1099000919121363032) (lf 17249018101) (lf 17249018101))) (node (node (lf 188431) (lf 878304192388087836) (lf 1099008059235991600) (lf 188431)) (node (lf 11806492703664705503264) (lf 9297915703657241051164) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892581) (lf 1099000914557960212) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 846753701934104588) (lf 2105591) (lf 2105591))) (node (node (lf 8486322024707362447522) (lf 963883583041880142) (lf 1098987168514834502) (lf 8486322024707362447522)) (node (lf 15906463941) (lf 8855392010868080934952) (lf 15906463941) (lf 15906463941)) (node (lf 136904835899561) (lf 1044957720505810986) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 7969876226739257507860) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 765702099828031524) (lf 1204363)) (node (lf 1400875) (lf 1117010366271782998) (lf 1099005860212703312) (lf 1400875)) (node (lf 1071978770998051014) (lf 8265069182209072152622) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15772246187) (lf 122610042732592) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3228003) (lf 846767993437683750) (lf 1171471)) (node (lf 62126769446953) (lf 981880382318559248) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 9298167932724164952142) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 972886377539240006) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959644171) (lf 102259078152208) (lf 103360267518000) (lf 3959644171)) (node (lf 103916399583387) (lf 864786790262095896) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 972882532268441612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 8707529812508821061644) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830097) (lf 981877088682983464) (lf 8707746011679214305340) (lf 2214830097)) (node (lf 5839118407) (lf 8265069172313467502620) (lf 5839118407) (lf 5839118407)) (node (lf 7852630117) (lf 1004418176631062564) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 8707836057283482812428) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 945846087204601892) (lf 4630814725)) (node (lf 7315267627) (lf 1135030262339436640) (lf 7315267627) (lf 7315267627)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 945860937054306354) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 3506545) (lf 801734195516145706) (lf 5436219409)) (node (lf 1548467) (lf 963875879145439248) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151126) (lf 9298239993616737894484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1099000918181838922) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51129237020685) (lf 92369915805720) (lf 1044943972181000240) (lf 51129237020685)) (node (lf 4362575901) (lf 1008919572671741976) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057749) (lf 81370236190740) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 765688905688498188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 352291) (lf 1008906383028650038) (lf 9003056046445689634876) (lf 352291)) (node (lf 7047159879) (lf 6715398561528040243240) (lf 7047159879) (lf 7047159879)) (node (lf 9003074085041038983332) (lf 1004400584578973734) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 747678905225494548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 9002857874867945439268) (lf 13355901063)) (node (lf 7315365901) (lf 136347495104528) (lf 7315365901) (lf 7315365901)) (node (lf 8929188018558074372242) (lf 8855365002464456196160) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 1004418178241675324) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 3219847) (lf 846770194608521258) (lf 46731190542357)) (node (lf 16443220133) (lf 1117009263874179088) (lf 16443220133) (lf 16443220133)) (node (lf 66526426882133) (lf 9298240000213807661152) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 1098993770618060882) (lf 16577650871) (lf 16577650871))) (node (node (lf 6936696433977169445004) (lf 123156241842200) (lf 1044950569250865200) (lf 6936696433977169445004)) (node (lf 532543) (lf 1117012562409111576) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1004418175557320724) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 945832893065068556) (lf 1056891) (lf 1056891))) (node (node (lf 30239321546759) (lf 1135009371618508858) (lf 8707836088069808390212) (lf 30239321546759)) (node (lf 12175328519692063694914) (lf 7896071247040891846696) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121032807) (lf 860290894329774122) (lf 8121032807) (lf 8121032807)) (node (lf 3277077) (lf 1098959680723877908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3440987) (lf 1062939679261327396) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 819747494782369808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 8043735292514105196622) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679219) (lf 972885278027612228) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838675991) (lf 102265520676922) (lf 8707836073776157229098) (lf 5838675991)) (node (lf 1499305) (lf 1135043453861691408) (lf 1499305) (lf 1499305)) (node (lf 66526963769369) (lf 860278797688422412) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956185305) (lf 134153237332060) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1319063) (lf 954852741669879836) (lf 882803388868755506) (lf 1319063)) (node (lf 1153027620231151776) (lf 7084387479601361141788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 1004396186398179364) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 882782498147827724) (lf 2056439) (lf 2056439))) (node (node (lf 1384489) (lf 1008919579315667022) (lf 8560262136579375169606) (lf 1384489)) (node (lf 15839346884) (lf 9150548923247225389096) (lf 15839346884) (lf 15839346884)) (node (lf 1080992019110461608) (lf 1099000916034355242) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522847) (lf 1062930883168305172) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 8707836061681529323540) (lf 155659)) (node (lf 57727649128487) (lf 963886881576763476) (lf 9003074066341757288518) (lf 57727649128487)) (node (lf 15839297676) (lf 9150666016837537234984) (lf 15839297676) (lf 15839297676)) (node (lf 7315742795) (lf 107764957872176) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3277149) (lf 8560262117887677497380) (lf 11476787339)) (node (lf 35737416622121) (lf 963862685005709328) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 8043744299713359953998) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 1044942872669577284) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 13086425104) (lf 9003074050948594499626) (lf 14429642887)) (node (lf 2040001) (lf 981870486713761816) (lf 2040001) (lf 2040001)) (node (lf 136904298930389) (lf 105012756086796) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056315) (lf 1099005865245966440) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 1008895937198424092) (lf 97862709542962) (lf 1269903)) (node (lf 1614019) (lf 9150422815860589019164) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 860290893927120932) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 8560181039900245147660) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 765702101975515172) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 1080983768276009050) (lf 1062977062656868444) (lf 32438747488267)) (node (lf 6510223439) (lf 9298239972726016966702) (lf 6510223439) (lf 6510223439)) (node (lf 8389501029) (lf 129755190755376) (lf 8389501029) (lf 8389501029))) (node (node (lf 3154239495) (lf 3178861) (lf 1062940778772693030) (lf 3154239495)) (node (lf 63225878470707) (lf 837769590141796368) (lf 63225878470707) (lf 63225878470707)) (node (lf 1098997070630109332) (lf 8265105231896812109908) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250566740) (lf 1062972120894373958) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550643867) (lf 117658683621392) (lf 107757508788272) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 864793387331960856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868874) (lf 1062954524816015372) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846119099) (lf 7305649320498383061004) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830169) (lf 1080956277062393896) (lf 909830484191166524) (lf 6509830169)) (node (lf 963883583311200390) (lf 8265096193911231774748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778560549) (lf 1044940127917113380) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 9003074034455920082956) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 1098968476816900132) (lf 13221666949)) (node (lf 7315365931) (lf 1135043458626453624) (lf 7315365931) (lf 7315365931)) (node (lf 102158438002440724053245970) (lf 9298113878533520130106) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 122607492628530) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3309941) (lf 93463857463338) (lf 5570453523)) (node (lf 16443220147) (lf 1135012667535654928) (lf 16443220147) (lf 16443220147)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 127558314950736) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 102265520603160) (lf 111056849027120) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 981901273039798296) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839366271999406669852) (lf 1004406080929234964) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180221) (lf 765688907835981836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1466531) (lf 927843788759089210) (lf 8707755023276515573828) (lf 1466531)) (node (lf 663621) (lf 8264925063722461151272) (lf 663621) (lf 663621)) (node (lf 16040927463) (lf 122606687223846) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8707628896098669903892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751668231) (lf 3277139) (lf 8707745998485074772004) (lf 2751668231)) (node (lf 91276186993368266130636814) (lf 837755296490422288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972369477) (lf 8855392024062220468288) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279995991730552880) (lf 1044957721713770556) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10182981046450943836164) (lf 3539325) (lf 8560172049193664806954) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 1117010363385823248) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 12818571312) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259515480) (lf 122610042765400) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 846764701413179532) (lf 136352529055768) (lf 1062968266563715120) (lf 846764701413179532)) (node (lf 1564859) (lf 1117024657037197336) (lf 1564859) (lf 1564859)) (node (lf 140752589668568) (lf 122605479362580) (lf 140752589668568) (lf 140752589668568)) (node (lf 1007735) (lf 1098955282677366796) (lf 1007735) (lf 1007735))) (node (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 9003056050843736145988) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 7822347321140702724136) (lf 14698537163) (lf 14698537163)) (node (lf 8121032745) (lf 105014769614890) (lf 8121032745) (lf 8121032745)) (node (lf 3490073) (lf 7748479269057321205780) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 747687701318516772) (lf 1204357)) (node (lf 7046766629) (lf 1080980469741125716) (lf 118753430536272) (lf 7046766629)) (node (lf 61028197556295) (lf 8264961095818015064110) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 111057050353712) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3408225) (lf 1098968476817260580) (lf 1155085)) (node (lf 62125695688721) (lf 1116985074618007568) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 9298122896727891165262) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315731) (lf 1062972120760156228) (lf 16846315731) (lf 16846315731))) (node (node (lf 5972893717) (lf 92369915805712) (lf 1044932977064558640) (lf 5972893717)) (node (lf 1531963) (lf 864783491727163416) (lf 1531963) (lf 1531963)) (node (lf 136354006221012) (lf 1004410478438940684) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615675) (lf 1099008066416705644) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564823) (lf 1116999920441557020) (lf 8560235103986494619698) (lf 1564823)) (node (lf 1613893) (lf 8265006121918684200988) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 891817740586237988) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 1044912086343876620) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 303109) (lf 3473723) (lf 8707628904894762926116) (lf 303109)) (node (lf 1053944579064422562) (lf 1117012567442522202) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412305) (lf 8265123229802647207990) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484331) (lf 134155384815664) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706443) (lf 3342701) (lf 846767994779959334) (lf 13892706443)) (node (lf 12282388627) (lf 1080963973643681808) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8855419056655101018196) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 972888576562495562) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 123158389325840) (lf 1044942872669356080) (lf 12550627467)) (node (lf 1548349) (lf 1008911876090232856) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1098955282677751820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 8560027917512914272268) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12953329821) (lf 878307492130979886) (lf 1044938474622943292) (lf 12953329821)) (node (lf 5436399685) (lf 8043744272225569259548) (lf 5436399685) (lf 5436399685)) (node (lf 15638241445) (lf 1062972118612672548) (lf 15638241445) (lf 15638241445)) (node (lf 17249018097) (lf 7231862348601457147924) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 319495) (lf 3162443) (lf 7453331372673524531236) (lf 319495)) (node (lf 7315267621) (lf 100059182202896) (lf 7315267621) (lf 7315267621)) (node (lf 133605092925651) (lf 9150566947541339553850) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 1098983324385181746) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3408249) (lf 1044928579018031146) (lf 14161191059)) (node (lf 1548453) (lf 1008919572671741968) (lf 1548453) (lf 1548453)) (node (lf 8191327264458147414166) (lf 8855446081551400173658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 972892974609006674) (lf 16712130803) (lf 16712130803))) (node (node (lf 86322065875085) (lf 113260637044760) (lf 115454224498736) (lf 86322065875085)) (node (lf 139100906021021) (lf 1135023662652096536) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 891794096455729172) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 8707628891700623392780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348921001831055364) (lf 981886984287633466) (lf 1044942872669454404) (lf 10773348921001831055364)) (node (lf 7047159889) (lf 8264961092519480180776) (lf 7047159889) (lf 7047159889)) (node (lf 16040911047) (lf 1044957720237375526) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 909808493555744788) (lf 3375377) (lf 3375377)))) (node (node (node (lf 204817) (lf 3424597) (lf 8560181053094384680996) (lf 204817)) (node (lf 96218744414351) (lf 963856087935844368) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 9298140903429819285568) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837160) (lf 1004411581708681284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408787) (lf 3441023) (lf 8560181056392919564330) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 1117012562409111568) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 115461539487826) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456473) (lf 1062972122102333528) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221207) (lf 878297595318222876) (lf 134148203970608) (lf 221207)) (node (lf 11806208975238779502624) (lf 7084306414808068325404) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 876645) (lf 1062972117538930708) (lf 876645) (lf 876645)) (node (lf 909407) (lf 7453331359479384997900) (lf 909407) (lf 909407))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 972886377069412422) (lf 100617059360903)) (node (lf 14698504331) (lf 7896161319033439420456) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915945) (lf 105014769713194) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473693) (lf 7305793440084505690132) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 7969741127546529169444) (lf 1204359)) (node (lf 15637749927) (lf 1008923975214694486) (lf 129749620588624) (lf 15637749927)) (node (lf 131405532717255) (lf 8855301942174068244526) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 115461539381296) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246859) (lf 3514795) (lf 765703199339659302) (lf 10537246859)) (node (lf 4362477585) (lf 927837185984806928) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 9298140911126400680014) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 100066497314832) (lf 103359462211632) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 1080956277062172696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 122604942393356) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 7748299120674179547148) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627507527822) (lf 837761900606865448) (lf 882808886426894396) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 7822347314543632957468) (lf 15369543813) (lf 15369543813)) (node (lf 7852597349) (lf 105014366961700) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 9002956940865608237068) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 891802890870849572) (lf 4630618117)) (node (lf 3288686629) (lf 1080987068958376032) (lf 3288686629) (lf 3288686629)) (node (lf 7583965201) (lf 7822284280641524072506) (lf 7583965201) (lf 7583965201)) (node (lf 16980484325) (lf 891817741525762098) (lf 16980484325) (lf 16980484325))) (node (node (lf 927837190347636870) (lf 3441009) (lf 1044926379995037734) (lf 927837190347636870)) (node (lf 16308920467) (lf 1135009369000722448) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 9150593983432754987092) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582645) (lf 1044957722653294666) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 138549404860432) (lf 945864778902454320) (lf 1286173)) (node (lf 4094124061) (lf 954876376337989656) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605909) (lf 860280997248581652) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 747674507178983436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 864791194952532022) (lf 8707836083671761879100) (lf 1335331)) (node (lf 5973352519) (lf 9298140883638609985564) (lf 5973352519) (lf 5973352519)) (node (lf 16443547845) (lf 860280998456541222) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 738671708923527188) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 846766896073637924) (lf 11208351879)) (node (lf 4093943821) (lf 119852807421968) (lf 4093943821) (lf 4093943821)) (node (lf 120410953375891) (lf 7896134310629814681664) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 1004411581171810364) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7231970447087142141994) (lf 7748434236364146507923)) (node (lf 2007205) (lf 981901273039798288) (lf 2007205) (lf 2007205)) (node (lf 1777753) (lf 9298239996915272777818) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 1044950569250971730) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638229) (lf 117660831105048) (lf 129749620490288) (lf 103914654638229)) (node (lf 16980091037) (lf 1135024762163740696) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 122605479264276) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910140) (lf 891789696731316236) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1368103) (lf 1080971125435793466) (lf 9002956971651933814852) (lf 1368103)) (node (lf 12101532535098593296452) (lf 8855274917277769089064) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15503777959) (lf 105014769352746) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 81370034864148) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033271307) (lf 3490135) (lf 972867685371740196) (lf 5033271307)) (node (lf 1071961176664260774) (lf 1116978477548142608) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 9298239982621621616704) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663525096) (lf 945863686705791044) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14295408773) (lf 10939293712) (lf 1044928579018293290) (lf 14295408773)) (node (lf 16577388711) (lf 1135030259721961488) (lf 16577388711) (lf 16577388711)) (node (lf 66526426865689) (lf 1004384090159480844) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641238745) (lf 127550328922204) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 778263) (lf 864780749122306076) (lf 7231970451485188653106) (lf 778263)) (node (lf 12953559201) (lf 6862972507520915324956) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 860278799299035172) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 8560136003903971360780) (lf 2105583) (lf 2105583))) (node (node (lf 8486285992611741450374) (lf 981897979403911246) (lf 7969939304621831503942) (lf 8486285992611741450374)) (node (lf 13624713357) (lf 9150539916047970631720) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803241) (lf 1062954526829281322) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408159) (lf 882786896999645204) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 6567806592340562624548) (lf 1335435)) (node (lf 3959808043) (lf 1117010368419266646) (lf 1099008059235991632) (lf 3959808043)) (node (lf 999912930287337614) (lf 8265096203806836424750) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224444023324234301610) (lf 12818546736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3260771) (lf 882796790993518630) (lf 3154255887)) (node (lf 62125695639569) (lf 1008901980485435408) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771093) (lf 9150666037728258162766) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676557187077582389332) (lf 1004421477447696454) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107127819) (lf 105564055535632) (lf 1044938474622779440) (lf 6107127819)) (node (lf 138001394393259) (lf 1135002771930857496) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 972854491702034444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 6272631652368769122316) (lf 16846315739) (lf 16846315739))) (node (node (lf 4362346525) (lf 981891932425502760) (lf 9002893916859104002108) (lf 4362346525)) (node (lf 127008023109831) (lf 8855364982673246896156) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 972882533879054372) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 9002983962463372509196) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 972867685371478052) (lf 10000375941)) (node (lf 4093992997) (lf 1135030264486920288) (lf 4093992997) (lf 4093992997)) (node (lf 50033618231379) (lf 9298023806540972556346) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 1004418177570586674) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 846770192460939306) (lf 82209907429036952849072140)) (node (lf 1466533) (lf 981890277923356688) (lf 1466533) (lf 1466533)) (node (lf 103367511432038939215052822) (lf 8265123247394833252438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 115461539381328) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569877) (lf 107213658325016) (lf 1062958370958917680) (lf 51131384569877)) (node (lf 8389140541) (lf 1080977167783411736) (lf 8389140541) (lf 8389140541)) (node (lf 53332555767837) (lf 122605479002132) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 6567806579146423091212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 417827) (lf 1080963977066709046) (lf 9003074060844199149628) (lf 417827)) (node (lf 729159) (lf 6862972514117985091624) (lf 729159) (lf 729159)) (node (lf 1892455) (lf 860290894061338662) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 6936723450620822208532) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 11068316686594471133196) (lf 138546786795536) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 8929206032956583854226) (lf 9150512907644345892928) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129454063665) (lf 972882535489667132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46730922074117) (lf 3391869) (lf 8560136020396645777450) (lf 46730922074117)) (node (lf 16443220117) (lf 1135023662652096528) (lf 16443220117) (lf 16443220117)) (node (lf 48934106603545) (lf 9298276037806919712880) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 1098993765584724050) (lf 2039929) (lf 2039929))) (node (node (lf 720662262378037388) (lf 123158389325848) (lf 1062964968028782640) (lf 720662262378037388)) (node (lf 516155) (lf 1135026961187029016) (lf 516155) (lf 516155)) (node (lf 53332555800657) (lf 972882532805312532) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056887) (lf 972854491231944716) (lf 1056887) (lf 1056887))) (node (node (lf 56628540153895) (lf 927847087293972544) (lf 9002983993249698086980) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 8265006128515753967656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032805) (lf 882810541734133802) (lf 8121032805) (lf 8121032805)) (node (lf 3293461) (lf 7231970434992514236436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3490139) (lf 1098968476817162276) (lf 9597722763)) (node (lf 3288719401) (lf 837761893560287248) (lf 3288719401) (lf 3288719401)) (node (lf 64327403610181) (lf 8265096221399022469198) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332403) (lf 1004421477313478724) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838921751) (lf 105564055560256) (lf 1044928579018391594) (lf 5838921751)) (node (lf 2039991) (lf 837755296490422296) (lf 2039991) (lf 2039991)) (node (lf 8120901657) (lf 1004393985764278284) (lf 8120901657) (lf 8120901657)) (node (lf 17249018089) (lf 134148203995228) (lf 17249018089) (lf 17249018089))) (node (node (lf 1319055) (lf 963859940924637212) (lf 7748515314347014651954) (lf 1319055)) (node (lf 565315) (lf 7600896313666168111132) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 105014366699556) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 7969876222341210996748) (lf 2056431) (lf 2056431))) (node (node (lf 26940786663461) (lf 1080977171206242382) (lf 8707836089169320017990) (lf 26940786663461)) (node (lf 13557596300) (lf 9298122875837170237480) (lf 13557596300) (lf 13557596300)) (node (lf 1117020816129425576) (lf 105015306240048) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178789) (lf 7969939277134040809492) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 9002983966861419020308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 981901277938794580) (lf 945866977925791818) (lf 7046766631)) (node (lf 1695823) (lf 9298239969427482083368) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 107758515421232) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3293533) (lf 8707836070477622345764) (lf 11476885643)) (node (lf 26941189333009) (lf 981877083783626768) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045589) (lf 8265105228598277226574) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 1044957722250641476) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 89620666875920) (lf 882803388063301680) (lf 14429905047)) (node (lf 2039977) (lf 1008892084880637976) (lf 2039977) (lf 2039977)) (node (lf 1117015867454570708) (lf 122604942131212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8389615731) (lf 1099005860212703327) (lf 8389615731) (lf 8389615731))) (node (node (lf 1564827) (lf 1008913529384468508) (lf 1044932977064804402) (lf 1564827)) (node (lf 1630403) (lf 9297996768450533867548) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 882810541331480612) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3506487) (lf 7969759141945038684196) (lf 1089541)) (node (lf 102816082649227) (lf 1080983770423492698) (lf 9003074085033454960744) (lf 102816082649227)) (node (lf 7583965263) (lf 7822257256844736544822) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314408036) (lf 129749620613168) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3244397) (lf 6936777503711955402790) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 864791188308672528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9002984002601856041108) (lf 9150548947436481200212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 1098987168514957382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698127515) (lf 119857706909712) (lf 945863679390810160) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 1135009369000722456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 999919527894007962) (lf 1062926485121916940) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9298289549712696230074) (lf 738667310071709708) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346513) (lf 1116985074618228776) (lf 909830484996472892) (lf 4362346513)) (node (lf 1035941177349128326) (lf 8855392004271011168284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906709733) (lf 1044925280483532836) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 6272631656766815633428) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 801730898994544676) (lf 13221798021)) (node (lf 7315218445) (lf 85763786211344) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020455122562727954) (lf 8043744288718243676218) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 1044932977064927282) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 3342709) (lf 945849385739485226) (lf 10134659219)) (node (lf 12013838485) (lf 954876376337989648) (lf 12013838485) (lf 12013838485)) (node (lf 119311441649815) (lf 9150593984532266614870) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 129757338239056) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 107214866432024) (lf 1044946171204288560) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 1008922871206674456) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441811996) (lf 882810540257738772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719085) (lf 7969759128750899150860) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 954865386523361338) (lf 945863679390908484) (lf 1351717)) (node (lf 7047159877) (lf 8855220874082240544808) (lf 7047159877) (lf 7047159877)) (node (lf 16577798375) (lf 1004418176765280294) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 846758097833033748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677860869) (lf 3293523) (lf 9002893903664964468772) (lf 1677860869)) (node (lf 91277957943850287122169870) (lf 864776894657298448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610195) (lf 8043744292016778559552) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 1062954528037240892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981046451145187332) (lf 3359103) (lf 8707746001783609655338) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 1135024762163740688) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 105015306608690) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164312) (lf 1044953867785855064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 270363) (lf 138549404860440) (lf 1098997064119550000) (lf 270363)) (node (lf 1564855) (lf 1135039055815114776) (lf 1564855) (lf 1564855)) (node (lf 123709958062240) (lf 1044940126843371540) (lf 123709958062240) (lf 123709958062240)) (node (lf 1007727) (lf 8707664920497642422284) (lf 1007727) (lf 1007727))) (node (node (lf 100617059377319) (lf 1080969474624847936) (lf 9003074065242245660740) (lf 100617059377319)) (node (lf 15772278987) (lf 8043708250025619996712) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 93464864358442) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375389) (lf 846758099980615700) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 6936723459416915230756) (lf 1335429)) (node (lf 7046832169) (lf 1117009263874179107) (lf 1044953867785797712) (lf 7046832169)) (node (lf 43435743043599) (lf 7822257252446690033710) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 12818448432) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 3440993) (lf 8707908128071660404772) (lf 1946296333)) (node (lf 4362477609) (lf 1134999473395925008) (lf 4362477609) (lf 4362477609)) (node (lf 134704738771155) (lf 8265123242996786741326) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315699) (lf 1098986074036666436) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573015638421454868) (lf 92363473354768) (lf 1062947375842476080) (lf 10330573015638421454868)) (node (lf 33539064487979) (lf 954855485616750616) (lf 33539064487979) (lf 33539064487979)) (node (lf 136354476007638) (lf 1004411577950584844) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255332411) (lf 6051198665889813790732) (lf 8255332411) (lf 8255332411))) (node (node (lf 1826967) (lf 1134996726765027356) (lf 8560262125584258891826) (lf 1826967)) (node (lf 11953940565910645915652) (lf 8855301932278463594524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 1004411579561197604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1062926485121794060) (lf 2105473) (lf 2105473)))) (node (node (node (lf 565253) (lf 3506491) (lf 801730896981262372) (lf 565253)) (node (lf 1053937981793255562) (lf 1135026963804553306) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 9150566945342316298294) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 1004406082942500914) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3285391) (lf 8707709970787567370278) (lf 11745222791)) (node (lf 16308953267) (lf 864793387331960848) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 9150566961834990714964) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 1004421477716131914) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698111115) (lf 131952334995472) (lf 1062957271447273520) (lf 14698111115)) (node (lf 4362575931) (lf 1080969471201902616) (lf 4362575931) (lf 4362575931)) (node (lf 53332555817045) (lf 1099000914021089292) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 8707601870102859120652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813469) (lf 954858784151855150) (lf 1062952873400860732) (lf 15100813469)) (node (lf 5973270597) (lf 8265105201110486532124) (lf 5973270597) (lf 5973270597)) (node (lf 16443613413) (lf 1098983323445657636) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 738671708118220820) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 581639) (lf 3244363) (lf 846766895268331556) (lf 581639)) (node (lf 4094042125) (lf 105557411430416) (lf 4094042125) (lf 4094042125)) (node (lf 118211795902611) (lf 9298140900131284402234) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 882810542942093372) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3424633) (lf 1062942977795948586) (lf 14161207443)) (node (lf 1548437) (lf 1080977167783411728) (lf 1548437) (lf 1548437)) (node (lf 9076798002144061571222) (lf 9150593986731289870426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 1004421478253002834) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186389) (lf 113262784528408) (lf 118753162035248) (lf 103914386186389)) (node (lf 12953559197) (lf 981902372551442456) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 1004411578487455764) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 9002776796880513089548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11342749829) (lf 981891933633462330) (lf 1062957271447371844) (lf 11342749829)) (node (lf 729169) (lf 8855256902879259574312) (lf 729169) (lf 729169)) (node (lf 16040911015) (lf 1062954526560845862) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 81369229557780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 335889) (lf 3359063) (lf 8707755005684329529380) (lf 335889)) (node (lf 131403384971431) (lf 981870486713761808) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 8855446067257749012544) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507124990184) (lf 909834883244310596) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312389) (lf 3473791) (lf 8707755008982864412714) (lf 10537312389)) (node (lf 11437512784544503480342) (lf 1135026961187029008) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332377) (lf 12818571356) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130793) (lf 1098997069152944216) (lf 16712130793) (lf 16712130793))) (node (node (lf 221199) (lf 878301993364799516) (lf 1062977062656868400) (lf 221199)) (node (lf 11806492703664705601568) (lf 7822176177757792567324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1098983322371915796) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 846753701128798220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 127005875364007) (lf 954876381639639118) (lf 1044943972181082182) (lf 127005875364007)) (node (lf 129207314800843) (lf 8043735271623384268840) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 1044940128319766570) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 882786896194338836) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 8560036937906308562980) (lf 1335431)) (node (lf 15637749925) (lf 1008923977362178134) (lf 134148203970640) (lf 15637749925)) (node (lf 113813078204559) (lf 9150449847353957941294) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 122609640030256) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3539297) (lf 6936741474914936373286) (lf 10537246853)) (node (lf 7583834161) (lf 954858784151683088) (lf 7583834161) (lf 7583834161)) (node (lf 134704470319253) (lf 8855446074954330406990) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 122608834707526) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107144219) (lf 102258473984016) (lf 945859281344233520) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 1116985074618007576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 945860934504169484) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 7969660049559096819724) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 864783498371137576) (lf 882808887232200764) (lf 1318945)) (node (lf 1026937276495052932) (lf 7896134290838605381660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 122606553006116) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 972854491500707852) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 909817289648767012) (lf 2483200005)) (node (lf 4094042155) (lf 1117015863829921888) (lf 4094042155) (lf 4094042155)) (node (lf 62128917192721) (lf 8265006138411358617658) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 1004411580500721714) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3288473613) (lf 3457393) (lf 8560262118987189125158) (lf 3288473613)) (node (lf 133603213631667) (lf 927847081589604368) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 9298167936022699835476) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114405) (lf 1062972121162809418) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069845) (lf 138551552344080) (lf 972886377069330480) (lf 51129237069845)) (node (lf 8389107771) (lf 963883575726948376) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294557) (lf 1004396185324437524) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 6936723446222775697420) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 303139) (lf 927841589735833654) (lf 1062952873400959036) (lf 303139)) (node (lf 7047094343) (lf 8855446047466539712540) (lf 7047094343) (lf 7047094343)) (node (lf 16443547813) (lf 105014500917286) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 8707601874500905631764) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 8560136017098110894116) (lf 13355835527)) (node (lf 7315365925) (lf 123151744958480) (lf 7315365925) (lf 7315365925)) (node (lf 8929206034056162730178) (lf 8043708263219759530048) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695761) (lf 1004413780195098684) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 3539321) (lf 846770193803214890) (lf 1220629)) (node (lf 2007189) (lf 1008922871206674448) (lf 2007189) (lf 2007189)) (node (lf 53332287348821) (lf 9298276025712291807322) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 1044957723190165586) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638221) (lf 119857706909720) (lf 134148203872304) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 1008926169741606936) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827031) (lf 945860935041040404) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703804) (lf 909804095509233676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 30239724216359) (lf 1116994973108994106) (lf 972885277826285636) (lf 30239724216359)) (node (lf 1663051) (lf 7600923341861002149928) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 122606955397162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 1044916484390125588) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885804043) (lf 3539287) (lf 90166128148516) (lf 2885804043)) (node (lf 1071961176664260750) (lf 1134992876326060048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 9298276011418640646208) (lf 51133264076869) (lf 51133264076869)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 89620667195420) (lf 1062942977796210730) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 1117024657037197328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 860277698176778252) (lf 8120967257) (lf 8120967257)) (node (lf 16712114409) (lf 127558314950748) (lf 16712114409) (lf 16712114409))) (node (node (lf 86441664369572614215221262) (lf 927831143905607708) (lf 846774591849726002) (lf 86441664369572614215221262)) (node (lf 17248559293) (lf 7084333436405832597532) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1004393987374891044) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 8707709956493916209164) (lf 2105567) (lf 2105567))) (node (node (lf 8486322021408760414342) (lf 981897981551394894) (lf 8560235114981610897478) (lf 8486322021408760414342)) (node (lf 15906463885) (lf 9298113868637915480104) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465828) (lf 1062972119015325738) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440927) (lf 9002893894868871446548) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 6936741473815424745508) (lf 1597579)) (node (lf 7181033515) (lf 1135024766928781398) (lf 9002984000946279481426) (lf 7181033515)) (node (lf 1071978770998050958) (lf 8265105211006091182126) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1941613) (lf 6376095792) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3309923) (lf 91264834207782) (lf 5301739535)) (node (lf 62126769446929) (lf 1080959575597105168) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 9298239990318203011150) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250681444) (lf 108858027245638) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6107389979) (lf 107215269134352) (lf 1062952873400696880) (lf 6107389979)) (node (lf 102816351084699) (lf 864791188308672536) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 1044912086343999500) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315707) (lf 738667307924226060) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509830173) (lf 1008898686447255592) (lf 891816085681651772) (lf 6509830173)) (node (lf 118211393151111) (lf 9150512887853136592924) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 1004421475165995044) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 1044912086343974924) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 90166127886372) (lf 11074117765)) (node (lf 2885984269) (lf 1117024659922944112) (lf 2885984269) (lf 2885984269)) (node (lf 50033618214931) (lf 8265069188806141919290) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 972882534818578482) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3178869) (lf 882798990016774186) (lf 1204243)) (node (lf 1466517) (lf 1008911876090232848) (lf 1466517) (lf 1466517)) (node (lf 119311441748167) (lf 8855419057754612645974) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549845) (lf 122609640030288) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 95668450738200) (lf 1098987168514752560) (lf 51131384569869)) (node (lf 68723839311901) (lf 1117005965339246616) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057693) (lf 860285395295158292) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 6936741460621285212172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351843) (lf 1135007172595253302) (lf 891820483728162884) (lf 1351843)) (node (lf 860231) (lf 7084333443002902364200) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 1004406082137194534) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 765693303735009300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 891803995751956615) (lf 3162451) (lf 882795692287361060) (lf 891803995751956615)) (node (lf 11068532865974057385996) (lf 756690501989793808) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8929206034056095482002) (lf 9298086860234290741312) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991999184976) (lf 1004421476776607804) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 8707709972986590625834) (lf 10182728842672787832836)) (node (lf 16443023509) (lf 981902372551442448) (lf 16443023509) (lf 16443023509)) (node (lf 6510288983) (lf 105012756471820) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393833) (lf 1099000918718709842) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 846764701413228692) (lf 131952334995480) (lf 1098993765584617520) (lf 846764701413228692)) (node (lf 516151) (lf 1080987063388209176) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 1004421474092253204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 76971988353036) (lf 1056879) (lf 1056879))) (node (node (lf 30239724199943) (lf 954868685058244672) (lf 1044942872669552708) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 8855301938875533361192) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121098345) (lf 1004410480452206634) (lf 8121098345) (lf 8121098345)) (node (lf 3326229) (lf 7305757411287486660628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10403029131) (lf 3539291) (lf 945846087875969060) (lf 10403029131)) (node (lf 4362477615) (lf 864783491727163408) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 8855392031758801862734) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 107764958068804) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 119857706909763) (lf 1062942977796309034) (lf 12282159251)) (node (lf 12953510057) (lf 864776894657298456) (lf 12953510057) (lf 12953510057)) (node (lf 123709622509781) (lf 860280996711710732) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249018073) (lf 134155384815708) (lf 17249018073) (lf 17249018073))) (node (node (lf 1564833) (lf 963877533110681628) (lf 8560172053591711318066) (lf 1564833)) (node (lf 581699) (lf 7822257242551085383708) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 122606552743972) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 8560172032700990390284) (lf 2056415) (lf 2056415))) (node (node (lf 2751782949) (lf 1117005968225271886) (lf 9002983994349209714758) (lf 2751782949)) (node (lf 129755929673868) (lf 8855419032465845207080) (lf 129755929673868) (lf 129755929673868)) (node (lf 1117024664621465768) (lf 122607492284464) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3195173) (lf 945837291782946836) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p33534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c060e19300a5eb0d9497a52ff87164bfa962c5ab25894ace2ea92b2a58f06a496352958f464a5295cc691257149e61be9278a67b06bc930529b8aaa4a6a935c36924d54cee2d5924ea4bb0d9492e525b8b72496a13ac36904e909ee1b4827a88471564211422b838608aa117c1c3045d08b60e1822c8a4b155429243f187120fc220ec5590839106e2ac841a8843156421042f786ce0bda195c36506550c961b2832486470d9419141f7838207da0f9c1c103e507e60e081f88463070c118445f8716117a22cc38b08b107c60e081f087530e1c1d444d38aae134a268c55709a1133e2ab84cea4870d9492142b9838a0ae2119c1c304650eae1c383aa874f0e1c1d343a3870e0e8a1d2c387074911761c5845c8997155c26544cd8aae133299cc645248914b62aa852c8a53155429445278aaa149a295c5550a55159e2a985668acb154c2b245698aa615a2990c38726414cde2d992ae88af0e2c22b52ed83864bb2966c1ad259919d60e08674a66b191c339533381820a9c96080e4a663043c44787e391a21f8a997c21d203509de0f881f70b9e09da3fac7f502ed4cb64138875912a21d2412c8d110494ca699486a0a657191c3365329908e2312993c1ad06f54c963ee88c4a64718a4317858ea64301742ea83aa8e2b071438d871505714c7e05780ab00494c762a587a30abd474e148829315813ff67fe8467090211f47f84ffd9ffa11d42388ff29ffb3ff424491d288b70e2c22d531b8ae6074a98cc1bf0b964adc00481f6a62f169c2fe53158f3613b429e9307033e225c0a287f190821fc2981c1ab26054c4e14a829715154c4638d83248ac7152c2b1530f8b9617f2986c4f509da136c5a8530b8c8619042c75309911e233e46888cea60f152c0cf853d0abd4b7e2e585f8a3ab16e496f4c3b9fee477423491d497231dcc3bd874e88b71a4422d4b8598762e441978b84a60b44c47ed847322bd116e069845aa607152c3d1855f25324902980c3890c36163a193c365064d4bfe066845ca5fb155c2a9850a88af15542ab8456a5f7174c2e7878c854f06f41534c3b866a0cec61d52f984a2096c78f52f78716033422d52f58e360c9a947c7a7251d4bce1c5845aa5e30e1c2e483a6a53b07042e581f2a4ab02741af863d0f3e10dc94e86651027495440952ef813a09a2194c36506514bb630d8089046109e61b48278a5d34ba49758f3f04763dda975d22d046e3d32974cf3b1ea609147b15235849e48d2973c64f0c96163a972caed14ea14e457d52e38f261cea970c59d071d211e44488468fbb22243ee47df90661f7a96fc04703a54b760d792db8efe1dc42b452d98afa15fc39352478baa491a96bc5a70b964a9296ac4ed0abd4b4e3db8568a5a31edc0d8837aa59f18f41b0828d013a099a459c8dd11be22ca966c3530f560dea1b8c79506b606ac19e8370a59718f43118662a5931e5c1b752c78a961e7c21b8560a58b16b42d39064a58740cc32d905ea58320743eb52bfa54a1e943c6456b8f6e15aa95ec6ef0dfa1e3295dc10d0902038a40ec8d9103915ae2a981b10ad5419e83385a30b3e479a833d0650b36419a808c2090406404284ed03303fe427295cc0d308bd0bb61af82eca56f16b40e9529586b64a5295ac38700ae02cc1d552b385e2491a958c4d709c62d32957c03f03a54a5e1ad879f252e4a74956c835255723a44094fbb9f5207fc7dd52a9911a1fa646f87e8a54f495442a52a58e2e1c542c752a3a07207fc84f41d3837e074a0fac1c103e9491e0e09246a54305bc05e529f8e321d5294ec63d03ae09a220fc5590166107a94dc71d08a214a294cc83d11272254449529786be4a560d58372a52700f40648024a5230d94391928f8c821e32946c55506ca1c943c641658d661d4a0b1c16302f20592945c48901820392944c59903994a1e3238670a50b1c6c3c652838f4e1d3a940c72f090e1a8a93fc099029a054c0ca527d86360652453c8c9114d49ee39886a28f7f1efc46186a2a4f3168401c8489071d49de33486670f1949d623a80c301c949ce0cf81770abe1fcc474888aa4e30394937c8030fb722bc3ed47e58fca225446a526d8c8a19c2935c64704f149a61af80f90d920bbc3749267904623a446552658e3214a2931c081013149862a9856aa4bf1bb437d878c8ceb172c10a82f300b207da337c66f0eea19d292ec7230649032606480c70329496e2d585b1211d107e328841ea4b30da413b52578ab219442114759848a40a23abc7570ee21d62405c559083d1f163e2880aa4ab23a4458484d91b22132451c3f920f521963df88648f771eec4515253909e232443148a5909a236445252518b5a16e42d991e284e70da4139524f89360e5a926d24d1e4616ac796480991b220221cbc385072d49362d685b91efd492e44887d191721f42081c101020a009207fc10301fe00921bdc36306f5492633885a70ce5491e02e81f6a48b15541f2841ea4870d140d6837aa4830d6c1b8523fa47a3cec12c90cea47b093412582351e9948ee78f9043048e406a91cd087207a094c7944f31a12641141298f30a46f09641268f64a46b094c11c90dea46713bc27684d716a50ade0e0857f056e07e2918c7790ee204941934fff88ca11dc7ff522f805600a40168f0ea45b096c12882451e7548ae122825104ae406a914c1ab06dd) (ReplayFast.packedGroup 6 0x50be18b942f248150ce10e832f0e26047c9ab9431862e50be4158836a85b0204408c611045d203631e832f043a097c4068811255620ec133816926b54ab69568266a85706ac9ab475f843a0cbc12f880d10224aac41d82670ebe4902a14d42915e610a464c5429886610945685427834e4b3c3d092ab106a0dca9fbc291011e3c7a300c71327ed17fe2ff85730c014a860cd87d30fde4a82a12c09f033610b49da924ba49602f29edc79f03524f6aa11c0af03da09e2a10c44b099d50163289404a83f09cca0ec18b05ed506e30c8230a8331c2c39e485990b22242a0bc12101d60572a08c53b034a5042a0ac10709a1504e4618814a82313bca07c55f25aa1ceaa06c3930091502e22f84a8a5af1e5496b5409a63e09e2a03c38b0712149aa02c0b304f14fde10e92cf27ee0c5aa01c6cb05d9500620f92ed267d4ffe1f6812f0a554e6e1f293fe8fab1e4c0cd8623011e1f5242bd39b10ad4ffe3b8877527fb14ac9fdc18510154fe63f88146a7ef20ac40a53f58fc61fca9f9c03d24c54fc63f8873aa7df00f404c53ed830a14aa9f5c5d500ba0ea299fc0b3267d4fa63c08754a7930d949e453e7a5aa157a9f2c61b10154d9e38c9366a7c7127c1cb534f83564d3a9f0d2ed07f54f7e92081470fde20f29eec09f01794f6e31d809f0fa94f663d4936ea7af19149d153b1822a4ec29eac121024600929e9c12903294ec619c93b0a78318f404e888b11224aac3e888b7259e4f0405e53d18f521c6c3aa53cf843a42f29e6c6d30f194f2e31f8410a7931c7c193868b8d161e329e3c1ad278b1ed41bd53c38c7e099a9e0c2470cc54efe41e93bd9126158a9ddc09d0c7a1f529dcc33f0f2e49029dbc09d051202f29dac53f0f2a15829d9c11527631c3418b53af8f6615a29d6c61104594eae2da8396a753092c7a253a78f664dba9d2c79727414e8e3da8672a743490439e939f918620da9cec21d062d4e6e43984bca733049c9b35397812e03c40ae5395811e4e429bfc7a126fd4e4e13982790c9608c29c8c299013a087405e92cf271f4aac3e6538d8152104a9c5c7250a594e2621b829f269d4d2e31d934aa70f027c20983bf0cc94e167938f45046a3d629c1c289013a4d66920935901794e0631e828b26ff4d7445e8662a6fb04c429547f18fe223929bdc2591e894de608f8713062d4dde116822b25da18ac04a8400a6eb0fdc40553738482425296bd2d70ac14a869508146a6e3172c0fa536f835e15a29b6c5c908354dae093852aa6d3045c29c870b0a394d9e1f2852aa6871c34477863d043a22c495588292686099a9b2c3e526c704c4392852aa6c3036c0a2535f8f0613429aec19d26b71e8492053598fa620f29abc7a324814d5609d8fd6a6a74aa40a353518c6649b29a7c7a324824d3694c8560a697027c20853498b5217f2420c7a310814d1e31d839b08254d163ad9240917b20fc45e534382de0c5a9a0c64724b14cfe3289258a5f313fc1d442698c7e09a2977c5ab0b9217f23f6c7d10fd94bae45787bc916722cc39e52e18abe4b5e39e92d591862232969c20720814b2e3e087f8a593169c2fc52bb82ee22823eac0bd0cc61f5445e5297915e15c2947c5a725bd4a2e322866aa51311c47e45281a4c602640558272a4ff191c13a52738e76166c39e5255807a49fa914c54b24e509de0e0827698773ff461d51d3849e4baa84ec29d24a94046808909c91e700ac95d48f18f364b5214dc29b252d23be3c992ca91db166c94048e98b4649ea46fc28f23a5237638b928e91b7095c97c48d986c24bba468c55325a523260e092d691730d6c964489586fa4b82444c7b50ce121f60db92888f4b00e494541658f4a05921b9c35b06e5099e1b0826687c70e041f145618a961582177c35f05dd07960dc81e483c706e40f1426986c209a2132c36104c90f7e1c083de84d70d8413541cd836e0732154c1bd055121061ad922886df0d6c1b7436d86b60db21c7c37d071d11161c1844488830e0c220444987061122221c383088514762a6851c8823154420847f790821fda41fc841107d20c642088309037210440d47d590821f520bbc89502ed1fbe44a87ee90b7225442d4833912a21f23e9c8950fa5001e4198006900f20cc40347cb90661f2a410c83310411f0644487c0910f222444347c991121f22433c88910cd22de45c88b690b322e442c484b9172212a40bc8b9102d204645c881090db2344436487391a221ca461c8df11b921ae46f886a9057237c415480f91be203a44ec8e911391f0e47487c290f323a443c486f91d221ba42ac8e910a920a64748828904723a441148af915e230a442c8af1109220e4648882909f232442747c791921f1a42ec8db10b9226646c88988f7323643dc485f91b2217a3b7c8ef0edd23ae479876e91cf23ac3b748a191e21dba44fc8ed0edd2276473876e8ae322742b8489b913615c244cc8990ae11fee45085708ff3227c2b841778ff205da3fbc7fb02ed1fce3fb81768f871fcc0bb40078f86001a3e0c7c1000d1ef63de80068f731ee4003431586ba0c5218bc35d062d147e2a6851e8a37153428d44bb8a9e12ea25cc54f097112f62a784bc8827154420943dd87020f721f0c38107c10f6e1c083da888f0e0c223455f8a96157a7ffc47f1ffd4c760d5931ca633084c98c531186ca4c42932c55524c9)) (q (ReplayFast.packedGroup 6 0x52a46cc84710cf2345c6c88dab24f6355a6f0d4a91b3211c433c8585296e35e46f08dab1db63642782c7b90fad36461fb8da11b2201ec3048515088e494c1f04edba9b20afc6984de18b0a52dc6bc8de11a620b0c1228d849bc352a46cc84710cf2537c46286a30e62355e15d8d849a2f537c4624cdf8d424c9407248e98a3a23a42d082bd1b0d23a628e82c1057a36ba28ec51d0b4a168c6f0451d91d20afc28e8d5719be0b046954cdf8a3a0afc4748d5719e652a468b8cdf007601e467d8d6783fa34126abccfb1aae359c76d8f0503fa388a782c03b29cd3b6e1608f049acf359c36e803b295233ec76d848924f221244228807115e073435081fd0cf2385276dc03b295233ec76d838f1092201c16081cd03fa38aa76dc47f08e63b2c37a8eda9acf52a46b3847309120b0476d54d58076354a6b3cd67058238ac11a94a71bf13af60ff81cc9acf0d9c1b1830b007652a40fd94d5078a3af26abc03b2952359c6ab82c11ade11c4a7494eb03f6354aa75c36706c60c2aa74c70107923572a73c1cd100a537e4239278a9ab07343fe885f018601e433c854f088901e603c81cca9970d9c1b18e758e020c2a28ec2bf11d252a467d8ce91cea351c01b8de100f207341acc1fd1c0901e633c847501860e0c67d81b906b21ff4402880310be1f744578445088e49d407186a10d4613a436380fb0e1614e408b81990f221ba446a804d106605dc3dc80790a3949ee23a867924f552de1b283692995354e6fa81cc91d30afc47494b70786354aa5bd4b711d1532633b86a0a96f00ec67d820110fa52a4a5b83c31d7952de402884708e60e3a6fad4af100923a66858cfb040223a443e80371a8e529c16194d491d3342c40188af1bea23a47444df59bca377411a8e049bdf098c7024de586ca0da430894ca91d323a46f0c2c11d1d23a6a548e750cf20aec15f8e4f1a8e11d44744da580ea14541f04cfb99f6535c6f794b71bca37846f28da5046a37d46f783c31c09379667d94d71b4a379411a8e0e9bc30edc6f04df5871a369467d94df299237d2a6fccfb29ae3694125823f1ba937d667d94d71b4a33fc1208df4a9930fe41fa94c91be937bea6f8cfb1c46369411a8deea86709fca194defa9ae37baa6ece0507f2389298dc281052a30526d2d31b1b4a084467d4da5a9be369467d94b729b94c6ea6f8cfb296e4c6c6d294dd877e363298dd31b19f537d667d94d71bea38147128dd507f208fc6824df599f6535c125823529ba33fc1fc8df4a9cb1a1497954e38b5212641cb54e18ad2143aa6fccfb06ce0da410a929ca9bb08d4a6b8ddca9b71bd42fb54d98182030c6c094a91b314c6e1b3836903e200241b38369263607caa6bc36506ce0da4a59c22d296608aaa6acddd047a393aa69c0c50f7153461b2836701960ae2a67c0fb01a21f963f2810ea99b22bc35054cb810208caa64c78106ca1e2c1b38369299215f430e81f9002608aaa64c36506d20934120822d1ba9531e1b283690c36022411954c5805a21f29dec8bf11d9209e9de8826a98713ec65e4dbd8b2a36f2a60c4e3199d52fe2d181cca97b13a427d8ae095cb2b9452d84e315e552ee2a880a902ed49be060926e9b7b19ec6de54b990ce2012a5bc36706d252d62ea805d03f152ce2be801303f152c603d860907c152be423838e9b7b1b8424086a09b6b04d439483569aeb1b741854cfb9b7a35d46da8dbd1aea529ca508cfaa95b0fe40ae54ab8d0a1b0aa54c36506ce36de0698691057136d66da82351b6d4cee022933aa94f0d941b4949ca94b011ca51c5b9072d373e02383969b7b36dc1668dbd1b9e528411b8db4a9430d941b493ac9b9f36f41288dcea7c701149f1549f8b560e5aa4ec081045549be071926f10f9526e01b949981c649bc0e652f7897e4bdaa4bc4bf292b17241d454938cfe031422253e38b6a4f8aa48c8af100533ee6e7825919f5523e0228396a91b19ec350532da65a12f2a33c4e928cd522e1ae870d113952264118834a90f1e840d3829f26b152160e181c104e91a2e347868aa9071c3439e54818d561aec973547f8ee61342a3ec17d101551ee30f8670a8f3060c29653cb81524f2aa3bc7830cd951d609887250a51503e3ca940ea8e71ebc99e54718f5215a2468c1b111a151be36c82f6a8db1e542988560a7bb06a421693dc85df1b2c07e82eea48709e49c98775248551ae1a0821d276551a629f8146a8cf03ec36384baa8cb4164104911e91cf20ac4735463900e1feaa30c2a10d2a0b82a2fc2b1064d517624784d2a52702040e19292a8b714e429b8cb6a8b310c466a5353833e045c29993530abd515e07c86c905dd5156a2a825904a64102a2acf61049a3cb2a29d08f22de092c7d15451a89a2d84a27c4e516a1513627384fd198d13ae27c84f709d62d2aa22c4f9288948e626f8b109f3748e47cd8259049a3d727cdd16504963e6aa25c6230e7d512608384d2a88f14c458452d78e164b5aa22c4f709be2d4a068c6c70dc9033e06880cf0329510e129908aa883112c265543f8f6a4a1a64ec12506512b465688429086a3272568caf7084e2b42a1ec12707d614aa25cc1850732105c25c843b0a4d4e5e9cb941700494f96117864927c94d5e0d5883526ad50ee32880b3084150e611f8d7ca86f40c47a9823f2179500e07e9402a86b0cbc9bcc21d26f1) (ReplayFast.packedGroup 6 0x530c6b587a501821a840cc8137054e028c29f86a28147154c2ab85490aaa156465e8c8f01fa519c05188730fe5530e2488de0a9832c043bb85530aae1e142aa8ee90e06530ca608cc0a987154c2ab855509d2530aa5ec67b0d4552de07d81a509c61e54998855ea95f3c242d0838f1086217c33c8447018635ac68482bf1c9151de2a9855728931a8436e850e800318144318865109e21141f08001112935d624484711aea35aaa23c45908ae4f7e0068577072d4f0e37c92fca7431efc422539f885632b2992d48f1ad54b2e24a8de09757154c2aa8bab196214cc65b4e658aaa1564613c0890c360fc225bc243047e399416c8da8881f00e46139278881b12dc25a840f081a4aea960c01301314ab677492858aa6155c2844d759bc23b5a053c5530ab235d2051c0a3014e1ee26bacb3b09c22cfa580cd751dee154c2aa8b0116c606040c4928505ae057a942c2d11ae949ee9cf87389aeb35d46b58f091dee154c2aa8b0116c603cc1678de11cca3b5c399846d169935d67848ef70aa615545808b63026a06040c480d7090e057c15d82cd069e39246d480c10cf600dc2d180df0fae1f6c3ee881d1006231415381cd0d420b8c0fd8d749df7155c2aa8dda9adf155c2aa855907460e942be801307e12c0677b877f0eee06040c48d6f1df61d4c16b815f16013bee39482bb0e9a0b3c1668e491e1235ac6d480c10cf6121c2d1803701c63a3e99286a29adf1dfc3bb875505a21d3a5b1cd6f16c62d5c29f8b5c96c714cc29c8b629603154c2ab85550d7e1ad435684570a163b5c7748463168a2d1c2998b009cff143c7744c27984e2122726c0a9278538ee2848ee89c7318cc3364e358aae1554298853b194532a62ab8555195214bc6614e31815218fc9564df98f121ddc3394b518aa6155c6fc84e509ee13f45a84df99dd237d61e88ec09bdf1b742a9855709f651326f6c0cd08bd37862ab85551bc1379634284569bc3033422c4ddb87164ae267ecd0f264233f239fc7950e7d37663d4933c9b6b1b1c07d879d06e636be41c8873119e12f41df86e89b572eac6d0c53117453666392813106512c9619f8339164936563cb870b2741364633e870d055123c62a5853b0d3623c498486e49b0b0d2c97a4d6f960a511c5834d678f4e4a126b0c0c10cf6038c96082a89aa7033c24792f295cb52f457248678fba219c07184e90889351e02981e29a7f1c042fe4d358ade111a698c77d0a4934ae3d694770e05349638c85249a171ccc5d54cf78a2233dc3d6878c99ef1444368850899e753342b84c51895a1432613c7df01c5303e22286a1095a1b742864c0b8d7a1d424d7c6db28910d6640288470076088e2d2838e83b70aa43d283390d4501e603b81db0b4a00ec03c846119f607fc6a9422186de077661a86e483b701e423080770a3a38c46858d4703b6030467d82d11d1e19ec1ac8c2683b7351c01b8e4f03b631442cf8d311d11076e7278e311a8e030401b8461100a1f74072813d1cfd01e667b80791a8e01dc0ed81dd090e39fa0edcd0b19e614747188d0b1816529c6ee80c106ca0da460782d1054a3a3c2d18369135e0d94607803719f6309c111822103b533cea538ddd1bde33ea613c0370b46309c0e64c0ba94e377467d836706d237bc60541dd85a23a3a03cccf700ee147403c8cf31a4a169401d8cfb1bea359c0e641db8372076c0ee92ca9a4b12241688d2a80f301e469284851a69349603c8d251ac134d624182d11add349624482d11df5345e0ce93de80f3529c03c8d35294e376406085a5007633ec1688df90cf6309c0e681fd1ba9309e1b28363100a200c3ee88af01ca36d43514079984e33ec1688d1703fe34fc7268ce70b4a00ec1b483c9076638fc71a8dfd04c62f0c18380790a1a12fc71d4c279a4a309c16882351c55309e06085a500760df467d81b906ca0da433d8df5039a309c0ed81dd03ae303c110822325951fae46787ea9a4b08d469c4c2786ca0d9c1b48c27043a302a684c0c50cfe111a67bc07719ee342469294a71bb5349669282411ccd3606a5d88a09a4b37946ed82351c0133de03b8cf7047a095c67f94a11a4933de03b8cf71a62095c7444d319bca08f46ee4d17878638e267bccf71a2e08f4a538d349a2f08f424294a71bd9314667d81cd03fa08f46284cf78b4a00ec67d823d1bea07340fe8c51a94e3752627c7010bed30d641f88d680ef14746c38cf71b5601da474cc4f18a214cc5c340779b0223a46988d1705ae36bc6c8867b0b4236146ca8003186a01da6cac30f0cf60aa440e88bf0d4630d63998da091d336040bf818701ae0b840af88e896ff0aa441087fa91d32dfc230847308fe36646ce86f90a1a12fc4748d9496ff36141b28363294e35e41878de10d7e2dfc19d8c349bc30d941b18de1170e0cf45bd4de186ca0d8c19d8341187936ae28e8d871b0236ac1b28363059e0b446988daf018200e433d927b118a1f7407281351bc20d5a93dc5a100720d941b186a30e520d5c09a8edb81ca1f6c422838e9bc336bc33d85a100721ca403bc6a3295e2312028c1b900ee01440034dab859e0b4469884891b5d36462418da09b1b15d42c286c29aaf145422348e9875a363228ec51d057a23a41608dae91d3147415e8cf711d2345ea538d7891d3147415e8d8711d233dc6f094d11a620d941b382b9017e))) (q (q (ReplayFast.packedGroup 6 0x36e61268db89c8b05649f74e3b88ea1a826b2c5570ab23592719c13d0e6604da717c4992785388621f8de51a8937ce1668e549b8f52440e64dbf9caa4c846df4dbb85ae128a6bac8a70c4d359671b93211b7535162ab85591b8e4c8474c4d41841a531267ec5570ab233f269ec3f91b1534de040822e9a071be46814d1198f614ec64a4d03893a4bf224bc4971bc133d62aa855901060fc2657cd031cca3442474c2d311d1309675b85151db123a66b288e91ada0b546b9872f0efe1ddc3a78d6d00a21e240c987771a7a19b432c8af905020a446128c07042209e2474c04b05a633d465782d5057a35cc69b8d650efe06246a0832b11d20b346a248e98efe1ddc2a98181031215541968733061e057c3a988e8995f00fc2d98d750c22020411887890eee0d2c6574d75830206240af9262995f19cc31b40a799b6109464f404b80a2012c7328d75014e0fcc6578df30796377a6fbc3cb1ce537ce1f980510796362c16c82431ca5029e0538df3009639941238d369be7029c6ba804b1cca0b4c6f6c2471af5373e397869c814f0144053804a9b5319e435040a7814e35b26d1c43d18f9029e6b78ea507760ec477680a71d1935d60258e651aea364612c823f1bed35d602883cb00960fcc1258e089ad739f41e68e7283c71704026820703c53486308823099e335dc9908d8e8097012c6454caf8796352a5d4cba9195d322e6458050975332d42998ba899170f446aa42c78aae15542469446827f00341cb404b827e0b1c0258c8b19e2029c96580510eee1e1438183d30aa615542ac8ecf0a2a333c6498cf3884a3b02678c04b16a21b742a985570936141a645c05107a63abc053c49b2509012e163813f014e012c5d1c3cb00a1012e0258e7090f737049908e6c80973a4ca618e7908da014402583bf1cd9012ea618e7900ea155c2ac9321074a370402581b900520f1c15f8e32878f0e0425b80c50145029e163813f00a21ddc3c28703078e39c47498e7d0dc221ec6e080a71cfa154c2ab85551982333c2718b5a814f17040dc86e108f216541c085151cf2127c053867719e521ee73e85570ab24c841dd8e6c87b3146428b92ba878f1e1409f87770e060b1c0288597006a21ec1c78849100e0f1c1ec86e117460b4c6cf820110f92e8e0288b01877e283e2ab85591b924c8474e43c7878e014243dc48308ee3bca21fc5570ab2374c9908ea887b310fc1e3c3c71de5029e2a985570ab20f6464c8c8b09c6029a24fc5570aaa37b221fc0350b2e154c2aa8483071e2114457843f094232bc65a85310d4910fe24185970aae155406694c908bd0b1e09f82c70f8e014424d83d31dc90b1e1638027006a00cc74194a31b450b1e77f8de11da619e4028887b0b2a3ac403a83810eee155c3c28555058e3be430292850e063b9423386e1194e32bc507843f095e1fec24f8006858f0b1c7418ae5808a21fe2d88396858f2b946f08ed30cf221ec2ca8eb100ea0e04238838f1086217c44c887f1a1239141638da30496388243fcde11da60e042ab855910fe0f6463c4ae5836e06f46d182c71c8921ee2ab85590b8216fc3decdcb26423a8224fc87b1d4104fe24f813f0f7a1f1a43fc43f0f7221ec75084af250a3b9243dc04b0aae15641d2483188d6118c9428e7c8fe7184431b47c7811a0ff23dec5b5291d146e3e38092827f37940468181031215546b28d5102ba356c28a813f0a362e8a09fcd511aca37946ad8515011a154c2aa813f1a8a1ef4655853f19621d346b6840304b216d46e78d328f7b37946ad851b88c64a146af449f893e146c6a2824f1a79146e16d8d33049634f225bc5151a11127e24b849f08c2014425b82df1b16368c6cd8d930b2e00d41c785151086217c68482cb1b0512de24b849f08c20144019859904aa0b747298e611cb6395c28a838f1086217c68482cb1c5d014602884b70a363ba42a985570d72143a28dc51b07923a1a28dc4b700a22c0424c849f1dd204346b544b780a212dc74385b5264a2c0428d810d1dd1146e9e18050896f154c2ab83c91c7504de33c8e8f24e9014678487890efe1ddc2a9855500a23a1c09b84b71dd23bdc28d848d1dae3b141fa83f91d6a3c0c3a7866b0a2a1cbca2c8cd08a374ab425bc13700a23a1c784877f0eee154c2ab851b07f212da28dc4e7160112de77b8ec51e061d3c2ae872f199104de0288e87096e04dc94244b78eee1e1477487031a422c042a985571d8a02e457241379dee34842a981810312156424d8d6b02ba04ec76280b914d2109453840a390ca1ef2028cf0900a211846ba405180a200e401d8d6b05a636a2028cf090b420e3c42288af00a219e43508f0900a204dc051437da6121ba209bc5530aae2c0436e86790b420e3c421885f018611142748e7e81473c240288679014616841c78845115e35ac3518ef70a2a1cbc75a8f031cca0fdc6f984b71a4101460518f090b420e3c42288af108620744248b0119e2155c2a485551dae0e2c95c8e490cf601446b58de129863ba43508ef71e1219ec58084e909f6154c2ab86a30a7203cc5d740518cf61f7c2d0837d0f4a030435186a10332045c6c882a9054e14e428d833901f221ec43f882510621fdca2b80512765028e78485a1071e211445788490fbe210c40e837d160233c42ab8555295e3b5c1c592b91c9206f433d8ef72982) (ReplayFast.packedGroup 6 0x539c4d082051e6e0af47de49a18476094c2dc865d134a268460386211fba0f0c7b44fdd85a616dc2dc85750b220af47de85c10786467486a8fdd22ea37cc33d80c1061a2dfa7decfbd215242c484b90a724f237cc33d80c110860c3440e82a8a9cf16e4a5190d387864352605c65d0efa1dd48699059046e40b4a519019040a4c4c5b883411816301a869c65d0aea1df43ba85b90b6e0b4c3a894e7046e0af486994eb1be653b697683fea9d71df43ba832702f204941bd9105051e31d41a08b8ea20b301c19e8bdea1a73f1488290e721a649e433d80c11086212440e87df05520cd43d254e98cf6030415454e78b720f0c8cd54d98ca2492aa68c3bf20dd533ea678251049e3cbaa67cf2104a64162a51c5750ae6528aa66cc0706822dc29bec299151e0d0452f4bff8efa1dd43aa905520b2196411d901f010237cc117826f201e08149898c0716e214e49be8bfe96db2f8c1a08b6ca9930494a62c2bd064d530e1e58f80a983030415354bba9760944a6051d187964742a60d07b0b720f2c8e754bba09e16e4a57c3cb2329528e13781f52933004c1175477810e08baa34c77d0eea302a989d313264e2f7c75bc29914fd398621a8eb6878f06f41e3413788ea04da6a9ce611aa5515627494ce8ebf09fc3af53bb851a4eea9e0c29927814d660d393589b9f166c6e74db589ca36d2478c79111e14b5e29892d6a8a75154a29544b8f26512a9edc42f27b551360cf9468a8231e54a08480d851620329c0c7a127014d0e19b9342a707069c9c1530d85025132938c5c524e125560cf89549d8b4c347624e8383523a0a6dfc5331b7d38d601b81cc9aaf11bc6ab4d6786ca359a01ac035071d32a671a8ca8a8b70d84a5d54278a66516a9dcc29f284d4ede0d393b6a68f109c9a3538983524e22477c28311dd392619d8e48a5ef124497b53b5833a4ee26e6c19f27691ef63de8dcca8b30c0c1ab544f849208d486b544d84fa2432a24c125065536ae23a8daaa88f4e4c11554158db650529efc5c50b8e1e32478c4ed11e14f0e36482eca767020403e9258a70f158442c8412a3f3112c8fac1270a5147a68fc91f50a2a47a2996c1af0acd4c9699284330852323a992cae9084a2b2a984c7830efa1a4c98552fd8b0215e42fb51f787a20ee48fb52b98e3a4ae28e0c3c507724702963c18302f6057295cc127255b114c294526fa4de4ab42148435192d4ab69378acd084e2bc2309c61307e149c630585a70b1d49be2198431084a2b3a925c5cd074d48ce3c587830aae041426891ef80ae065262cc42918b13e267c491c3817202ec7ae4f89a29e3bfe05b8f889df3470c77f83bf1df1470e77f8ef91dfe0f448df4f0985fa0c1c0f94f03a0f20ee48364ef99df2473277fc3c507960ecc8f74ef987a20ee48e14ef7857e0aec0af4ee983fe33ea772c1a3021d3b5e0e083870baa4a924aac5330abd254e4a989550b1d3b4e36e944d289d034627080d09107220c4314a1b9436138c51b4cc78a96153c6634ec5a4662d8491984dd198d3ade31d883d1076216c45b93869d6b19242c74eb187ca3a1e9cd856902f205f4295877d10153a0e146809d086e492c9634e49852e4d72719c09f085e18ec2094e218d0e1b0a6f9c0810461372e3ba877d0e9d36fe08b8dbe9b8b067c0a24dbf833e051a068c79b01a136ae01b813696033aec7328dfa854f19ec153446785de0eec2338b009aaf030c6ab4d6582b24fca6a2c0c3018238f224bc03724e20732233c4671c5e125a69ad48f1915340e6d58ba499fb21bc4654cf18f364d4a43dc5151a6a36923dec2ef076e371224bc2ef076e39ca233c3b105dd10fe23d846f1d9d0bbe177849708ce165c43d80470b220e5c2338595087e165c43d85d905de125c47485570ab21ef424c8a0f021a035c67e44678bb20bbc24b88e90056155c2ac846708c233c4681843f07a6283c2468d451aca4c846e58e33059a36fa6b2cea11c6637ca681c2ef092e33c423385d911d2035c2ab85590932283c0868d0326423a8467ec553030206242aa8cfc9a071764177849711d2119c6788499141e043406b81810aa606242aa8dcb19fb0b6c35f815f16c533c61e5887a892f155c2ac8cf085df0bbc233c5530aae0f4c2848a0e85df119c6a282ef087e19e4016820d0b32154c2ab846107a6283c0e68803115e5122177c5d905de322c68183d3141d0bbe17784611c423a1a177ce4908ce3514016820d0b32125c26a82c11aca49bc0e6810b0ffa207442f82ee892f0834724802d0b32283c086949888cf00b410685570aaa17641c592b91aca119c21f8de5092e11842478c8b24de043450744678aae15541c592b91aca119c67e84610912116422b93df10f533f610694c5100622bc6de8a0f0cf61664a3b4467841a155c2aa838b25723594a628803115e19ec2cc85d91916119ca6186a10dc2283a43dc5570ab221ea233c5570ab2119c9908cfd079639b267ec5d9009633f464584611bc235142ac855708ce4c84741803d27553a0e21f846d1d41119e2ec8c8b08c237846a28e83087e119c743d285141d3a0e2ec8c8b009633f401e8e8307963702741c461275539fe00483969cc3123c6f242ef8cfe0a9c22282ef0d964cb2724c0c3018239246a286911ac936fe2ab85591b7d3886230848108d23882724c5570aaa02fc061845f1a89)) (q (ReplayFast.packedGroup 6 0x8642d59015238b473c1d991f09a8f170c6a350e9a1c60ecc87451bb89fa49a27b3c34304593ce61cd85df2401349e08b93f92831348e69191c5077a476a691c3b3079247f20a5c7010bfd05260a4816702952fae380926091cf1c2c44f42778cba09dc47381fd049a48f412594a31e712f5627f933c979f05b40a24b71869e4c9a473d4c929fe2a7c32888df0c720c1417c834306a20aec6918beb16e2301c6028bcf17aa08d42a8879127620d7c36488e69a4718e48dd824d046a48f4125829929e6349c69194a31ece2a3c53e8a7b0f323ce417393b111cf1c3447354ffa9920d3c46f54c9849209341258f7684ef09dc32e45bb89fe15aa13bca9f11be15cc3be877505f209dc004800b03ee16ec16882c106f605e40be8327272516ee46f82f9153e09dc0208305038e17fc2dd51bb85260a6452f42778aea15cc13b834f2992026400980ab237509de3c5877506f64c9c0be9263013209cc0098276a9f715cca6c85750ae6194c1d380af04e553664d0805d29b153de14b8299157153d614b8299158553ce5468299180949f693e829705320a0c54954df80b207da5a1c4e509e22d0a797d4f71e5d53461838510a99b01fca6f54c99be60d149314fbd95ee0a546394eb7a0ca094c7914a9f953e0a64141829314f1237e7de88df052e3ada926d07b04a63c9a919c79b06f942c685883cf0792417a858d075078a4182823c4bf09512f1e5e3829705060a4c5df4c15877e3c925efc13106552f1e60a8bdf04fe2f1a4d0c05d03e922d602c94c88cbb268445a865d29a1405632894cd24653c1610190148cbb197482394f3042a0c0c2d585d90ae649f43288f0526fa094c9789233001242c47cd83c9249953ce2d5865d208e15cc7de8a9f06ea17fc9be8301248e48caa68c8b51342534418189a1116a534410c865d24fa1944a7a54d1a08e19747de83751f7a15ac54f865124de5342961d0870476409a32ed0470cba4b0c32d8f04a58741d432e907b079216ac96153138f3a0bec55694fb14b13cbe81682391e5d44160559104a08f411ca79904706064c4aa7bc25304763c72989d04706ea4c4c54f865129a253dca7eca8b00e22962a7bc29108522faaa68c57320f241341df94a3246641a2469c79d0346234a826d07b04764092823d31324fa3ef4a7b85a90b563ef493e94f7042a1c042ec865109aa0cb416782bb05f6413482394d11fba2b4462d8ac1155a29643ce94fb8d9253e60d19077a0ee0dba7eecfdd20bd411e7de927d29ee176432884d5065a065c0d78dcb06ae0c348238ad118b62b045568af90f3a1b2445c9077986a1ba262dc2950852316a823d07d20f6417c7d7904720ee00bc2448d610e5e01b457c54f78ca20864a7ac1e904de492c9dfd3bf047640ac1e89024a6274c4c32e94f38e020c0c2ff53138cba16ac149828305320a5c53f8a93042a194455b842720f6094c9898f2729a25336978800921614c6e98d8b5f09da2d2298dc4fb09ea32ca92dc18524b609ca54fd31b151609f454f531b85020a445e352b580b6131c1d4527da6362b0413f8a9ea46748cc93e92b4a09b53345788ac114b2413413f8acf0ca22a7aa66c29500da2cba60ac28f04fa30527decfbd11be2a2a95ac6510f161e241d592b500265332769ced3196948ce3289232a4fb19443c58789098e492c00980af24f953c636480f9257508168428205202953be33a8194a09b068c27c8425209953ae3cd81a509f6158aa73c1512583002496054df82a20262a68c78b0f1219449788013015e533602d927da72649f41395233a4960e8c00980af24664e4c18d8272a9930bcc0fb537da6fa0ef41e4905c9e0b3c1496254bb83564132a44c4ff07454efea68908ea6fb41841d9906aa6274b0c7eec3b320d1234ea2b948906dd197e3cc865e8cbb19747ee908e90971ba442588d2a4b70c6c0439392a37707dc139519d863608c232ec6590cb945d60cf837ca20b020413950b182fa055c9318272a14f4cc42b15097877e0f2c8e25051a63a4a64420504d8f464efc4204c0b803602624d0c2cd116b268460588b486fb13dc1be85629817302c2d485b704a2415a605c25118153fa636486e89fbb196c83c4c0b9816415c2d58cbb20913ef614a829117bd32ee1e2904e981716b42dc857505a6094c128823b1eea46ec8cc8fe921ba37cc15e830d22f219ec0608cba934b049419348b5934222d42d485b7211d22d64d089a503a2496c5ff90648cbf1b2432f86e9119e22d25ffc3c520f526963be87750ea226846058237134a40b4a51901917fe3f74882828f1f793f76993820329993ef646f8bde97ff1dd4149931326f9269611b824f0aea16b44d28fa322020a4c5ff8df29f57224445b865e9e0b0f248434cbb8552537c40f4c0ba37216b482c465d8cba41ea1e3c075078d2f4678280e4934b1dd44d28bd117ff0af4a754bd18efa53249be49a5934a301c19b8bd4934b0a5c9be932717c60cdc5e849a18aee15d43be8775297619744d089a503a2533c128823b203e02041178651078641242da839107ea1d4482d9055209a1cbc65d8c9f08f2121c236840920a63eac82892f7209526962ec857503a2416411b94cf205a0204117826f04312686a5d8c0b134209442ba89a5299e0fd45ff49a5878641224d0c2510efa1dd42db875105a616e42ba82530476) (q (ReplayFast.packedGroup 6 0x53ce27d81a504ee191caae855b0ca249bca9488df29e6559c036953d1581559e2ad8639052e0a642ef8f67241e187c31185112ace2b12ac4c03f24c554a618186470ca2156c937958905f254a4a6c55898ca2191c2ad926f034a09dcaae830305320a4c31c85df1ece188c1288a8f06a246b23a8c6ad0ea1561e11d901ea46b48d49744fc5849a08d47e249a58692269298ad2c302da4c524d2c2b3134956163568692a62b036c98a553d89f6191ca5d953d065a2be43568bce948f29749668a46a9e7191c13b94f325ce0c0c49854f3860627a64f4892f052a279a4f4c29705322472498d4f313d20a5449854f3852e0a6448f541f838607040e2941e980b53cc6024c07980e0a4c14c8a8eab0708248094859884a0e6c42c8562ab0317142fd557f87120fea42cc8592719215e054842510ad55f60d4842d0ac536be0ce833f117230d4aa9487181f61b1c27e81a30f3a0cfc6d788b88e130664384836e8f87036c0d1833f0a8222e4384c839107a1f8c3f7887082271b2407c83610f22066441187c3113a515c9e181130e1155ee07c86c92a6955e635f9526a8ef0c94a3b8326aadb04941a4956caaef04b411755278efa1dd4ab548e78a7e549c447855e897712ec47355758542552aab9c44d099d55c63ba83432ada55be0bc837aaadb19043be832706520714159822f003e4c2aab5c6330e9d55a61d389aeaacf1df43ba86ab0e9d559622883e50a49558e3058636aac304941a482ab064d557e30a8d36979f1df43ba875290e32f3c08747518efa1dd41aa875090d713d4a33848b10d621c2aaec5c50bed3ad63268eb4aab71954aacca9f2aaf0c0c93e554989fe5522aaac2b3064d554e3c8869b0dc9554622891f4aa9f04946c2475d8eba5412aa6c5012a91552e3be8783089a1abc34954c5859a5312aa4c44d2a73133c2658105074d500e1c58387099512ee36580fd0efa1e0c439882509754b0e27781a501b64cc498350b780b60bda836d06d0766418a3aec6c710de232c374420b84124212102c20b04091bae08184d08417082c37544bb8976500c21d82a10d251bae0fe90b68dcf1bac3ae86e6a09b4b0c8264c13aa720a046095547816a06525e4cbc9052209f45504bc997920a0454651758d921e6c8ba551989a254642655545810a08baa9fc18309a54b0e126953ea1f743ec96155438152215e07e8856aa831c2c08b873b0fe31fc40a247f5a8d604543fa553fa1ee08d483d47f590561fd2a9ec33d297554ee19e88b890af0e6c3658856a1f708d412690fa8e131c240f08b7ea9e3030c24b5411891a134a8ddc1d7237548f608a94f0a453045407c9228a02f083c1018209202d3cbe91e8f2e91e30694478869b0eca5042a9ccabf2a6f09fc54e50f5949609fc5274277a1ea09dc2f89386aa6b1f9437254fd863208b2a34c7d3105d4e1e318866ea1eb09dc32390f5177f2efc9c3828f04fa2a4a9c3cbbf14f209fc53f4bbf85220a541408bbea1eb09dc32390f5270e09f40388a4aa70f43d452482770c8a2a043238a79060a2a34a818a5f0c7218c4a3494fd11a22a242128791015213f40cc8dcd0a7e223c9c388cf077e3fa417c8a7aa1eb09dc3238281052201b458550e3a1ea0f2c8715533820e0bdaa98c1b128e151a61a89468aa070d3c9e354fd97960a0454753e783321e4429f84fb27ce1cfa13bc27729fa540ca97ca5905220c0c58a552d860654ae149829914914e4e21884f70cbd44168829392980f301c1488af8aa4f233ca935529834a1e6c27d8563111e233c1488aad2a4f083c7f4552585322a02a79c29329e54aa6954855ea9fb540c181827729f53016602829115ed53ee03694fca9b301b45454f7b84723c8a13bd50304ee187c3ba86392a4a2a7c32895271ef606c493084d505260a645408a7b084e197c1828a8c8cbf177c32f4f7baa4a2a7c328950304ee16c42d985a70ae649bc77c905f29f653641d382710012004c921926304963e341e58f7aaa4f0be4a814f6788623d9aa92c3032a05548e3ca853b0abd5486a908b2e90af215c2095521852a2962a8fc249049e3ca2a8ec53f067e4142a8dc299149d5466080845caa2f1dd42b45503aa06237aa82c4fd01f65412a8ac2ab1b09542e107950aaa27060c17b551181f24f0aa87c2a127855436295852502564bcaa85c20920f154263be8775065a1d4aa83caad052a30a29a6c7a3269a2102413c79b104d54161cd84bd8d8e12f2413c1a5104d4a5e94b86a29ecf177c7b34827a8ae13ec413550384ee169c2d8927d0b6608640f4865124963be2934c5df09fa49a2a80c3cb077e417282fd05f079641e2a7fc4f7084a52ea7b3c4f71ecd532601d838ea7eb1b2417d8c309f5703240844f678f3e3eac2b1465da7ea043a2f9c5110896143a13bc65d0be615d413b8651247a49f47b394c884ef197413b85f3038e15d42b98653049a48f4125826f043216ac7c083c51f1d4c4e7a183bf1e953e1e1d98f86a4d31e6493452018076073280acfa3077e3e1a2f9c277060617ca62dd1e3076648022f9c2770cba53fc11a824d0492071c93e8651202a316c5608a592a0208642ec85f31f7a13f49895501842a09bc1e89100a9ff49f432e8235049a092413b81c7052e0a643288ab7084e4052a51c6e90d924ec617d8aa6a3e344041e590e6a02b15cc8d790f704de) (ReplayFast.packedGroup 6 0x8ec80547c3a77e08d41269101077e43ba3a8cc0309be2fea39fc23521c11cae97d81f88e1f109454a470989f213cc65a46df803603da33ed44f209e08dc812437d889a143a135c185065505b60e181c513c62f7c4e1411386fa044c0a4816d050209f41818a4882db0df40898a4b05222c2c1818149a1ea0a0414a8b1a82270df4089814902da09aa0a4c2770efa1dd493e865f0c8a190c33e8361050209fc55b8ac5123e247405487912616052455f93a714ce0d040cc86df1572036c2a0869b2a822af42b481790a52114c21d886b15751b7e0cc8ab70aa21dd43c195490ad22aec0bc950501f64a6c43b87f7022e2af20a4c277050209fc48e927d123e4c2c56283610efa069427d814914ce1cac36f8ab90a761a6ca07870d2ada2aba36fc77d04ee247493e891f26161cac3c88645156e15445df86392aa22af43858531281e157c447888b119e227436f94a2829313ec0d2879104fe0a041a0853f0abe222c44688290fd2230ca358709155e2af444f8ab901b61a6c0a482530e7d19f693e865f04ee1df4036891315262444551930b03460cf4a9d883910e619f454e93a714c21c3c54b84f50f851c3e93e8645152a190c3c195492a0a2a6233ec4fb2a3a23c48288a61152e14c4aa88a9a82270df413b811324fa1c3c3a88295135626b433e47518e1e0df4089927d04ee2444489867c8e1f0df4089827704fe0a0448e927d123e19f698586ad2a4d197e32f8aa1052a305a32fc28104fe2b0a089c37d022609ae1818bc8822754c4089416d91a2044e32f828104fa1d4438781130cbe0df4966828104fa19f417c84fb0f3606942a586450e520a0413e82770c7205b4ab883031502242c4878a7b14fa087408a80f904d51c3e1be848a84d71b241b080a928b6206446a88a104d63fa4372870f0e2207842ca92968227197c089828104fa1d42089c65f050209f4089877516e219f61818a5e8227197c1be848b04ee55c4322828104fa18e417c811306062a3a089c4fb0f3606942a583610a7e157c447888b104a233c414946b122e246c5528ab10d925444054889d0dca19f434c8112913f04c494d47098a7e1e6c67882532831197e1be865f259a0c0c384889f153e05b4abc8a9705222f0a470cfa704763eda32fc65f06fa1dd447089312a060c0c384493196e22de2470c2f904ee18e40cc848b0c8a55c44708a9d1846306c6068c110f221c342a8809f06be48f2470c30311c1239e29f92a92899238627d879b0332238453c8aa311ce2a42470c29117962f045dd8bbd0a7e027c1af9228913f2a741488bc48e1329841488b6a82db1e6c0b6465f86fa556a0b6c4fb034a14f498a80db260e4b0c127888d02da1fa40a1448b86062a7a1bec647148e0df4a90837d148e0a5ca8d437d8cbe122c523837d0c8e193c32882770f063ef449889e925ce21b444f829503461e74567870929025524a848ae310eb0dbca82887510791c26323848b148e197c1be886d113e09dc4f4893125ce191c3be8775052a2b647de84fd0e122bac47088e38a1a1592384c79d052a1c249ec8a728e130cec06d85370e112386956817928e1227e32387e490db31bc14a8af08cbf197c13b86470916291c32786510f063ef446f893113d24b9c436829503462b3c57c953b107221cc46784fd2a0a2b8caa48ad92aa61b2417d950690db191c523848b0fcb01b4560465f8916291c1be864704ee336466d8c6f0f220cf414781a318020dbc41c88cf0cbe20944398647146628d49738651192e3364a828cc505f630c436480f92aea0bb232fccb326364fd4aa9448b85320a5c523837d0c8e193c32882770f0653d449889e9156e2afc3cc92e70916552427e85df0eba2aea245ca47052e0a64a7a837d157e122c32f93d914cd197e14b8299157213d413b864713d224c4973879911be1e0c0cc80db0cbe372c34a86872af651545538abb03ce54ca32fc29705322ae427a864711be194455b86390c3e109c32f93b089771f94374448b891609dc323956305320a5c523837d0c9e19443ba94f5156e2afc562862309762f54aae8abb07463ce225dca47052e0a642458ac504ee191c4f4893125ce0df455f956309751cae19b89a5155d12ee14b82991572188ca7a87752aba4cf42ef850d244a4ae429a8abc891709dc323956305320a5c52386510efa18e43c194f511be24c44f48ab7158a299c3cc92e70aa2188c1a0848b29ee1abc17d8aa706be1b2407c872b06ae0acc349954b08a22aec55e84e909751cae8de91b70d920d7c3be86390f0614e43958abd113e1144412950f0d25122e0cc834109ea036c34d854128962384471886d0fde122c0a2843b022a045c55794751579291e52386472a5e54b4523c647148e0c0c6024a478c8e291c18194fa949b09341258f1a948f191c14c829306fa194431c82f9148e4b4418183512a4a29ec60384fd084e188c32f4a4785320a4c3a8c30315110df632394f3148e0df45b2829716610df652394f30c8e548452394f304ee0a4c14b8431161a252c4a492e705f62c7c36485df0f3618e49c9837d0c3e188c0cf8b330ea22bfa523d4f30c8e291c5b2829914b5291e32394f32a5e1e6c32886470ab649bca798639053254ac17f85df149a1b249c9837d0c46067c52354f38c8e53cca9e95291f7954f6a7994f52a5353cc18186471809))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef2a82c60f07e1540e1d1891b29f717443c654f9a7be17daa7bc40110fe0ff2a79d3eb04f2194448d54af838209eaa51c1a7182d52060d3924098b3069c3d08e6124811e663cc8c58a8a30e241c285870af218dc1fd544fa24a45442428fcea85f15fc2fb4c65a85e0a54632542fa85e2ae257bc29515ed50be14b8ad898cb53dc6324c73a9ea31ca904d209225645b42448fd4a37712148934d278ae615f431b4aeb87462ace1d4805710152aa65fa85df17e52a6e895915908e63f52543c19b0682023c69345e18c1a18da0b4c7190bc22bb40b48305157917860b7871902d22af454d8aeb14aa1e6418182f9150e2aa42f091ba82df1df43b8867082d31c6454d871b15661df43b8870502ce19c4575416784fe0cbc10e87a10c7a059c133816902de50ba0b3c815255620ac41a831702ce4d6aa26ce4d2796216c40c544b8bd617c495254458f5e4982073c7ad0ce503862d284730186526a001c0e700060382a1ec5c90bf550ce10a814aa2fb030c060917ca8231714a6d5355a6aa3d8291fc387247d36ae2d18daaa7eb06aca19534385064d0a91dcf2f2475419e30f906686531c6c19453bf8da655ca9d8c7190a554e3631f938ca7271c74aa849a58e3e26929bdc71926d526862ea89a0a6c31c84a1e43d98a9a0f62206c55108192dfe0de8b7e90cf030c43351fb8cce47ea91fc5cd0b1d286e3cd855e92c748fc50d8962a47f48fc4ad84e9142948fe27d84e112a5325e5c08c96a47748ec61b923f047e3d8a99ed23d20794c6e2e285ab0bf543de7a690f71f1e08fc83d4b819702096c12282571e392e065c08f2104823cfa5c0c2591701194e2e28652a00330ec7fe847f08ca400298ad03d219208f488c50a1a0ae3dd411f90dc98c340f48b1820121412e2e6318b8b0a663182277c4ef12bd4c1e97683fca60b1df43c184d3030614a2916d0790a1d435e11f90d6812704ec0728005012530469168c112609074e2d981d2a41348247ed84831f9148262438485226147ae8fb9209077e47aa87bcf4d21ed4b4e2e781f28cc319846115017a02e428a7a6cf4d04824dea7a6cf27048e409265cc2551e9930de91d8241247d2e06123825b203d22f65c08c368cc322f43304c17982e4d6a2f1c5e50bc632e26dac1a31b694b0e35f86b50a21305e45e8c16a0ff41fc7da847521194aa6954830aa55b257c50c84e314654aa617882e0a52f168c8b952898b9e07d2926d17309123f6291ed0c904824592851d0a325a64032851c20d03fe428a916d30508ea122489351238cf21a8a835d06b22464492835d12320d53e167c2912ea2470ee41e29122a457489452f5229a14207fc81e5225879e0f24892520fa26e0efc8b151fb8b8a47b62d385faa387433488e823d208146668cc91c1a2a646de1e59124a3330f441e2912ca2eb0bdc18550e3a07a08348b150b58d7a1ab498547518ea2139427b8bf8a0f30c2c15d95329807300c27b84f9162d300e58984fd1805404e83c8207041a404a83cd07903fe42d25efd0e307a22f7a880d10107a252ba880d199078a46b287ad14f07a2458a877c26f10ed439e8a783c52251430683290e7047a466a58fc691163d42fe2cf81cca0cf16748335077a3720f2c8cd4c37986e2e32835c3b322654066926824d1f1e092c9264ed3a07209647ac4dc59da637127dec3c922593e9e82090cd048245ba7c2d0bf048240ca79cd0350482430278dd155218a090481c43b18762303489683ad22750ec689291330762454a77fc4bf0a113b4e91590cf047a410a762d0bd048e447a5e0c243245a433a489cbc11225371685e911f048240c266dc829286930de19a8c3699b306fc0e7802486530d2c1944cb58a22329ea08850e94f720b440b8e4c922729ec4894c979eee437c11f90588dcf1e74373837297070cec1978b8298df08747264c598bbe1992618c7830b9a54e448d4b61822e14cc6e24b47a19a3d8411f904089e31df43c1958489d713ac3848b4709e22d82611c7a106e5306e2688916982f1e843314c11a5123f42606c3b70786448a603c3b31f092f7e1e290e497ab43541e290d6979706ac3d18563253250aa5c0c33b065e2e02330c7a10cc12f263d08661117a4d6a5e1d3112aee4bd25e0ca7b034606745834bbd8a22113c28747f18e1a04543f8873c8dd713543754bbb94ca2b12373cc350dcd2de617d891483cb10a45cd405380a607925b5c5d91fd12d962a0936094cb29945338339155d1bae375891694cb0ccc19f8a6496a70e9c2694b4b91861cda5a1c15703652c7e069845c963710948ba4af182f215a2571c39f00bd242e333890a959f10945694ab198b22afa384c4fd0e112a961dc906a95471b245484aa1a3863bfa157c2af0d252a661c4838507fd2a5e51b84f912c52a562c185890ca50dbe3ce836e95271afc3a94a918f3a41da547c79d29f129f622784ce948f291c1e883b923f529ee0d5819f034a2bfa53cca7909ce13f42798ca694f32d0c5a584d916a5297e8e091c9076647b2523d20f077e47b251ad1c90796483a4d6d415122d26ae2d4955c926316acaae491b8b9a0e8a48bd44528a11baea0186ea92272cb40cc8b8c921f3b142758ed29217169caae472b8f161df43c487750e5523c603f807d03292356020809891432a242128a80913f015c1d348778c2a08ba435c2032032) (ReplayFast.packedGroup 6 0x8746f844518a9e152c50a8551190e153465e8a170efa3ad4228852480d30f1403480711cde352472883db05b2214c6c48807217d2bc63d48af0914b229477188831d0e358c452c88309aa0f442b6843909fe140c6698b59114a35a47068db11c3e4bf42fb857d16462b4270fc4390a06334c2b683d109aa220c27f8b59114a35a47068db10aa24e9c3d9856902f2501c29585270e4210ec25f8b23167e2e7c65080db0a82353474083ad1d3d3836405841b02fa0e742b487b30bed229621c856d07a2220c27f850319a622946b44db18aa215346d848a5aaba242c32a81131c1a389c2cd88a50e5e387a5acc54928e235a40be8b591da23a9c4054ed18aa21534565806d16712bc657893b09d47106c40584bf073a0614296871d8e3a1c842c74cd389fe56542a88eb119a53a2e322880a9cef168c2368733224529561e28e849107220c52a83e51ac7153c2a88b3700da2b22441ca5507ca15b421c85510a923a8c4418e7709fe140c5ac8c811942358c241846d090e15043978d4d173e3a2c9d38d272a55358e751855114aa0f9473b850313fe13fc640888307d615b421c854919de358c7688e630f662b4273bc8831d4629541f283eb0ada10e42a885490a9627e464c85010df631f473b8cef1cc63b446b1c47108ea3a0499d8d629cc70e247314e778aa2152c52a83e51d4632642808c7d11061bec4fc83eb071215b421c8549090611b42438d4d19d239dc731c52108a6398a441cea314aa0f941e8856d08723bd4441956b0aa2140c6b48c809d4729541e8856d08723bc477a8ea311070f44230844b11063b52ab5c5510a9635a463e4ef194aa3bc42a583e50aa24bfe59d806d15993bc652a83e507d60e2426a855109fe2c8c669cb3500da2b1a591c56d0dba0f4421c869b2b362c8a5acd4710f521c640bf956b29f12c8e2a8854916822534a3887a90e32381c0bf878d2a4e53e252ac4d507a215b421c85510a9a05ac7718ef11e16234497f959519a62ce45ad8b2b2b3e1a6c5ae82fb14aa2c8c21a8aa316b20cb4319875699a75674ad04aed99a610d457655a18a9a01b4576559f8bfe17f42e490e4ab3b0f4421c959b877234b425dc76b02d605d43b084ba9a5b121c23a8d2d1d3d565627f854d168a01b456a52ff9dc63c2c27f83d10ada10e477a8ea39ad2220c76a84bf07723a8a929cea3075a3a12441c3d10872220c2208f0110ca0fcc1fb88451d0a347c2d080349e1715342a58f0796ae152c2a6806d15d13bf623085109de33b8c1e8856d087215342a585010a0632ac3808d689ab310d45744d4da67635641dc84bf1a9935a677a8483090e3a14a478d689dc715342a78adf95be01b45a74eddaaba17dc2e484209d731e0c20a84d29d4f1914aae4e918aa215342a58c8f09fe31ea731d3df0b1d1b7e00586de9c0f171c369858e9b63324c34d8c949b4b011424a83969ae30edc735486980820e5a428c7af0ac901ee2a8854d00f618241f1456d887221a42d585b10ada0f44780456d8b7216ac1e88da70b6215dc2ba83910ada0fd46d2456d9d660f6c4288865110a095c7318d711daa3bd4200856d090e09046b48df125fe4d8c6f94da584b2347a6b8c54d0a9e19e4220844908ea03146b482c31c8d229630283db114a189a696ced1097e3b8a1eec5510a9a0f722b6c54d0a9615b2220c54d0a9e19e42204869878a21a41e88e84910715342a7867908da34b444184409a5b15342a5872f08da150a434c3c50b5a36242d38e8b049a381a430c8870a8521762418ee28adb1cbc2a1444380fa020c40543db8aa2153430283da87bb01d41ee443988720f147484439ab2a35c41e883b9079e3c1c7538ef10b561724929800900820ea469684bf01723b7421c844308de3bf221cd5951ae216ac92980471b62010469685510a9621a44308863100e217442784390caa17ec0fd82591e1638d41f9856d1dfa369475c52538a9a152c1cb925308c21234ace8d2ca4a7566c78585510a9a0e5c1fa8461091a3ae476e860507b6494c221559d9dfa3b7409d844311061512221c54d0a9e030c221559b8aa215342a585b107f20e5c69683f308c23bf475c813b00ea15141ee884d110156662108c84ab2f1ecc2b2559587a20f141e78f071d224cec77855938c0a0f829a6c1ab2699550614a954098c30174630559186aa1d5aa80c5ef0bd2163a872c7b30c8a15a40be8420a1c343841df90e4a0db54048364c618baa0e9a102c20518c1563e36b84d0ab1b0e2c227931ea8370c74a0d558b8c8e49acab6d56d04e956162be85750bf953bea77926aaaf309d492c80af03ed55de00980ab03ee49aaabac39b192955ce34686890f1955c6369878d0d1a134aab6c0ab0461559e97885c9113e017493555658b9607daaadc5cb2aa20c040fb55538d061a043c65551842a4c3aaa5c19b0682023c0a355498e3a5592aa0c1a7067a4902a9ec0eb01e24c7aa97c0e901de4c7a134c7ad250d02a6054826896c30cfc5b0552d8c7e075c46c552b8b4e17da367c6cf0d9a163a374c6c709d21ba2a94c29f1845519e3d986729dcb03ec363879d06e620e43f18873119e3b94a3384750dc912f607d84e9097954963cf81a9086e158aa8dc15d011a01e2a87c6d109a132761a48c9caa13297c52395078082527a894c0ef012e058a7decfbd22c60f2c8944fbd87a6)) (q (ReplayFast.packedGroup 6 0x10661b98c350dc50f0620c8021030a4d9c75881910a92009caa98461087213ac36185110b6a16a41e08e7a887310641f2841b073a0e1c01081910a92009caa984610da21e3439084511a5a0f9425f83a0883300840c58461004e1e0c326864908321344269838b0d0a10e437a845103bd10e63c180210316106426980270d0a061423093670d860f6e2da83da804310e40108efd08721be401340219d6200820b4c3d1151d01ee2a093f116c90086062843908c2009c03d8021101610743248645070e12fc224816908a316d41cb800f0b1d05a6013850313560f440b444498c92009c2a6854b144248fc1eec5b5014716bc1fd4021871201ec062843908c2009c2b680a308ba12fc01084211d6a0f6e2d481de8147009c230807b018a15b405142258b521b0a062c64d073a1082051c43900f6028c1128421073a0312112c0270c8a10544d581dfa4a60f0c6b8416983be3a12062c3d108721084262846100f6028c013854d0a9203146748e8502d21e32062c43908421314062846100f6028c013854d0a9203743c6816903bf3b542358ef482d3185c1c485a90bee4c04361858f26821d040b4806d12ad03760bf8568818b118421c807b0a22028e1c480270a9a152c2818a21014610841ce83e70d6e163a051ca2107121adc75a407b8872009c03d86a90a9a009c34286870cee15242a783db145228ac5ad84512aa60da41b3836519f6531c6768ce719c60f746108c2f189a077c062844901ba089405144518a9a152c66780270d0a11421edc0270d0a11842a483db0a220f74aa984519d7205ec2b443dd85ae33821edc4d508c214441ed80270ed615349b78b050d5a2d746d788d116550f6e06d854d00da4dbc537407b8872107c4058645004e15dca0880270d0a1a1c33b83d10a9a153c7598e471daa03142248863109e0f6c03d83dd1e0237c4a168d1e8873009c2a6854f0a9610e422887830c92194442e86770d0e1a1464c84cf082a05ec9308b5709e63ab47668e41018a1124431884f00f60f746f58d371a3921763c1864908c2009ca8c8d2d0b6a0e5c007923e88a31184013854910161084228839d1a5a15b61c485b5072e003c441443988724912228d5530d0a1a040c684ce887315b401384510d0a1e0ca0186490c9a10e42c7456d804e16d4296c5a915c10f061e183c11dcd11463c1852d193110e6322854b1d6228cc21a892a804f009c22885650ada009c452845114161dcc5ac89fb0f6610e42a8885d18fe10d4563456d804e22942288a0b0ee62d644fd856d072e00242b3817b09a22c8c1d34b5996b25082505c02708a215442a789fb0aca1ecc6448435159127ee2288eb11149217642e847d08f23a0242ec85d1cf511460138451079e0ee474d44518a961544228854f190e009c5918a0b13f61b4ca9c4b23804e0f442e48b2293f7152c2a8845113f627e42a78c87114a15b438e858f1416334e1f5852494170e9c00488a5004e15b422583971a59114666988a508a2114c225838b004e15b45058d31072e0f940078eb5083534c66988e7b075a3a6a698c3b5078239aa505c8a507ca11441ce8cd3114a114c225838b0ada282c1cb800f1a4b3ad438e93fc94170f3c0138d2488a3009c69688a507ca282c01383d10ada0f3c77385c908a1282e2a7854b141511461d4800900ae0e5c228880a99a722941f28cd29a5b0f3c692c3c51cf5334e1d088a48a5b1df420a9479099d105e0c284170a59326626684cb03161e0c2104c3f899e2d660bd8566897713f425d4b3b8f521592452cf0b004e15b42a8854d0a9e22942b285670eea1ebc3d9817b167617dc2e4958f2b312cee01383d116470f3c7734ae187a23b9c1e08e84914b009c0be856691070f9c2c74027914a009c78547f1883610743c180698316134a013c883114a009c3f880689417106c3228ae1086a33123f8c46107423bfc34cc41b083a1df49f643a18a4a149c3be93fa80d3009c23088a511060f442b684390aa2153c2a58c8713f227ec1d08c9b0d363264368956b00d21494293871d030617242694069887215b41e8854f0a9615444528c87004e0e8464d869b19321184ab58b3b1106135421d845300d235341dc8d2c80d315442a59363187e27ec4fc806917364dac390950124dd01a62a080db00d11106098938a80d305ac3b0833900d21fc21d0c8a5004e220c1e8856d08721c64292852b030e11842a7854b0aa2321c22984c10e3227ec4fc85492ad617cc37d874f24e21e32013c8a5110615442a7854b004e0e842208c8718fa326c2258d24888322942a7854b16460e8401388a5110615b42a586990a02110234cca09141632dc751871919a5110644188a5074217cc220880b030a149a220c3a1114a17cc4418d30874322947854027914a15342a580271e0d04ae7f492672a21009e2b68883114a2d641e884390aa2152c6a489f918fa27ec280844b16763264038869917d2149c2928183025e04ac3bd871d09a60e842e4802519b23b546d38027088252e40e64d4991062d646a4880b0836061425f85269a93220c5ac877d1a92112c2924d498efa15b444188a516b2152c5048a0b19a73ad42298524983f1cf430f83fe96b322942a7854b164732942a7854b114a220c2a88c87083e307c2a68cbd07a215b4228880b083602b405883a90afa17249b18c490466) (ReplayFast.packedGroup 6 0x1a5401080a306e601ec6428e910a062ce4649816905422e620b4c55100f600842a68b3900e22f9c0b4830318ad05a605183730a9e1534010855100f6321428193d9192a324c0b5841680f7028c468841906e6008401386950ed615440b581750ec210e4281807b16523174629816905422e220b4c0a306e610e4281841902d2009a03dc0a306e610e42818419004e01ec0b4d3d926de049c34187710a521b0c25f83da80f7028c1b984390a06106401080270d2a1dac3b4855102e205ac0ba876103be05a46408b9f00f62cfa0b4c0210aa205ac0b48ba1082f105c46b83c1907e54ea0b4c0a306e6140c20c84d50042009c3b5855107822cd4641833f02d10f0634a876b0ed215440b8816b02ea1d8403d8daf168101ee03d83c083bf152405187a906e610e4a38817924ca13043358af10712106401080270aa2112422a81df12ee29a485a84351739115601080270aa227bc56390b508a310d463f44498042009c2a8894d14a242d421a8b3c83bf028c1b984390a0615243d4947102f24994260866b0226009c35e84550832036c2248373014651c40bc9265097e05fc57883eb0f52140c01085510a92077c2ec8e63097627fa224c2211a7510e605188d108320dcc01080270d2a1da42a8817102d61d842a789f313e231e462a850d0f5e1bd49b78b3715922e5c21a807b1912323485a8e3888330dcc0518021004e13fc24c844908720f762e483a28783320c1508ca086e7028c0138d2d06e62cec2da85670aca05e43d783c107431a1424986c286e71544010854d014615ac62b80270d2a1da40b58761265a15945cc87af0f661ea45658c931922325414f833f06e60e8493d43c18a521dc42b242a181b613d4a9a4221808a03da051c0210aa2152c97f402181464e6c01040a381460884010854d0a960f041508cd10f561e9c63583a119990a861e08221082e235c41f88cb1046028c01087710a9a05ac0ba854b07ba31ac150836e87bb00842a6854b0f6a188c66643c18442105c0518021004e1a543b4854d02ea1d842a583dd078233321eec7a70f6a33441ee8c6a882f009c34a876b0ec21b941e686e287bb1dc446588cd1046230c39c82a1865a0cfc1998bb3189648c4ab082a1278630b21e0c54d0a963562051c22100421db42a6816b0a9e1ecc3db80a318ce32fc1d085df052e1982051c0210f521ecc11086dd01461dcc01383c10d8613fc1ee8d3115c20e742fb43dd89fe124c61f43c1804e16d42d484388743009c34a876b02d61d8432b865b083108861108021004e15342a586f3199d088601087af0a9a1ecc57640a38042153405183a10f5e1ecc576802107421ea43d7802707821a5434380a30f6e135411095950f6615fc2bb85f70a9a0f74595806d15790f76342854d082e33541ee8b5c882f1dac3b086950dca235c41f816b067a0dba1eec5df09763b542378ef484431dac2a6816b0ec2153c6618c671982105c11043c180420e843d987af01460f041ee44178a9a153c196833f06662eb49188c4687bb153c2a685770afe2d3c2a7854d197e33042fb84fd0bbe3b9a1e0c0210742009c3428773187d0e8678580a3804e1a1401087750ee20f9420d8417101501a603484208043009c35b83dd073a0e841e0854b0a9a028c510802119561abc51183e70d82163a1eec54d0042152c1e080a31956009c35783c10d6e028c2a680210a9632ac1ee83a11442288c0138eb50842062c1f3858f0dae5174ac743dd87b6009a1d0c3c10a9615340518a2114461adc01383dd07421fc420d86851d690e861e080a30a9a00842a58cab004e1abc1e080a307ba152c2a68a2114463ad41d043dd87ba009a1d0c54b01460f042a686b7073a2884511802715d210d466688630b1e18ac93640a38d6e0f0401080270a960f941d0869907161a14225839d097e282429693fd0e421c7422880a28a5b009c324923f08a214b235bc0210782152c2a78ca5142a285c2a68cbd004e1adcaa483e50742124c1fd85af1a491ade2a6854b0a9e32f41f2854d0a96153c65e802707421a6424784930b922b821e0c0210a9a15941e084ff0d6e3ac456a46b78782159427f80210a9a3ac40368b44878315342a78eb115bd00861e080210d6e1b7423088e28d6f0f0436e802108c2009c2a6854f0a9632f435b87c7175e1a0c36185b50b5e0f941fd46838d061a148fa47c78a9e152c66484610a92150467787c70c8a554c43186c28f8f153c2a5854d197a1da40b8816b198a332434a83e526ca0e84624868506721b0c42e85b50f8d21769fc92e28d6f0084013854d0a96153c65e871908c20f94a86868507411aa60988725064d0f0601083c1198e009c2a7854b0a9a32f434a876902d61d8435b86b5060a332463486a910ba239441f88b890bb118439c861f07ca0fec43484008d53153c2a5833d19910f0675883c08cd71c6406e878c80f70cfc03d43c19dc60086230802102fa062c0c883c10d5215a4013854d0a92152c5118a2115d2333c3688435199a1914aa9878d10ba1bd433585af0c1a163c1ce81df07e6106a42ec6d1004e133c22e800d275634b2354c54d0a960f0401086a915d211840138435199a191442e88638b5e16a4335485d83221524013854d0a962ba421a8ccd0c8a554c36e93510d851aa6010856d82fa15a2224c3c5077239aa21cc3d114a9))) (q (q (ReplayFast.packedGroup 6 0xb6c0d2953b123e0d3c616812519aa188c667873b066e4f1c4ea42db988e2564385873b066e0cf44a3891f024a30b206dc0db01e6136462387950d2a0b6c2988a2d12b20694011838707165154abd8a13135e26e216dc023003e161c7f3834905b60d3c1188fb5123e3f0411a930289b3311c3ca86950046007c2c38337067a006448f822f185a04944e789470e1614c40d28fc10abe0914206cb4b1119036e06d849d05a210320b8c02302e2503c0d28938881b1e542ad838707120e2c26c8fe11fbe350c7f28fe70a7e261c49c94070a4a06940888183030a1dec382877d09a6108c4bf840d12f113663ca86950ab6008c26c8a3d068224e44c181a50e16157c44688c30e6e09447ea44d98f2a008c1c3838907161104a03852503061dec2698579067224e44c684d912fd15e63ca802313b2251c4e584d98d8e03ec0d29534835b0d0419b897281b73244011c387071613540119403099a1dcc0bd92611471008e26a858b0af2161c2c08cc509b2254c50b802328e606b450e84f51409008e26a83850716008c6dd84a0804713644bf85870b0215e42c5895300460e14008838b140a03dc06d8fff1fea118c7f844d989aa336c35c84d899b7139c2728964998b162c2bc85870b02137c6624cd58e6e333e386870b139d31ae1cd938c92a31e84145866489b3139c26c8950947313546358ccf09f213f451c4ccf89aa31ac4ae84f712c9331e3d89326998b13e44a94cc1852a023c68b4cbfa1f64cf265eccbd1e8e092c8644cbd846a08fc7ae4c9983121e3264ac5a52401324e18682a89533023454c43e3824a0c8a003c00710a60f8a648c385070e297a644c2091e09014e2e18052943f401c239921e938327044d78a1e894714fc29884a2990b094c0468c378c3e30da640cf570a2a3d6a63fc4d5200131ce1c38389189128f64c38a3d1321252e04c923a92530bd40fb49098fda36fa472c2cd2475128e4848c471251006648f8019129506b61c2838b01e6128a00cc30300321604472801f248606140d6858716e20d3c77b8775246208c413a4a3d98e628f235cc38507161ae42504c7992de26bc4bf4c738a6628c2511c7ab068e55bc97a4987930e14e429f8a22930f261c298898298d71b44a014c6981e612a2633d3a71297007c1c28011071202641fe491f923e01b44a54c5d870e0e1477c4c55870e0e24322842298a718cc1c2957e8eb3314c3ac908a98a708f412b90fe989b087461f4c498c8a106a623c127280d30fe9ee938f1c9930d60599256985f0484074815e985b06b41a7815e9843547c8294b6596ca2a225f3cb3927892f0617e85fe8a431e342908badaae611725cfc6710ce6172498b42ab85560bda5cec63724752e5e199948296eb182c306878c96cb0a545ee4b5b91e2551a576caed06f52d6613693d31a412d5e19d8a76969f4b9c2c7861124b12cf6561828f1519218e4318fb29673506c1bb878c966f1a1422e4a7d8da229f2358c6a70d62163a59ac17d24b12cc61f3861c95ef31cca7a8af696573fdc23c8ff487570eac2be83f0965309e49358b2384ee558a56fc61115bd2c1655f84e115752bb60be827895c31e9c33948678ee61e0c339446988d2219a56fcd21045a021413c4ac98c6619c252dc6111be5295631987a72655294619692e923a62f0246dc32d11b60924a6748db91b6410c12a8f628db71b6ca994a2b8f524982514c5ef0d9d282e2bf85770bed27fe0fb929d00aa49624fdc33126b927ce08a8339028d27be322839f08410b264f78e3f05920afc6ae42c993e6397477089ef1c7e52a476587810ef205fc0c380d7027a11bc0af89fb1b3a0b247778753094a342a4fdc9ef1c7e52a47658ee108de27cc72e813d018600dc07287dd118a39dc1608eee93df27ec6ce82d313e639740bf81871aba3b840af813d13fe37a4a5094a713de3baa4ffccfb06ca0da470c830f04c62dd24fdc9f31cba095c11e8eeb294237a24f9c9fb1a360b346ce89f3059a36744fd82591a3527eea538de9059a367411a8e1893e73baca50823f1bd127be12d8d1a92af155c9e648e585f207da471c57f0aee17f245cc8b916620a5452d48b994b60a4445c48cd889651d2465c68b057122e61818b168fef0d7c07c87f6914b11ec23c8fda910733ec1018d7c90c7218c243847b2111218e8468481210521763cb81170a72345a411c33126ba0454a1847f1901e205218ac76506291f1e140809d01791ee638f95548f6f349c964476ba5a64a7433947698c461c3410e873928264b3a3b0c79f2a4a10dc9e046f383364e52371c1a31dc91b067d581948d6f0ff4a8284048d07160c2bd85f68cd7336c41a459d8b3a165c2d092268cc31724a9545f98afa15d42fc465b8afa15d42fb4649838652ba2a7c3690f66191c3c6452d8a5a153ca53836529d9153e2968e891c0a08ec6ee452d9c0a14b4a5082371bb914b67028e4f2942377411a82cd1b0d12ee167807888ab1e2c0c8880a88931eb433844398dea4d2220cc63f2a8506ee76181bb00a20f6c1dc8ea083770f447614073837601cc3dc44178dea141a1edc5570ab20f721b9c5a31b8e448a150c0c308ea077e33c844682eb1ed433641718a7e067ca07416baa4a4a64a944169835e057a051c6d1099501ee1b4864f0f19009e98586728043153c3b0817502d615342a8876b004e) (ReplayFast.packedGroup 6 0x7140e19109061e43121adc30d06d61fc44a1888d013e06a40e081c3290a09cc3c186390efa06140c5941f137a1e8c1ad8841269a52ec41e84d510b6104c208839907ae13442958a19144a1b2c07e83d884d71d94189835f038a07040e1948524fe09cc3be826b13a51fc641f81c1038649fc4fe435f8f4620fc0e2829f06be4d3ca158649138a04c44fa85330a6225dcaa78a008c930a7c730435f907e0cb432489c5037e070c1af93db048a095c812435f837e070c121825520490c4e3f88765107e27e414e899f128628cc31d8551038a07040e1948504e624ac49c87830efa026c0c2941f065626ec4e882e706062792173c35f038a07040e1829f0f42069c88490c5213e0c4418982e505ce4aea4a1c1c1038649fa14ec7650382070c93f829c92832e5c6ca885689db13b4a91493f8f2e550214ec765107e0a7449f8939125e10b44fe493f8af6160c0fd81bf038217ec809429d8fe206fc0e08a3312560a7495189398fe21d9441f893f127224aa49fc7f10eca20fc21b842f13f124f69c4934f127310ac4904937838a070ca24492d925a28844c28537141124b649689810a5e25ea496c5330a7a281a48fca21130a045c68b4911865e0cec4b849058db61432473c06f00e2240a44bc9ed066e270a446c9e7065e274a42eca0712f6277c508808f10b919260e281c306460c940c2877d0c9121be282856490b30d0442e4857924e04c448c483f8166194432447f18eca07040e1948504e605f4a8b47e3837e070c91d857b0b1218da3f0cf59047e40e23b4c433269d1d96488806d127d1d8686b8f6e8e73561c82c4723837e070c39187250e6f3c8411c901e8e4b08d41258f3e8e4706fc0e194368e0f1c643a943158382426a176c31505d90e2e27e810e826304c41c546e9838a070c1a593108dcb13ec08746b9835e057234cc19f0a7e286a087c6c901f21f8c41288cf021e544437280d728c1165e5468a8509c22a222c5c4bf27d5161e19383230c3234da2c0d2cf0fe2097a25ec6e919fa12f22bcc5a50b2e41022afcfd3114a3f5226cc7830eea1c0a251cffd187631fc50f440d881a297a220c0010e3e1c8ca804423935201bc49a440d877a0f3c1e491be881714dc2a0853d19a10f0632280e6871707140e1872506550e260ce819b12390e1e1d4841a870b42ac1d990a8804710dc9dd4001804600021aec63f10ad000664880010e02317219fc08f0673087479d42db879643b20eec34b0ea506b631d8f6681a31dec3a9401f886e0a6433140018046000464840118f2a0cf498e92d52831000600880010a210046633838507120ff4a28801f00224f6404c400181a2314c0004171834a429a0a2c34507c5050e0d4876081b318fc42c400180020364496806d12b9036663380d1a5fa317200cc7b30ce100060a180d101b2000400c81ad123e051451680230a7e1e540cf855f111e233c41282f91372515c7f48207060626720a2c0230a7e1e540cf855f111a1fa41c2838707120e2c22084a9280e149406b811103061dec0a284d3067252dc4e5401980460064a8e891e80330064196853f0f2a008c0cf855f111a230c385873d0c3e045c54c88e680330dac00c81170e16008c29f8795033e157c44688c3003e161c1a0822f11ce1cf412982472179050e01180d101b214fc3ca819f0abe22343f4800112ca05c40a1895882e30e141c4838b0882251c2548339022a035c0a24143804614fc3ca819f0abe22343f4870b028605c45b0891f111e233c01182f90606250c7f485e5127905c604680230a7e1e540cf855f111a230c1c283890272307a0a1c53f00461e540cf855f111a1fa408b813526a6050c19f801902e2247a06cc001070a0e2c06c8c6912710366000838507160364634898c81b3069406887950002156c2a58023070a0e1c1c4838b03ba1f843f1886f111e53ac2af84a901e603644c38441280e149434c897303061dec4bc948b09a6102c25e897e83bb00041c3838b03ba26bc2ad80230a1e32420eec1a5070a0e2c254802301ae03cc08780f912dd036e2ad850e81a325a406d8a45034a00040118385071612a406b80f313224cc406840db870e0e2c07d80f9138103463cd8023070e0e244aa8a310d32280cabe89368003008c34a8001148a1e6c0689451126e31ccabe8a0281a3223c467879b00460e1c1c586e501a21b244e0400188c2036c16d8000835b008ca8e41719272250409c8303127a241414394251d06253c639896081b30e1c1c586c70d9231e2000c69501b20b5400040d98f2a156c2a58023070e0e241c5853f130e24e44c68441280e14940d289730222060c0c2877b0e0a1df41ae842309a625e44bf80fb0d8e03644b6801903ba54ea06cc63f1b0100063ca8023003e161c1c4838b0782006448f822f00020d043ac81ad1272187c22081a51306157c385840c80030e141c4838b02e21c14386870b0e0e14944e78a2d130625641a193e701b2465c8d391b10002111a1e0c02303564c741e0889685b7036c34a80d70f2a008c1c28389188e0b6c2988a2d12b20694251833d2a7620e441b88cf11860fec372861f0eca1ce2251cc470a621e5400c891f13620d3c6168163030a049404689cf09460cdc10e8769050230fc5138c5513ed0b6e06b879500460b6c2af81a9034a241216dcc470f2a223444b88c3107e)) (q (ReplayFast.packedGroup 6 0x220e4418f30911b092c1268f809107092c1268fa490e7030433d8b7e90df23dc47e885911fd21063be8672907f061c64c429f853e3162409c63d12a11fc638c874e8fc30a1ca9646cd8b5250421aec4df06b9104e366841286d711341b5476f8f5e21ba3b2c50114f91d7677488828eb302c44f7454f8aa6153a391d30d01351b96040941a8d07008470846018042379a277c0211a2512e6000826101364c7a049c0310125108e273875c81b3137c06c44138afe55321b5c57f2ad10d6e3428d52861f0d3c07e42e7843a0d244e8429b837e070c78d4205837e070c3f090c4828b18cc91d410fa03607fc84a40fd828a03f4966810e82d7047c300410f82d6043c04d81c3062a4f3a0b5c10f038a070c07e93110136246410289d302d6270c39187a1011a10d49c14205813607140e180fd26222464140829a821f0814197810e851307140e080f901f6264c36d8998821f05ac07e810f0f4e0a244f18633253d0a260b5810f0512279407e81bf038618cc3ab87590d7e0b9a144d3a7028908160e281c301fa4c4448c82051386026c144810f053706fc3198dc484d73cec11e8f1e840b043c9e38144821f051407e92cd021d05ae07e92cd0289043e209810f02d606fc0e0821882d70d6c4cb410f838a070c07e9311021e05ac183832f13ad05ae20981c5038603f4988816a821f081426a8413038a070c07e9311021e05ae1ad832f1329043e3ce809b037e09ac145816b1206068c6118839021e2de20b5c26b038a070c07e93110136069c14d816b277208744e8429b828a4f6407e426b828a03f404d892f05124f6425c42058826026c13081bf0382081410c8bc6840b108c0a280fd1bb2104c0df81c1040a279448e836b086e09ac80b899684d70bec13589b4840b06fc0e08219028a03f46ec81c503864c440df81c1053613bc1af82052192442c1878994853707140e180fd2622026c19789d11232265404e829a89df06fc0e090a31325108e0a280fd1bb2104c0e281c32622026c0df81c113a6279c25c89a30846075c102835f137912e6519895f03561e8c0df830705f64a5451f89bd0dca20e2209c145038a070c07e9311013609840df85d90d061ad417080f3060e0bf43808bc71bb2104c25c84ef065e279448e8997213a26d2277ca3309de283225cc09b13a224644ca89d3213a26ca209c1bf038640f411e90c886df069c5e441458eca07140e180fd26220dbc0a2891112e90dbe209836f0e45104e00e800f01310f8e3d4929e86df0cd40e281c301fa4c440a2891113850516968814485d3206440b817705d21dba1b5c7a30f361e7c4f38305147d098e4e1811512e905161318145038a070c07e9311013608744e8809b043a06fc00e800f06d608f412180991e3d0dae0e181bf1b8a071407e93110c66274c218911484c7051411b823504c505160a281c5038603f4988809b003a003c04c891908220a0479d4145838603f404d81bf003a003c04c8b81028a2614483836b13120dbc31981bf038632e4816436f81fa06fc0e18633192d0dae31e879f259e204c00f4145866a1c8a07ec01d001e0dbc1b5809b01fa08740e1836f028a42f418ac09b04fe0a0448e40fd813605143f889c304fe0c543cb83e306de15ec2c4883f0c6e4e9c4e883710a76104c41c883d138e049c43987d312321c8c04d81c5038202341fb938327ba149c295855d138a112c3bd877d2672106c4e4818b09720bdc07e89b2907f026c0a287f1138609fc0df81c31b890f8e04d81450fe20f8c4e1827f06de446a1f1c36f0136070c10e90da87b30f8c29f83d88fe307140e18323024a0dbc3b2c01d001e0daa1f1c9810a6226121ecc53914410dbe18a8145038a070c19e8341112e0f8c4ba4315828a07140e189ed062a0cbc19d89db07c6263a18ac09b028a27b413f81c306de26a418a81d7137e0f649e789da862b026c0a289ed04fe0c521b7c14513da06fc17d830706dd1b2e382870b0e1a05b2324d42b290224aa175c835255620f41b0809d034e2364175817687171e5ca4093b5120d098e04d81bf0382070c818901f04c6403a1b7c9bf12ce290c0d1879d06de0e2c41c463985f626d227dc1ff205d108e0e281c10386425418790988827276c29889cc850b0a140ce93a487b307140e081c3064a0c8c3bd9512828b0c0c04d81bf0af616240e1930d028a18dc6e241458846104c037814507b1104e473890c882325c40478918828b07140e18341066e26540a2896a87b3007400793c706d70264391435f8b1a07142bd85890382160c36d82fd12c50d6e0df81c1202d0c4e0df801d0386003c4a5429d8962249204dc7650626026c49c87f1085a250c497409b86260a743b2809b038a07040e1948524fe09cc48686390efa24bc0c2832b060624640df81c3123a06ac14b832f218a40e41208c1685cf14bc4ef409b81360a743b281c10386521493f82730eea05f4173899706f606fc2bd801d0b12070c0078b7106a202645ce42e78eca026ca428783283e070c0e0877d0f121dd493f8369037e15ec17389b5061253e410c42e78eca0c4c04d81c3038249fc18189e70f3e09ae0df81c1060e25244f584fb29d6223c10c88cf16d5026e189854b0eca20fc0e081c30f4609ac1ad829f06be50ac324948504e61e0c31c809b283e0b9c4db435f8eca0c4c135835b053e) (q (ReplayFast.packedGroup 6 0x1e644e489d70b761b44281878d0e325462174c09b0de6270a14ec09b013a03f419687a112fd05b6054816d03ae026c04e80fd065a023ca4386e9068627b20ebc1350caa03f4196809b037e00740e1800f126a0d1c04c89e9123a30dc9c0416d826202a40b6809b015218f4146809d0fa905b63c980fd065a026c493870b0a72188c45988ee8153026c14e81d70152262438680fd065a0bac188816d12ee25d414089ca82db06a407e832d01360ba4140808f0f8e1f44448883b1b9a50ac4f689c30e3605b2188c09b013a03f419689d1130a27940478131033625fc3e38a210f1e1e5c3ce87cf022e28ec51b87e90e36051c319892d0d661d3a175c29d03ae02a438680fd01360bac4e88985011e04c41a3819b0f8e288451d87cf022e0f643f4954a85d70074054800f0132026c14e81d701fa0cb40df81c303520bac4b8828102620d1c4c0898f186e4b5a175c1a901fa026c174808f0f8e1f444488dcd05d60d444ed42eb81fa04c41a38a2e85d306a407e832d0136023c48487c6853b075c054870d01fa241c49589190262249c299834301fa0cb418a934f1239075e05481bf003a070c0078099111e0074054800f01321c3404d82eb05d20a740eb8985043a29eca3541d78136087404d8e4d03ae2062175c0a90e1a03f4196809b120e2484495819f022a0874a268e4d07ae206440a889310b6516c415938d273a1d6c38287130ac2158c493853d09661494491844b12490ba6054870d01360ba44fc8985043a066c0478e4d271e1f1a174c09b013a0074054800f013203f419682e905d625dc4ee87a312fd0bae07e832d0136087461f8e4d011e4aac9ab897485d303f404d8351053a26f44c7429d8136070c19f8976815303f41a780a883af026c3ca889310b6271cabe40a99366262438680fd065a026c0548921125624742a8863f0f462f2ca15934f107a20d442d93cb271a0f5c0a289350a7614c44918927024e04c4293891908960a74a45414581fa026c1a6937b12324fd449340a981fa026c05480d9028a28ec4fc834d13a20874a268e4d07ae20549bd882b286a28820a2c09b01fa0cb40df81c30f464e0c04681d7028a28020ebc09b01fa0cb44e540d981fa0cb404d89dd13da0d344e1821d289a39341eb881526f620ac9bc89e28153026c0e281c103ae0ba40d48795015227744da86db01b22782054c0fd065a07140e08bcb28564d3c41e88350a62216c95580a9136e1b6c4a684e313e102a604d81bf03824f2c9c68e4d015252c442987c52546014a174c0fd065a026c0e281c113ca27e44dd87970db6520450a883d10b631aa0ebc0fd065a026c1b081d713ca27e43cb85510c7e4e0ca40883d106a20dc42d92ab11864f2c72687e1133e0ba44e8893702621c145108247113a506428c82ea85d306fc0e0948b0d9228dc2fa821883af026c07e832d03ae2f2ca15883d10b6271c27c894c83af06a407e832d013627740eb89c30262278ca3692d71116224495587d11c9a091c9ee41d7813618fc36587950352152c04e8361038a07040e1881b13d60c1c4cb81d70fc2425484c831105d1206e04d863f0d961e542a583610d9223ac40d8c6e93670c3c18a49898e1a026c49789b313120a0407e89b9069e279a4dcca3313fa26e452080fd065a026c5e5942b269e20f429d853110b6283451293cb024e0f5c293844b255926e607e832d01360d4c1a689e713a650ac10e8e309367026c497870d146627f407e832d136626e452089c113ce272e5e5942b107a216c4e3c3bd2719270607e809b068e274c4dec08f189926e60479424936724bc4afc28101351c3604d895f136624bc4dc8281148224bc4c4819b013603f419689bd144a04c44e9870d022a023c9ce94690f8d26f649789890136027407e832d022e1c2c29c89bd13ce1e5c4bf49bd81fa0cb404d834313a6023c9ce92a1105d26e64d9892f12be26240cd89fd01fa026c140808f0f8e1f349558e4d043a0d2c4e949b392be26cc0df801d0386003c04c863321ed26ce0df81c1136626e44868723254526e6181831512be0c0c4d989070712247449a80fd065a06fc00e81c3001e02641ab8131124e1c2c29c8f4d27491fb604d809d12ea27b44f1819b011e045c29c80bd0fda552a4d9c09b0502257c00e800f013208124d8d2ab048e39324afd3a7125e01b44af49a3a68624624cec09b0f8e4e443e989db117623ba4ccc0fd065a026c48e89e302d6270a4c9c18702fe546a4c8c5a70c6d263602d91ee930f14e45434983852e305a4bfc08f052a4d624bcc94f02b925ce044861b045d25be35a850c92db02c401249699342259620f8c60888f030c2234963a3b60f14908405f8b06172c2e4805f0049258662f8c2b17262c6c63b437192ae0e8a13fc27f06e12576342849325e517362e694fa800300045a746b180021ac24acc001281125560008a288e3b000438e49538002381a013c001004d2546000953c929f00049ea494b8002512a367c0010d9d251e000952e92870004a804939800242d2488c00119b123fe0008eb491fb000498448f780024e5a473c0012525236600092e6919f000499148c980024c2a44bc001119120e600092be904b000495240ff800203fa081c0010205009600080248b1f00042c742ed907220d4412882905d9223e44782352751223e81282391e4d) (ReplayFast.packedGroup 6 0x78443940bd802e0234181891d0f2e008c07e832d037e070c9d38eb1120e0e2c49388370e1614e4461816a802f0c0c48e8023002e24ac9d38eb1120e2164493401786062474011864501fa0cb404d879504fe06ac41e88371126203c461801712661eb42fa928b0c3e097c4a0821d0a62215a00bc1ab004603f419680170b0613b427b892326061a642988907028a249a033c06106061ca401180fd00ce036405e812706ae04c41ec412781fa0d2432281a10f2e069c07e832d248220d441486450136049c0b69383011a08120d8c80b030a05f40ae80f329ed05b60b684331441049e0d3809b013a03f419680170af6160c00783e5024e149c20d83a9089653dc1cb808d07f64e0c30f84330ebe27420d0c0170b062794298853b13c6277c0a2c3e5024e149c2258386817b019c06c80230136070c0a280bd02624e6c9cc8705034227944e1821d086643ca0d0c02301fa0cb40d393a50c3e49b205ec09b01fa0cb40d080bd0d9627944f183490f2a270c08f939d105e224c2198560834303f419681a10ed228820d0c1a70f2e03f41969241106a20a46ca834902da03f4196809b037e070c9c1808d1e9905b604d8433286a27420a2c0d901fa0cb40a289750ed226120a2c0fd0e520d5c098814513ca10cc3f64145811e04c404d809d01fa0cb43cb897f0866247a06cc023003a003c9d380990f663ac49d3864501b225d44f181170a72552c3f3887926d20f5c2b6880a81b303f43948357065a07140df81c3034e1e5c9208837118603644c08145198205ac0888705065505ae61b873c828b1ecc39480fd065a005c2c1854121ca159497c885c81b3069c3cb80fd065a1ecc00b858301b236544c3853521ca159497c897a81b306fc0e18c3680cf1ca401180fd065a026c0e281bf0af616240e1863724760c4c14d808d02b204d40338eb126de4b743c7893701b218f431189992086443c7ec916b101a0dbc06089cd0b3214d424b40d981fa0cb404d89e7144a274c0d3866b2481019e09a809b013a03f40e281bf0386019c4f38a330692069c4e9821d0ebe3efc80d90bb21961894060853b092d019e07e832d0136188c21b82e70b01018603380611351019e391890d013603f400e81c3001e1ba41aa899501320cfc4b54061921a24ec0d082890e46026c04e88f901fa0cb41b081bf036a070c06c896b069e0d244cb89950d0624fc10e883d106e431480d8177101e02e403080670236046412f81438f82201485f40d9921a06841448723013602741b080fd003a003c09a808f013213bc06c83430fea265206cc1350e5203f44cb835710b204c44cd40bd83422522054c16b0135008e01180a900da2532011c0a90852008a054c0fd0136248405e8935015203644838343123251ac10e882d102e3934181872281b30c3c054c143123a02f449a8921015224bc06c81ab02d9036648e879701b224640988937124e1dc43be81450a6205b69d3892a828b24743cb831501fa0cb49208837118651ec4a04143923a02f449a892101fa0cb404d890707120d5c18a81310716249c41a853910b226c46ca40bd9242008c05e8923028603f41968b3b28e22344481850509fe065c48e8933124a1e7443a40bd8046248405e8143884a24aa06cc0fd065a026c18a821d1c62490205ec0a9125e18cc230857b003a003c9ec839701321012054c023086a109c490402381fa0cb404d80a901b2051414680bd02da008a05ec28d0f3e18f442a888b116254941e98664804705140548023036238cc06c809b051a1e7c31e80bd117619941dd8142836303f404d8a0113ba0d4c1a389770de6271205ec1a90136027414680fd0fa602f40d88a0113ba0d4c04789768363224c0d89524828b008c07e8935028a0d4448e4145804624d449080d9013602a407e832d051650ac41e883510b64aac9e58e4d07ae051448381d70507087448c4023815203643cf854b013618f407e832d06c2008c4908283051624f45e5942b0356305c29d85310e5a135441e88351246249c44e885b0d8a4e341cc84b128822492141c09b123a0a0c4838dcd112222dc477402381b206a4054879f0136188c011808d0e5219543f141b1877a38ca0b6cbcb285605ae41d88b707a6204a06cc0d9013606c4054828d0caa15ec2c486370535036604d81b1013a02a4146816d04c2195454a80fd065a03641b18353068e1eac4c2897712e2154c0b5821d13025134967871907ae20643c6856b0a4a216c260934712f9036604d81b1013a02a4146863d01fa0cb40df81c301b22774a518c85290d03660d880a902da03f419680d9053e25d206cc729013602a414680fd065a0a7c06c41b182da02a432a80fd0136241c49081b1126a0d4c1a689e901b2246410e8167289a1c1438983d726d6249a0d8c655050627a40d8428381fa026c1a289a28363026c31e80fd065a24743118c170346240a0b6c09b04c202a432a8a95003a005c05a816d053a24844958919022a154c04d863d01fa0cb41419343043a24d4a268e4d0f520f5c40a92ab105620d4458831713f61d6c3828713123a198c49383630362187c292878d0ad61d3c260835a853b05b4054819b053a023c4ce429d815205b414e82e90f56005c2c183a706c6066c04d809d051a098432a8a950c7a163404786f30f8e27444e287cd0fa6154c42a88bb268e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c29d852f09ae2d7407c879b0f46335c1828c6c813f06240c0815f0282051c0b58ca91cb205b42988add0ab2320c04f81a903122d3407d92b10302057c06b877f0a923bdc07c83270ec6311408f865c82db1dfc0c4855519620cdc0bb8c4082d7051c72c814102da05ac0c0818902be1dfc2a983370336145429a81711886399464e419b8efe154c0c48555189605de15f832682db051c0c0818902be378475f4147828206040c4815f1bc2154c0a3816d1cb606840bb819b196d06862a9855519a2066e39982d71dbd05de2a985590a6a05ce64d842915e905b60a081470aa6155c2aa855902da323c6d18c8682db05040a3855302da10a456b4171831206040af8e570e660b5c75d416d828e05ac2a985550ab214d4992416b8aa6155c2aa8cc919a210f465b41478ab2051c2978531190610b456e41478aaa15640a1842d1a21050e56a853b15dd05060c0818902be37840b0808d0efe1ddc2a985590eaa1d4c30f83f70c660fe416f814124de050a0a2c5550ab24e7c63d41438aaa156472c8eab1ce63afc6cb851508d631ec6568ad504924f6a0a0c189030205843bf87770eaa0fe41fb815f1bc2154c2aa81411d5639cc75f851508d632aa0a0c77f0eee1d5431981318aa6156493741278efe1ddc549411b9bb6385a08cc119023639946c88ded1b59046e6128259022904666948cf91a32090428a8cae822b364c28a8d9a8223322c3808d5e821f3abc28a8ece8217212c1ea40f981f605c206fc27b03aa0bba06cc1ab130502f6255849f094102a62ca85991b6502960d188d3154607542ec8218813b2c9457e833315fd024631586310b1d019e216842f196501861b187b52ae5008e2e285ab12360e9c9df8e7e8043055c931401d842e475200bc0c308e61112007c5a109061cbc9d08894800f018407e80670042001c1a18944800f001c04d8023050e003c04680b90409003e00e809b043e019c030800700460a1c00b8091014a0274007401d800e026c0118287038a06fc0e084fb2131003e0338061000e026c011828701fa007400780a901320d244a240a9859e3c42052c06700c2001c04d8023050e03f400e800f128a0d2404c82d11ec9027606080070136008c14381bf003a06d40e0800f0cf60aa440f88210fba027404c813501be000c0e48487207d027678f8f35039607643fd409181fa23ec4808131069221ba033c00700d6008a030c0070046026c14381bf038601840ff932e80c3026c0e081c3043a4252011c021002e24d400381fb0e4603f4196809b037e00740e1800f043a246409883490686249c4838099123a1c2c29c8c370509008600381fb0e4606fc0e081c3021d005e00381fb0e46005c00380fd013606fc0e081c30dd20d540108970802f001c0fd809b037e07040e186e90e46005c48c8021843a043a00bc6e9003a04d40078099000e07ec391809b03860cfc00e8135001e026400381fb0e4606fc0e0841127ee07fc79a400781fa0cb404d8017004224d41a886e906aa247448c8907033a045418a8007105e20f49a2939c800f1fbc04d8067014202940b9802101fa005c49a8351062a0d5448386e91232045410e891d033a0074007809911ea018419681bf036a070c16882fb06da245441b82ed101e0a8c15280071e3a051c0a08f4f04be00dc97588ec800f008400b89350dd2246407e832d06aa241c08a809b06a224740ce831506da20d4414939d0e2250d4493806105f62454033817305da0a8c05080a5043a23d40118407036a070c048800707ca430a033c02101fa005c49a8351062a0d5448386e91232045404d821d123a0674030832d06c202f417d836d1206245441a80f9255605dc3b682668043257c04d809d00c2008c07e832d003a003c03383510dd20d5404c8119004225c410e80a9290220d4955882904ce50d43b38981273a04449b340a981fa0d543ce83071315008603080fd00ce0d443748355003a003c04c811901b2257c011811b015220f40108111022e4d9c4e64021811e026c04e80fd065a0d843f787d302824edc01081770216251208dc08f01fa019c1aa801d001e02644af809b03860ce208cc0d912be026c04e8361038a07040e1826312ea270c047821d017a340479e8f3302ee0b9431c40d9834e066c4ba4067802e03f403381a7033627b41a7898e80cf005c4af80fd00ce276c0988349068628bc4c78117011e15344f6809b013a03f41968361015220f43f781770282042c4b340a981fa0cb41b64067802e257c030802301fa02a408a811b023e04644c78a2f069e03644f6895f004603f41968a4100ce4d6a06cc0fd069e27b404d821d1202257c04e832d036a19149d38a3b285620d441b92ab101e099406c875f04ba00b4026814281b3003c04683e5036102a604d821d013a070c05e860101360d840bb80a905f626fa05ec09b043a03f41968819105e099c3b3939c815303e44b3406781fa0cb47588a3b086e02a45e5401780c2005c1818314802f01840338017125e1ca404d80fd0af616240e186370c460c4c86783490505005e181891d0046191439480fd001e005c04680bd01b2249c09883e503620d5a06cc0fd065a1e5c3248837118620f43f7892b035623d404d81c5037e07040e1870b27ea14c448c8941260649cc39d83490c420964123835f120e402c80e891516c2) (ReplayFast.packedGroup 6 0x154c2ab80d90956037e380850e81b31ddc3bf874f009607fc00f8391006e176423081cd100a200c40087dd115e229c06f80f90e5e3b6406c848d018219ec776949b1bde1a8207cc01f08c21e240c986a30d4a15bc33d86dd01b2189c12682410caa17dc2be82791c0637fca7e8dd681bf035c00f84610aa6155c0c081890ab20cb409e873302be2ee45d08bb116e6000c35282fb060e0c0c4b087a3084503662ab85551c96376c76c40a98cee19e424f8d9a811f3bec6c1404b9bf21ef4028806703261e2413c80d90096154c2ac926f1bed012e028877f0eee37e402583f90e9e023c0988d97049a3b1a047c5530ab2384c71486570e5e029a025c0510152007c23085570aaa023c6bf8d070402012c09d84970182030c08d8dfe811f37e4047824b0aa615649378d9681b338b46d9824b046a34bc6fd824d285a3c32033c7890326019c10b82d311d209e416a80df01f2014447482d3031206040ae877f0eee0f2c06c82cd0ea503e6033821711d20b5416981930f1209e406f82d3003e12a43c487770ce603ec07c82cd024d03ee2ab85550ab20fec67a80830b0a117c00a83ab1df103e601f8557030206242aa85b3059a18dc0af85850132006c22f40df80a237e43bf87770aa6156406f83f90e9e49bc7648e131d8e1cbc32c8af900da2d9a06fc5530aae06040c4855902ba49bc68a8e13027602dc5348a6d14c229c4539835d0bbe0a2c5318a750602299a06cc5530aaa3824686813b016e032e53b8a6f0a6229c2033c2d5059a019c0c4818105a6057c47487bd00a247541e5877f0eee1d4c7298e93027a1ccc1038b7280cf007c16982d500ce1c0400e84aa80cf1e140c782bd05ee0c2c3bb8181059a0dea00fc01f00ce03642a985570d6a141a033c0f900ce032c5a8409f86b23252033c067013e154c2aa8ba8819703ec06f80ca81f703ec0fd801f01b21ad42ff40fb81b21ddc31987890ce103e600f86b501b1037e942801f01be085c70d8d9f05a2092472f40df8aa6155c37b890e8197019c04f85530aaa2dbc5f8853317dd019e00f85530aae019c23784630196037c20b85b5291e357a06fc01f019616d4033846f1a69032e41880678efe03643bb80670eaa007c6f280cb1cf2121416e8d5a8197007c6f285b50196523c6ad40cb803e3794717843e80cf007c6f280d90aa61564319806724de3afa033c0d90c5a18cc00f874d013e037c3bf818908de118c235806701f2003400d80fb05be032c19382310222394c6c5823d1bbd04461fc808f00960f6ca718eaf1d82102474e40f988de11ac03380d90c66027c06f883107f2023c02583db044235546a884091a9d023e2a9855924de3452033c0d9003e1d3473283f707e6377c72982431a19007e06c877f0eee155c2aa85590e9e007ca8283f300361164033808f1dbe11ac749408f88da03e2033c7770efe03643a7801f0ab20f5c30f86330aa615540338cab18f632b408f8ad480cf027c3bb877f01b21d3c319801f07ae15641fb81110aa614cc63e808f00ce2b5a047c5531a2a023c56b41118c3e154c2ac8ba5172a2e9c08f8a6a81b3027c06c816b175503662a98555081603642978535177103662aa855308162ed429d8bb2803f027c2a98555003e036408880df022e0514205853d0c6633320a2c5530aaa10945d941178a5e14d429b8bb90c662eda06fc0df0a6e154c2aa8559173214f46474111803e03642a985550ab2044429b853d084e323a088c01f01b2027c21380df8aa615542ac8b9b0a5e2e6206cc0d91d7e37847648487022103662368ec8803f187c04f877f0eee154c2aa855902d62eac3a98633065a045c00f8ba5172a2e9c215863b01b20d445c5401f813e05ac5d586330c3e155406f8533033e0514656879f0aaa155c651801f1176224c2b184e31689007e2aa855918f618ec3cf801f15a9037e30f809f02d62eac3bf87770ea6154c3198cb30aaa32ac28b85590aa631f431d832d0f12064c1a8834b18c6310c14b819d02ce4dfc4118bc9183a102410d80de822f1dfc3bb809f02d62eac3a9832d0c66187c3c481930aa6155c2a485550ab233ac0a3835106962e9463e8cab194a32cc6318c43022e18ec14b8e49033a1e843898823179220f441a8167043620cc44e8c1d0a3e12d406f416b813e154c2aa816b1b422e920b5c5530aaa14fc29c8caa828f18cc0a38533028a3aaa0a3c633013e15645d38b9508563aaa08fc63b08561e7c9a592a7003d044608f811081f7322c236846308d635cc6af94e31a95027e07d82d1013d05062d09329299103ee94280fa823f35cc23684831ab60b1c6a5411188f2357a07dc09f059a0aec08f8189030203ec0ae80970eee1e1436e8703028234cc0888d730b4611e40a386a1118a211ca64949f1a95050636e8135028211ec0b5816d1b6600dc07287db108a05c41118e9282e31ddc3c287030312060407d815d012e527a0b6c16b08f606240c080fb02ba051c47987db0fba211446292790d42373c2d18d3d1b5905ae2ab8555017e11646a241478cee19e433d84571c7905067798d9f1c86121c2d18037018219ec66f411f813e0aec166834f01f604d42a98557121e3bcc6af8d9f1c86121c2d180370182039424b87d703f6207418582e3054d03ee167809e81f3120c73c409f831206040af8141028e05ac65480d70aaa)) (q (ReplayFast.packedGroup 6 0x3dac2048f6e86ff0ee4825436f878a19f21b6c80b24dd0d8607e85eb0b4e19a408d858e86bf1cbc39a912086bb20943a7435ba42241d4126914e86b3411491b917286a740dc81f903b00623c7a1a3d16b22923d8c018915c867f4064769915486733caca21903e86671d140a34317a0723d6412a91148117022c01243158bd60242189c3b522710c4638e8524861f1dcc3c1867085eb1cd4399921c85df1e0429542ed9e7244f2175d03f219609048b542e9922e32fa111c4ff04450b9e28084d30ee61dec3c187870ce20602172c5a31c690a2691d828925d90b763b7926e858f1844a7e42a786fe0e0c89a42a5845e0a94ac240a98c8202a2152c811045e21dc2be84490bf50a8e65e903d053b3ca411c9026853709547ac428da09a3c6a145d385011a223c81c823f21890a26a3a8c26850f185c1f842858a4620fa0b9c173050710cc567427f8e3a14aa133c5fd2b0a051c1b2823284cb0d9422080de8063030c09d803100761f5c07241b9a08a40dc821900d207e40ec0dc80058b3618141c085150cf2226c2b8884f10ca0012131c3ed0a4d097e84190f9047e3e5a067c0cf004904a60968129004909763229580848f2284214843317d1088e2b3856502f651fa110cd99163d087e2258cd2843b16c400042078b4e50f2102c4b904f5079602c805501b1078624c94a483bf1c6c1a3875283b31914405841f2a89075e1b182f505e6067404380d88397411410691708393169c44b85e080c350bc361401f803e01820dfc01f131906ee00f85cc836b007c5ac41b1803e2d6a0d5c01f16e906a600f85208343007c5d6419d803e2ce20cdc01f17cd065600f86c08327007c92f418f803e232a03dc01f00f5062600f95708303007ca7c4177803e53ba0b8c01f11e105b600f957282d7007caa94167803e540a0a3c01f27bd051600f8d668263007c67b4127803e1a2a08fc01f11cd033e00f80ce8237007c9e44119803e495208bc01f11b9045600f92fa8223007c95e410f803e20e207dc01f24ed03e600f92908193007c06440df803e1e3206cc01f0329035e20f93e4817b007c4c683a6815318ac338408f8e02554200fc01f0375014600d82308077213442f887a803f155c2ac801f03aa4c8401d8051141e0f3c74b40678b9617ea028c3bd011e00ee00f81d501be01441df82ee803f019c054803b0aa6155c00f8d9f122e1bdc1e98050803f02a4033803b003e12646c58ba31b160f6c1d98d8e815302a402880bd01ae0f241ed83bd1cd9035e05e80a900a2037c6e48e7d0b4a007c23080d729a902f601d80a900a2007c24c80bd07b6023c74e40d783fa386a05ec0a900a200ec37b85530aae245a054c03b003e02a424c83d31be902a601d84670402154c2ab80a90df2143a054c599003e1184a6a8d6a809704d4931403b8076012c06f83bd011f0ee4760403b8096023c033803b07b60fe47548d8f1b863a5c06f8e9d0aba02f41ed8e971a1e00cc2d181cd100a200c3ee87c9115e02a49658e991cee0b3c72a40a99a1e007c2308553030206242ac8d4f02ba04ec0f280928077019c0548d8f1b863aa42d18e6d003e1184a648849100e00eca5f80bd83fa382a054c3db0095023e02585570ab202f404783dd1d51023e05e80a9011e1ddc3bf874f0096007c23085a301b203e41ed8d4f1d4a4b2c24d872f1d323a7433c80d70d3a22fc426885f01f63a5428a8005ab2600140ef40fb9cca0fd46f182471a1d03e62ab855907ba39b206cc0bd0096155c2ac80d90e5e0f7475240d98152168c00f846129922114457838d017a012c06c80f901be128207cc5570ab23bec1ee8e3681b3168ca5e40bd8152023c025806701b203e407d80df06fe007c05e8677021e170c6e88dc10076003a087c5a3036e007c230810f29923a3435188bf113218143038e711cca377a087c5a3274103ee033804b011e02a406c837f036e007c2308dd31e1a3a4c2e190672992210c06f80bd0cee03ea06fc5530aae037a07cc04b011e154c2ab810f01f235ca087c04b011e154c2ab872f1ada03e606f8067011e02a406c837f036e007c23080bd0cee03e4833872f1ba63a4c2e194c9108603ee44c86050c0e2c0207ccf0d0e660b3c73440d9803e03646b6849b1dda0ed476340d9803e1ddc3bf874f0aae15542ac80d9093612346b9872f01f255d466140f99ab614540888d5081b31ddc3bf874f01f215542ac872f01b2357c96580fb2aea043c088c3f5023103ee2a985570ab233246798c8c81b3154c2ab80d9199213e45aa40d98aa6156426f839b1935035e27b85530aae139466440a9811e1ddc3bf874f0096019c00f84610aae15546d98d771b5a34cc2cd80a903721cbc06c80d71b2604441c08899117e373c36e83db1b1e03ec6c592cb0936366c08a8d9f095e330a07dc5530aae0ebc2878d9e81af36b47328d7b047635fa047c06701ae36cc6bb8dad0b3606e406c808f01f6364c7328d7b1ade363c1bf85c30ff2211c123927919f20fd46c540fb9b66023c0dc8dad022203ea047c6790cf6023c6cd41118aae15642de85c30746363a07dc38101b236cc2cd88992779036630286071b2639946bd40d781ae167c2d18f0c81af035c06c8f0c81f33bcc1da8ec881b3093471640d781ae012c00f85530aae036421d80df0949036606c8db91ba1036606b804b003e) (ReplayFast.packedGroup 6 0x5482133ca4f05322cba0fec2391ee10466183811280030dbc1b081fd04ce5014000811924de4b4446f821906fe09441e283b9079e412482583ed0b56115a1bfc00102320f141dc83cf258a41bc22b83ec86df000408c904f04a241ea1b0c36103fb000433781fd0232099c1bf8251209e0f141dc904906de412a1bfc66f20f60f141dc906520de0dbe1fa837e86c3000413381fd02320d841b78251209e0f141dc9049070e412a1b7c5cb20f60f141dc83cf20ca4b14837908700820e5c2fb850127d50d8600081190896094421f400184ce0004a0281fd07f204641b7843b0c8e19a493f926b2ace2bb43088a5b030a05f41b08fdd0ad21286123828f0522127e5588425156d10ee1b785a7000207f41fc811904ce42c421d82752ac6118e3668bce8877169ca0283f90fe610ec0be80af28e24bc49378fdc86df07f41fc8119091507260c2817d02bd000623181c90cd2099c32383690b9603f4048816b024e07f49d985a706de000404b817d00aa30bc012436f83fa099c32393b327de0b820e4c4630b96169c0fe83f90232099c1b4836f039217dc0c990b08917417c1e283d120c5118e0fe83f904ce0fdc20f841198c23be21f6c119210e094482943db87b60a541488bdd17c213845ed43db967a165c1478b0487b3092414782910775000632380fd2682000452d812502350f5619e8b5680b3020402c93ee8777299c1a08ac486df03f413b81130c160dba1d7c7710ce50eae040861b25da51d41f8424996da0cec19e8b7283fb0ebc0fe824f0232533c1338f2707763c8c12483b907563c92124c11903fa093c13383af1e4e533c2d383ed0c2203f41248637280a49bc1dc8b3b0e02198479243bb823207f412783c51e4d0ebe08c83d483fb0464a6781fd0b4e099c1dd940507da184407e904f078a0f3c1dc83af20923084825926f0c6e4bc42e487a900122094a718752877704641f694cf04ce03f40fe8249075f0464a678267209e0f141dc904920960eae1f9837f883e559a124c5a70c2210420fec11920ae0f6c08cc3ab049a092411a837f21be092c7bb8267023242bc0fe83af078a46ba08cc36904da519408c83afa33616ac1ec41198b9602041d983c9234246d42c592b5236604647f58473013d0eae124837f049a0ed21c3c3f512c90166040811902a6016408f438591a62ab21bfc24904ce03f41bf8611075e191c1c38a5b0756169c33483bb24d650141fc818502fa046c1b0858f0b9215a41c281fd048e119a1ddc6690b4e020452d86470c220da407e826d0b96163c0b581270236060c08c82e087570eec1c3c267075e191c1bf86110496092407e84632b1649aca028f37044e06140be81fd278a0eac2d3866906c2046c2c785c70b924a34a82838715020a545eb446384ce09241258f6f078a0ee47b48f6b07e62592208c4110c6d10ee07e843a88230da413785cb08210f0e1e58f68875f0dfc308824904ce0ebc1fc83c3280a44042d3863708c609e40be80af28e24bc49378467a33e0ecc8ca446382261bdc5e7443b965209e431a811311b21a9c5e743c386fe1844133836901fa09bc1e185a70b9618dc208c5f707af1b3c08743c3875e0eee1fc824922010ebe1bf86110496092413383af280a0eec2d386371ede49bca388b3b02fa1c0408982788777099c1d79405049609247b7926f25a2086446f43af86fe092c124826706d209bc1d78f750b4e07242e58462875f092c124826707963da41f98f6f083e31841db8f6a87171d1c0b540d787ee035a1bfc249046a0f5a1b7d5630b9e1ac45e74267875e0f0caac836f06c61ed41bf94cf0716557c69b80810aea1864088830304cd0e2e1bf83af08760dfc1d7873886ff55641b793c502fa0f0c1d78667071625cca1688111016004c978837f049e3c9c1dc8f2486ff0dfc827438b875e0fb433e83f9078a10421b7c3bb04a20dbc1d783c3299e08dc8168d372abe020411589732ab22ffc832804124c6228c054908b274e049405d83cf0f4e421c99d94e302be424c0be873307150eee1d783c306de533c82c823b203e34dcaaf8081045625ccaac8cbb2092010493180a920aa4e9c82781250f4e02ec1e790532676538c0af905b02fa1cbc1c5c80b05062bd21b7c3af07160fe4a16836f08210e2eaac83c3075e0fb41c583bb177d118e08885f688af1724627444982d6163a1e1c3af07861124128844ba11e0f4483d4449875e10fe1ed9056887b19bc93e443b846e09448164417898e0e921f6c737046e093c78e43c3875e0fb4a1683f90cfa10441e19057046e40aa208d049046e40821f6c3af07ab0f541ed824f07a23c9a1edc3d1209d0f5682b824f1e590ebe1d7824b049a08d412483d521be399c7bb955f1a6e15f42ba8619022217f40fd857507b346bc1e783c5236a466c99d8041072e3fac93194e308c2123409a91bd2366168ca7843d5875e08d412483d907b650b41ea43dba5a2092c124872512e620441c580851e6e07f4245866707763dbc405824687b30ebc11a8249177e49f410a83bb07af1c941eac3f906de43521ddc6671022184456f808706c10ebe126823504920eac1d7942d076b46bc1e891b8875f437c1fc867d21a643721d5c24904963dd41e88f6e873300dc1b9438b8b9603f440886110b4e004c043822d0b1e0adc38f832687131214a6a43879eda))) (q (q (ReplayFast.packedGroup 6 0x49fc63080010a460d5c9a0818b02fa0614323826101360da43b987710f6604c4287815d0966134a291c251019e4d040c2852326561dc419582bb0001148e0008251019e49fc0f59341030a098404d82bb06561c7c04845218c1a147e38f858e8993255c36b858e898729bc5388a7714ce14c400843ed94d62ae456b951d15b90df61be813083d30d2493140cf89ae0944067866e814b029455f8aa71586209c52740cf8002033c1a482d1060e0aec167821904da07ac128864704c2026c11b8a5b1a42002c0f486b907da087433994010ee61dc46308693091a113428c43ed819e00041a4821904da4bb410c82510c8e112a0f4c2510c8e21fc1f641e7a0a2050e0a1852f0a622b72052d4bb0149033e128866f060e0c0c10c82510c8e079c26180cf28ce06ca067c1eb04c2026c136821d000213240f4800105a20aec128864704c2026c1b48a550ce651643b98393044e033c34944c38c8e0fcc339841f0f66318428884eb148d079e000821904da094432381e728ce0b441838303059e06cc255823706d2036428784c30951029652b8af3014a2aaa0f3c1e7060e094432383eda8ce144427583ec89931d1418e945883cf000411b82d106060aec10c826d03d2079c0f582510c8e098404d836907f21b94931800d012219cc3b987b30d2606cc06c810909923be216dc16d095108ee0e7823b05b5146648b8a468a2f035448844fb984e0fea277d43b184d13b618d815106ad138e244848723ad11fe23f848108f64782270c1bb074d094612884d7859a0002263c6d90daa163a25ad26f203112ce04b958c854b3f14470429790da0a5c1524457911a3ada21fd33f18c21f0a21ed06d049a0b6a1ffc5751be5094e5268f0f04a63eda128c303060e09421bfd33f18c20dfa1f6c457049642141e5906086ff41b411a81ce84a308640f381d515ee099c128837f24d21f921eccadf04e90f0e308858e87774cfc937888e870b40ac11c8f2c853b32f414e437f954e0a6461442a585322afa128c001065a0a5414b8384846f0c6c0438d2082b700041968295052e029455641198e8a1d2c06f40438de21bfc06f400180020464021815b046e16b495b92af00160a9491a423782b6010c000811923aa09441f68237078509460ad8043000204648ea84c7096a08de69b8575255d056e0218001023247540ad85ad256e4abc0048237280a4bc4128843f08790946000811902b616b49578043046e4adc004940525e24754128824f1f0e3e0211bc5ad07b1056e0ad800102324754880415b82b650141288043000204648ea84b505b64abc2b98277113e09e20adc15b008619ba0adc15b04a2010c000811923aa0b6c17c924682b7046446f4043800204648ea933703a6002c021881107fe046400081d30086002c408933723aa08dc1278f41078a3d12021c043000204640e9800923aa0dfc0ad83bb280a4bc4233c46707720f148c943bb8b660f621bfc3bb05f24c620adc119000216cc021837f23f64cdc15e815b07b34c3c17e93188087000408c81d300164cdc8ea80431022138411b824f09ad010e27186472746000408c91d52202000408c84e3057a191c99b804302b709d49358adf030a056c6c283d88087000408c81d300120dbc02184e30c8e0da4000811903a6002c99b85b30f4e051406f8d211dae12ca021c0010232074c021933702c60f62271c119153e0dfe000811911be0dfc1dd44b584a2093c25a44c7846e09448f841198002085c08c443f876610fa258c64b11b22694118443fa342094c7b5443da336094c7b443ff898e2f541e282391edd0e1e04280b486c325cc1ff41fd971e0cd461c4119823210f41c3811906c207f4408808709c507f6000843f07a20f2c1e984c703fa52941f9849b091a11842588f6e89c7000408c8611045a1ee40e880fd06060af493e83270ee2009a1b0c387023208dc12784e31022021c1b044e39e960f447a2436182320c0c93e80010c2208b43dc863306c2074407e8027057a48c2270c43f0796131a26bcf4107963d2a263cf690472435221fcf75047243721c3c387023210f6181843c87db0fb483b83cb087d12be823850e870f0fe48808119060649f41c3866e876b3a3c0724387823250b41fc823717bd0b6e84b8c5a839f43841d982da8233000425784d7098e0e1c27083b504a63dd407e8119039e2564a5280ed04f2062c0c282bd07a603542468f7089c3000425784d7098e0e1c1e144d7849e094425780fd0002046413c80af031606140e78959280a0e1c26384b5294a03b480a82bd074a113c06a44c781fa046413c817d039e2564617803e878741dc12983c31ee912d6a618fa2875f09b42254387895e03f4000811904f209d40c28adf039e25641588327075e0e1a259c237049e4c4a258d1ab234a3f8c01891a8870f03f40008119039e0e1c257c2110001115e7cc83cb1ef9112e405841087770af4182811304f209d4576818507762b7a21fc23b21b910ee557833715890fb686a823b233500fe01f928080ff01fc04c41fd83fa43621c3c27912b2061413a838715be0ac46c243d5a4c609d21ddc771064d056e07e818502fa251c0ad43878b661fca1bfc1d30012002c15e830505f2044c0fb8d270f56288c1bd8d2116690dbe2e9892886c30d8414a828118320d045bb436187aa0eea133c267052e) (ReplayFast.packedGroup 6 0x1b455b8427158106960008113081e069404c80a5007e085413c9405015e15ac57b8267014a4bc427e8518807f084c27d803e834b103c04c80a5042e0854a0281a509690d6e1148319052f131c17b41a5881e044c052821504f202bc0c59405042e0264978926f060602942ec8af7052e099c27b81a50a960d6c91985ab00820e5c3628ca689f709d41a4865b1be5103e04c955685cf1224207409981320b9c3d9928685cf0264a1f8099014a17d400082e709f6085c10a926b24b60b3c288850f0316001ca0684b92b1a155227dc2e7014a17d400082171f3613ec129c10d059e094a27dc8b909ee2cb414a8a5685b705ac16d42e7800202942fa80990be217ac10a926b280a496c93f818b113e170c287851109f6123417344fb8a22143c00086e50aa247e427d45518a1e154427d45c3814a026410a94050bd649ac44f84d70bea044c9d980070aa6010433887730dd6146222bc457078a406204cc099087b135c21e4099814a17d40898889013116ee30e858e84a3002497841f78be217ac3bd894b01f20d5a04cc0a50bea197c08986710f660ffc27b87a70ef21dcc0b785f10bd6000426b8b430b760a3465f81f70866109428883c5077202640c2818b070a025c1288ca70e7e4172128c07d031606140038057097e15540124099800e02640a88097012a094204cc08d065a0d5c4668099084229a46788aca8133001c95a84bf02e20b4415d80990d2600242c78b3125e116ee000949d010225cc1a4809900820fea199c7b70e96237c1b183330f6d0826104886a8b1b0d8c040858c8b4b1d148fd80de8b2f169c21f458daabe0672199c333259109de13b9580821f17a4132810f06ad16262d692ae8b0716a43a181808b0311fc80442359fba08d487444a782d605b4253457b8b4e54ac693874b0e8a06022b8d0f1046a41d22b1c6e5010243bc0c9456186d24cfc32885598dca064a2abcd370519155615d82cf01a9154e9be824d1a450eb62d583ac8aa314442f988cd24ca0d5a2a6cdcb021d147e2e4958e81f30d9406f80f90a3d152e8e2824d1fb915263c3818d09a1150630e89528a7b024429bc52112ad148e07680248a330d6c552824d077247f21d6d0b1049a258c1e483cf239d0e2638f832a845708ac1c483ad0515138636787028987197c27b83fe89670b442544239a94208e2125c511194e0ff211cc24b046a08e403b424b9af2092c67f443f835618da1bec61906f910f67978973080110466db84a884a3040c06c422b84a208d41258f42839f18d431684c6819f498c0408349045502960e7866f019e02945df8305014a044c0e780cf27462efa1c4c519046a092c7a0437d863a08b2052c30301490a0e0b692f2814b135c0524011850610cc99284250a62004455b434586560d5a0bac3e9101502960e78633019e0c1c32f8113029200041c482fb296a07540ba861f039e0cb41a2837d09fa0d244b9861103b2519c9b183ff00da02942618283084a547455b41e780020cb414a81e682eb00040ba821107110ffe60982952a6d05d60008389019e0beca5a83f902e90e161c2835687130b3410c438585760caa1bfc77110810d160678219296a52cc1be41cf819e2a7c18181ce85d30024a6681e4847707940f841f78a1e0ba20e7c0cf24f905d6067906d087a08d4a1681ce819f05d40008351019e148a0bac1f7019f05d499f927f18c2033c11d837f23aa4cdc0e7823906890dfe0ba927f04764cfc630837f07f20df6259824b070a0efc12841f782ea148c0fb823b04ea0c14089423b82ea4cfc0678c61047507de067852302ea0be40fb423b887e475411d429396ca0a3c1488abe84c300040fb87ab0e8a0da413a925900aa0e220fbcd27164655e20ebc05503ed06d61308291052629620bac41103ae06d4067830502e90d161be83cb180d05d6000811302ea301416694530bca177ca6c826083af104400086e5068a0c04089942303ae50141ff84e083af0d1420880010602044c136837503ad0d162088001068a0ffe020834f24c50d161a2800107fe02bca0286e509c310441b480011df20ddc27043ff868a0004208834322090d160008411036a033c1b4826d248e0ffc1a2804108790d169318021068a05446f980d90afa537a225c2bb05ed104629181b50cdd0ffeac492af06920ffa14cc045249d098652482991629026e323826101360da43d686cf01bd0f6e26a89ac871304540fb41b589ae06d2137c5a5071106d600081b506a20d0c69080ab165209bc97693a30fe616c422543af90c6092c7ce8f17090e3e5a1becf79077e3dfa0dac0010576033c46f86470ce61dcc3d681b50a6e184406788df07e6076400082d10576318406788df0c8e19cc3d687710ee6519c130809b06d20c2c0f782f301221a4c1be84d107b6291a0dac0cf075e237c32386730f5a1dcc00082bb059e012429b80cf11be191ca33800104c2026c1b484112876500402e9247044e0d2401282f3036606d21d7c5230c8e19cc3d687730002296c18c80cf075e14de935818b22e90ebe32383f707f20eba291c0cf11bd14667bd902084a33c9411c9022819f0c0c128866f04a218cc06744b3a62608d460a8384819f098404d8251019e4d04000852306ae251c93f818b267e191c1838c61096619cc3b987b309a21462259c2510c8e19cc067933f04a2)) (q (ReplayFast.packedGroup 6 0x1ec00c80a500020264087933f2ace0b34115410f8cce169c308810f063a0f6412982fd261d043e1b486690b4e026c0a393168133004403d80a50132043c99f95670455043e05285eb0bea00441b480190cce19a42d380070c22163c06b810f05b61444286856902f60622087c0a5000e006400885eb0b4e18442c7840d01af0da433386690b4e559c05994010a6e53ca04cc0a50bd600441b480190cce19a42d380070002084c1ec925b24d649fc11482270632062c057858f02da145a008c0a5177e17d432f807b0032001c000814909fa026400882d9267608e406b85eb0cce19a43198091024e043c2b493a702f207dc1a2410f8bd602442fa86670cd21444287895701e607da06bc97307f9004603d8019000200440c3817f06ca05740da401181ae2efc05280190cce19a40038001021e049c00893a70ad207dc0bc832b036b18cc1ab4011814a006433486670292035c0da8bbf0bea197c27e8099021e17ac03d85a70c3e001c00083ff0a22143c4ab874503ee1c741f98393042e0a2c008880b0eb205f44bc41b5977e02940a485f50cbe13f404c80190cce19a40038001021e0b6c288850d274e07dc4ab410f85022efa06bcbbf014a05242fa865f09fa17ac00c86670cd2169c00385d900020cb4a508611275a55141be89730b1e03e440589570d8a2a3c319806d15762adc56287910845026605285eb00020b3c164807b003202940008099059a0a7204cc6670cd2169c0038611102255144b9858f0016004c405816b02da4bc420684a510fd01ee00c80a50cce19a400080d7036a4ecc722807b0132082413b407b8b8e172c03d4099852206d405280190cd2169c0008099262e4c3c2e3807b83ce01ea04cc0a50522162400c8667036a0fe41b480d7000219a42d380070ac2026437695670ac6043c11a93a709410a4600c80a5036a0a44334856902fa08549354291814a17d400080190cce06d49d98e4507f20da406b86690a220b6c140c019014a099e0038314836b0294000801901ae06d4133858907ee2344a1683f90502172413b42818032029433382350836091c148827d0e1e2a7213bc701262d099e167820991a217d428883f90cce19a40038315003f0d8c00f816b095106d600c83f9000202340da84d7097506d60528bbf0bd60064a1680d70cce00041338277036a08242218e4484ef02945df85f501ae00643348001285a099c2b4850f07fe199c1fc85eb09aa169c30f800704ee0fdc31980910836004438e895684ef135c11a42678bd6199c334800702f2055c0fb863301220d5c093832a84130fe42f585f50cce19a42d38007041215a4288850f098a12fc0d58449095108262f586670cd2001c0be815703ee0fdc048880b06e1079e372927e81af079c00c83f9014a035c3338669081a0c145cf41e78606035a0dac0bd29ce4bc206bc1b5003202943338bbf27660fe420695670166035c99f41b5803202941fc81b5042a5014ab3840c836b000405280190cce0fe420681b51c8a004c22192f0836b02942fa80190002565c261942d036a0b342b841b5814a17d400c959709860b241ff83f90bd6199c33485a7000e10cc1fb8633012205ac0b684a709460c440f38ab8833b062c33a8278807f021c8ce4019807e001c0528001003208240da828104ce0b3479786ef060209dc1b4819d0016004c00d956512b10a3e91c8b12850300fc05285ff04cf0824a1f81b484a708c4ac585cb2aed06d600c803f014a0a3c12984d7036a00fc038806d09e613e4541876f0525094e000803f05760c2c00c84d7014a094c26a820911be0a3c2ec832d00da01c459e8a7f151e1b140cd930f0b56115a129c4d7007e0a3c00c800104a63e6a104c019087906d63808f9a834b0694148827d1495006601f80a50002162400c82090e020b3c1338cbf054a0a04180810d036a4d0493f80af2ac90a0601f8019041209a446f4267800202941b486e50222191c18288de84130064052803f0b1200045df86ef0e020b3c180858d054a4a7465f8209021a069200cc019014a00fc1338113050209d4000837506c60ba417c95648503029401f801904ce0004a1f85f906ed099e01f8113153e222400c41a596160a04524419ba83a49aa00cc19b007e00040898bbf051e237c052832d034a4cfc0368071167a29fc54094ff00320a4a0d2d5850616508c15d80071be606941b78266834b49ac36d818b0a1e0d6c3d992488337044c052803f0b1200040d28295276639140cd81b5075a32fc08682a4875b02942fc800106ef0d0c6f9419b852a06944688113276600041ba8363014a00fc2c4837705d255941b7819b267e32fcab383da86ef029401f95850002069414a83432b150a560898001034a0ddc01f8671153d099e1b486e504da037c2a787a7168613b40bb41a5807e02942c48267007e0294ac28001177e237c2c4940524fe562cab381a50aa50a3e147829505222c32147ca4f051e2922133c3ad261d00fe183803e83d31234a52415b88a6184a04cc3690ab209d201fc303007e135c20780a5042a07a4a02809904ce2bdc26a815b203107a6181803f01322bdc13384d709fa3e6a01fc3030002103c08980a5042a09d404c865b1be600fc0d2c04103d100fe2078113014a0854000809904f202bc0d2940525e2099c57b803f09aa152c0adc2fb02b6) (q (ReplayFast.packedGroup 6 0x20943a94527aa7e149a14fcbe5053e2a0a355c7730d551ac65dc853517651aae3bd878308ad13f617084a909fa1042110c77b0f061e1c22b418f844236da028c619064201440c746a78ade189a352c0131a410d063528c7106822e32352c33d06762ee234ed3612572163a30ec61d08711a660df80d9017a02b4012468b9aea2002341c00d18150ebe1e283ae8cfb252c94141a9898206a2335d121223e1cbc88d465f820a197a332c06d1619198e0368b628cc33c4405c8fce8cbf02c4571415b800e056c464409182da024221dc43b067a2b141978ab48a3f1aac35d858e89e7147c2c7895309e513a65f68b0f09d22fd232ec5ab261d196632385408ca316aca47423995660f7204ec09d04722ccc1988b268c974c0408d92ec8c93191422193ee8c7f0ea4a7994988c7b108405893708c77051c2c74639946a0f441e291d88c5f004429744e78b9627fa147c28f09f2139c5fc45b78b56019a291c5b7255d03d607a85228c4b491ca6f950e8c4714e457446218b5650f229dc8ff08350a56205853b0529163606080c3231511de23b847e886f16142c6442f8e2a1d4a215c647000e18ac04884c703de175a053c0a708562bd42178c9a885710ac21b8ad289eb13d458842938526429230ec743028d05460ab815101b107f65c181fc8c2f1c6c0a3460b8b5e06ac3a0863688d73f242358fd08c0f04442ff4315a6be0c52300c54908ad17e62be85750bf5130e30c941b098608c2119c125046517967e7848722ad177e3bd87710e05174e8ea80d48b9b1e0c3be869311fd0d861b0923a8b8725cc91d45bb914a157c240916c8233021408c810e8b4b0e14087458d8aee18da2c0c8ff084115c646c82788ac73d848208255223915860bd844a8ab32b7c08745538fe6043a02cd4d700b10876003821c8aa300b475e435991060d62175c01105d50bb600882ec8a9700447d344e38902138a2a0d48512b10c960088dc484c71c7c192421f8e42087a097c12f04c5077e3d581de8123001c048410182021d9208ac1d5022913b627686ea800300048e14537802248f2297d22521cd146624794aa8a2f3ea47df823f1e2107de00881f7223111f60088fa91fb20964788447788ee11f223fc51708fe2caa28bd1d723ba121c7f944fd9b32376a251c007094511f623e858089f7027c8e440d78f5a071433380d686d7143c1b5851089ef143c5de89ae89e705b426744ed952e13f427b895a89af135460d432585660c92264cb0709ce2eba208c41105c1130e19082e0897705b418844b5a96a0862253c103099d128e46485ba8467021c11944a18c5e1e9c467882512ad115e26480de889342b40ff904e887b40c40ff909a8847191c969441783ca07d2207cc8924510ffe2878511092226ba1f6c0e901de00921ddc77b0a810ebe1dc905c83e707540f9811599f604521d6c9a10b9242dc1d442ab898e0aaa177c18705dd0dde795824320510dd612a823d1e9100c6237803086e3253c0ca436fa2020d6e245823d17bd0d4e2d786c2868b436c7b9823f20a90cde3ca92e0862f0c5c8b440c9819203da199c01123310cae6048b1917c62fdc3718bfc863b05ac3614317877e44e218ac1892b1e163a184c50f089a134a174cf65208a08fc86842d9a7460c2a132c6cf04c90a96225830a853b3f0c881848721f90a562978bb4852700449b9900c81ff03fc18542918ae615fc361428180223e1213ec257225d09ce008824ba072445412b9154846b08d41258b7b066e2e4a135c1bf082e0362130c0111a0a389412c8d7c84a729440088ec525d1092e197833d170d08e604e8b08846f4bc4835423586760d0419a8c3c845700447b082432199089e1e29032841344541e2911083ef459412b903c83cf00446ea823d1af906d60089039047a43120d2c011062d043e008810f034a0954121901a834b0044135417786a63ea20a4d041079a40f2042d4a10109043e008943681ab004446d90311ea6096488f40a58f4e18bc013408580223754a1c8d0480f7167c94b4019877244da008c001014a0064008807b153e237c1998085060247ec130408580f6004400080a500320ccc46f87b1153e0da42d380070c221fcc36785a480f70294008801900f600041b183090af501ee03d84d70022029400c800124fa0da499f857b0bda0854380827504e62c8c0be889f14560eec1fc840c80f70044052801900025284183857a8023021403d800101aa0b3414580bb000200441ba80a5059a021403d80190cce19a42d380070292043c3809317173e171c11583f30ad2092c288850f0117060c0c58101020a0e4c045410f810a01ec05280190cd24984087829c82934d0493f80af2ab5043e0d284f9153a09f454440d7824e250a06ac30300210266a9c818b1015021600c80a5002200041b18099046e0dd40bb80850686348204cc019000200441a193ac802300041678099002201ec00c80a50cd2169c00080d5021e475499f934124fe0a2c0be930f17d6128206ac011014a035410a927e81ab02942f585f500220da400c86670cd2169c00386110b1e035c06a8215033a49ac0c4817d29c1035600080a5000e00640088099059a17ac2d386110b1e035c33483690cce05b40b58127046e17d403d8215033a0f64935818901aa05f44ac926106960d2448b8aa107260ebc1f640998022) (ReplayFast.packedGroup 6 0x4754acb804e812319a42d3800701f6051c4aa85fc809f13cc1fc804f1f120e342d385d90122028c987840f07e62a145448a8d1892091c3cd810b1501028e27983f9009e1f543338007022211041f98c4901ae0bf405140d7881e2b7c123828a8147559435284e6812313cc1fc87d50cd2199c2d380d70bd2024405140d7a82a001cac283150c020c2c0bd819d05460df41bd404f8faa19a433385a7000e18ac8ea84f3009e0c543558675099605b44a18c03079e080a027d1d50c560fe43ea86670b4e001c48b81110882013c1cb800b04620f3c145404f8faa199c33480070c5618cc2798917128605b437b83f3094a199c3348007128605b42f485a702221c7406b8c4923aa0fe42308011009e05cc99283130a7203cc26447d580221f5416444f389e60d8c1b482c9177e1f561e78e0e89e717242d385fd0dde1bdc3348667000e04440d585df0d1a026604c83f30c5d02662e48239013213ca3e9c5b5093221a2109c21300cd1f4610a85b68f9f17243e6c5a929b512f633c80c30fb622bc89180e30d421e4425e47c9805608341b947c783a620423e2c5ad042e172469f436b8e024bba105c36b04151da626789168d8f54541854121830a048402f403f9be600fa31dc6bf12dd00fe01f815c8c534e9c93e4617a83609c406f45df9286177a0b0c15d059e05821c5c7a70b521d043148667071618ea18ec5a901be252c18e4607a80a559a2abd011078a080e10192a2876b19ec06083b489cb0b3c06a43d78aae0cfa030c5a900c106560d981948737169c1eb952a82171394363839b021509b62fa8a7880b309b402c42658b1e185c6f941d38c221da40e9800b1a42181c2d991d5057a0ccc32380fd04ca19a42fe955115da0674a37830a8c0f1da40e9800b1a420af48ea85b306d21fcc38d87c52b02181a3e2cd210fe6288c46f91988ed316cc3e287690fe51f1610882170c2249acac5818506fe53123b4c2110b660b5415e876901e110be21782e08f87141418547c1a21a083481747bd9e3e08347b047b9a49a44ba3dbc10d1fad1ec61e5912e8f57004483547a387f21d5a3d0c3f90e9d1e7e1e883b924051e6690d83bf23e5042602d8108895f0c1c25794d08f2f0efc899479589d654223c9c4ff163d1d7e1e9875e8f1f0dcc3c6c2591eb50cbe3c68b7d065e2e223c6c335067630ca399d3b11a4e09fa1afc73306be45ca3c4d16b0e6245b23c2c59b0b2645c2101c2032b05178e2f18aa88e2b1c54827477f87ee2f3c405405d8382017401244d38442134a3bbd1ad041a413a2cec59d0eee47942cd91e28eef164c2ca91e684c7497413143b387663fe23b6c77927d1182e36087f2841f1dec3b8860a8417438c107820a80f701ec821859320811d7e1de913a8e4351d497682310e42149220ccbc517f22f3420c8be884c7098c2c745478276151a39ac8e504a51cae12090d48af315e481985992259113e00d844f094d079e360810e834f079c70041a38346069c52946f3a29645b428a915e83af4d040eb82748d9b2e845dc842d14ed02d603e80b489d33d648a08fcf0ebe454226dc4db09d11ae67c880b722ad1ac63b986cc8bdf02dc78945838de602ec39a438784da0e1a28bc0110a2d09962f782648963070c25843af875e3f7223bc4d508ed15c661a872a8aa3001c2b842618b461542042c08504c109c630a82708787070c1e143bb8f060eea132c7ad04c913ee3a48582803f1ed400f44b1896221da002c46d00090296052866e852b340c14a86b086ef1ae427d437580221db488a434586ea0ddc1a2476d9eb2090c8624769979e558a3b0cf191f4211d47c940f184f20f640c292f481d703c407580248d8318445e193ac80a3014406f41b5836a445227ac4f50d821d82383c7a90e0d09c6138954486eb0dd41a246c184aa08f47a244f59e4e4094121904e84431dcc11044dd9f060efc7cf44db89b62fec26e8b1689b7136c27a44bb8d824962198cbbb14ca2ad41988a7685df15fc17784ba8ecf202c20e864d07511d9634880d30eb51d8e6d5914c8b773d4c7e39113223600c488b455f8b76157c8b3848722c117962f291508dd3107c4d086e88ebf00c48a6475b8da223fc405474b95b2109c563473f877244fa39ed1570e664542395c41b083a0154395473ba2e20efc89f47399fae0efc7e547379f7e430c79d90c70062432a39ac0b91ebd1cb68ac8fd508ea45b229ac725009d0f1e1e3914e8287050c29a43c7877a44ca027d0392266454488491411eb24534016804f078d1c968ab915108da4532391c1391f191c7e368842089f713ec83a4175804a1b440ba4715813e4652293c50f0be6149a389c483013d1b3e10a806689bf1ebc9b740b38d9e0f1426f40afa9e602bc05983a48e2313fca05470f842e17fa386c7410e8e0602381c20d207114d656b8af50a6a2ba225ac2ff09690de61bc80de86e303bc1b846f3a2a202dc7c546eb953611bc8dd429781fe0a5c18546db8db62682374c41d083602c494446e3897e116a36dc2fb29691b66a859039041a454a25cc4b924b118e681f820d22d113e631c83d3079e0f248e644df87a24792264c4c909f2137c58146d7886610c454546d1815a25b2367d1d124351b363ba85d681a31dcc06846cb86021442364c90506151b0627888d88d77051c96446b9a41a484c24191c88d67))))) (q (q (q (ReplayFast.packedGroup 6 0xb6a075c63306c60d94a508085010602541ab40838022069a00fc07f0bea013c288826701d601fc2fa85eb01f2085c319862b0b4e199c334804f000e007c03e80f507fa143ca8289530105007e35786670cd2007c16d84a906ce0d94a50844d06ae13f207ac007032e03d207cc5a70bd60fcc003804f091a0c441c9933b08c218ac03f85f50cce19a42878953020603e409382310eb207f208dc70b0a620cda075c5eb04ce046c3348667009e17d403f939301e606b41f980eb08c218ac2d380070a1e254c22680f9046207f610b83f900fe07f41459325002205dc39b823f190107f600881770e6e08fc7af41978eb2143a0cac18502fa0572075c6670cd2013c0038c4908aa202c11c84bf073e05ac0c2817d01d652b42544127800e17ac2d3858f00fe17d43338669009e049c04683f9042e06549f7807905b614420cac3f9011a001c2c7851104d603ac03c412780fe17d40278511024e001c2f585a70b1e199c33480eb032a113426983a7032e06b610b899305b5065e1c983f328fa25e20cac07f0bea143c0274127824e01fc2fa804f0a1e001c2f585a70cce19a44a980f90c665162093c0070bd6169c2c7811b0d5e046c2f5807f0bea085c2d38669000e163c333804f024e0e4c0578231021d049e003858f0a1e113407a84a8823701fc2fa8511009d01fe2f585a70cce19a42b48179024e01fc32583f7042e043a03fd3a70cd215a40bd817d02fe17d4027807f0a1a17ac333880b02364b0413383a70311046e33386690ad205f440580070b4e05e42f5827f02f605fc2fa804f00fe1434250811b0b4e1834290872703120944a7b41278cd215a40bf807f0bea17ac46893a70cce19a4003804f0a1a12842d3853d06ad046e315845680ff046c0ca85eb00fe013c27f8667035a08e400883b92271046e0ca804f0cd215a40bf81790bea169c3338267024e046c0fe82172aa201f456f8344832b17d4334856902fe065c02781790b4e199c1338127023607f410b8194832f17ac0cb81ad809e13fc334856902fe05f40bc88d1274e169c33380070c1e163c94d81270c660d5c1c48973184e18fca1d4197865a06b43bd86c5009e19a42b4817f02f2169c33380070a5608dc319862b04ce131c0cb826b87f201f416d41978cce19a42b4817f04ce05b40be880b032e23449d3804f09aa17d42ec83fd26760044274826b08520b0c5478aa316410b0e0368b3e84d710a462f8c570a722e2211bc6690ad21dec0bc852b032e23449d3804f09aa17d42ec8633065a1b149728a9114ce2b1429c8abc835b19a42b4817f11a24e9c2f585a70cce001c0d580f901be163c4a581ad06ae19a42b4817f0cce1a3c0fec16b042e0b820d6c0070cd215a40bf866701be252c2d385eb01f223449d383570b4e19a4003804f042e199c2f580f90bea0656aa8807d0ab1020e38e883f253501fe008915080fb01f40ca80f32582192427f83a5035a126c167846680fb06b4079849b27de020c1fd81950c6218cc324803d00ee1244097807d2582498c03f849d000e0b3c15f88fd0646119c1d3826b0ba24b641bc81b2835b03cc0ca8649007a4b0493182d309360cb4008823706dd0656079849b27de020c1fd803d2582498c03f849d09220b4c003842d06520b0c198819509fe23441d2832f03fa0ebc213823d21d1065607993ef093a126c04183fb066210b40038491058600f403f92630652065430f82d3035a0c0c2ff835a835b244c5c2832f117a06b40fe4331800e124424e80f327de01dc24d808307f610b4161803d00fe065403e92c108c20b4c2738350858718d403e877f05860cc21a8d26f09960d4438a81fb0eee4a3c22444cb836609ac26544e787f613fc3b383a509973be42bd8466885b03cc24d93ef01060fec03b8129007a03cc931849b05a60d6c24d82cf2201065607992c127de140403e80770a0a00f403f819486bf040c26943418a7e188a0cac30505fa06520dec1bd29a50cc62e6844283230d04198842d065d063636f93ee81bb19ac1af8788814f02540124077811a029c29682d701ba0b4c03b80111c561c4c70e40dd85a61d72053c0dd09960da41b1818d178e0b5c1fa8e2b071a1e043c581910ef21e84a6e8e0f1016387439780a6831b0374183818d093614420c6c77902fe4984164830709d60b240c684e681bb1de406e44e78f0e12543b444cb8f161de4339878b0ef2132ca65804f0ce1132e3c587790ce217d416b87810ef205fc3c3808d0faa0fe428e85690a22124434982668673004419c8f5f04b245aa264c0c1027a121401cc0391db511062d7838b0e19107624c95068253169c69381290bed0dc64d585a90d0a2322189c78b0eea1e0c333859684e31ecc99a419d883609c420e41298df61bb42cb410b8b421a8a064c371019102be07e81290235026633c8e3a809f02bc33386690faa013c2f585a7033a0f0c0b5812702da085456f8099042e17d418983f32b2e51d411c8c49122e042c0088534862702bc33386690faa013c2f585a7033a0f0c0b68099042a0c4c4b980890e42501435b40af833a02641fc942d015e10320ced5970132013c10b85f5122e067431743138472103204cc04f0faa19a433385a7000e099c315816d0da60264051419d87f20a8a085d325077247a206bc3510615028e35584ca809f013c279840c809f) (ReplayFast.packedGroup 6 0x16540ed810b057a1cc4127917b076a121c8e5424f87a208ea043c24f0476021c16682d507a246bc17a9214849f08ec0ed8087049e0f448e7424f8476042ca528461010e03c415e859500560ed41e891888477076c0858383010e03c416682bd05aa08ec90c91e3232246e492894a5018200ac230875701ca1f5c40e94e9061a45bc12780bb1f464abc181843a84770e0c0ed80f10476118424394a523bd08ee078802b0b36042c1c182cd057a08ec8d691870e620ed211dc0f10056166c0ed810b07060b3415e823b076a1cc41d2423b8056166c8bf91790e6204dc8c681e9079e463a0edc10b070603c415e81db24f221243ef87a507960f148c341db85aa0e0c1c680b282170e0c16a833501660ecc16a82bd059a03c40438383066a0e6c1ce808d0b3a122493c8845115e042c8bc91910e621a8c008823a821749e442288af10921f7c421881d0912030433d94c129d2076ca4682e7021646e43c88199021a1cbc7f487eb13e50ece19a83cb07350e761e583c50e4646b20edc48903b50cd619a839c874b0b341cf439d870603c4166839d027a0e7e008911c873b00448b44335a94a021c07882cd07a20cd48d7813d24290cd623080f1059a0af416a83350022445219ac593027a485c8c287310cf61a8c19a88be87370e6c078813d0706477c09e83d123950cd640e833529d10e6e1c182cd22010e1e33d93328707085c2d692af003a021c20243758fee235c7f4424588fe138c23b84852441076e2d080c10cf6076a115c701009d021e0438011233241ac3e2852e83a746640e8c20720d5021e1fc80870436074416683d106e9021e8ea81d1010e00441e890c483a307448ea83f90456021e10b85b3059a0af43e381d3010e182c9d6837f064d08ae10b82cd0456437211dd1710cf644320e8c21b059a004400e911d07f208aa078c0f105a607441e880111f9d07460088fd681e308ec0e880f1009e1c3a0bac04f0bfd03c611d81d1042e0b3415e8305003a013c2d691fb040e05d42fc863701e22f1c91541d185a6074411d9005079e3fea11dc23b0f8a085c169824486f31c043874245848a0ee48ea8fec848b47547f7423b8f8a0b4c1e283b284234bb44b986a909dd074616982cd00223f1c0e891d505a6096c0088f111f9216241e58fd683a30b4c12d823b00220b3415e821103a23c44040958909620724a238279024a161a11dc011059a0b4c7e382451f7d0836179823a83af075c12b872a83af40841229048838300b40158fae80cf0de40fd8d391faa08347eb83831f7607042e5930f00ce1bbc380804f0dee15347ec81270abe1cbc0eb84a500de2b720ebc1fb0dee1c043d685cb03823c2417e864703ae04440b686190bbd0e0e0fd91d4841b07ec10691d51f510de62dc85ab1f5208347eb435b8dd249ba1a8c7ad250e3c221a6c58f104a06ac3aa4345900622bc40280370cf211a404c41bd870606f219bc00d089d0abe36a82ae823f01dc08f43318f6649b2197c055070d0cae26d832a8647001c25d41a983520a0a18ac7490c390b6e318842a84ef152418a4119823248ea135c1c50ec9056e322815a8473172411c42438022158a0b2c71b069a059211bc673045f007c33841c38ebe483a0b3c24302ce52843088635038608843d4874101be08dc27f86ad11b208ba121c1670c7608da0eec7931bb5059e12187a9046e0b6c3a982770f5208dc12182db28e205f446886350c22070c13587830442131c28684610ea652840ee8a5b25da07f4405849b091a059c39491eb0646071c917830b03f60dcc194c79f0f310c8e16682ef9e060f441df906884d71ea411b824305b61d4c177826a845f1844a16822f04a325cc12842ef8f5208dc12182db2942037c3a9834b0c6a18440e1822d03fa236424682bb09e10b6e46886350c22070c3bd877d0e36209411692ed1a42099c20f80130ede13fc1d285d703d607bc18542c38ec20b0c093846f1f290b0e23684871e290a8e83f82a31f7211bc84042a388da121c7d84243846e5284121857b04ef1414135c34b04cf296c9768d2104a3002ca7b4243a8e205f43d48635294218440e18463073615fc2e485cb028e160438d83d9048508de59d82368487528430881c3275a194c38d8147073508de30889910fe6084e2d884f883fb296c98341ad8436208a097c5c9003e04ba0d3cf2d2056090c850419f9a6e0d820cbc5c30801064605c9152831306241e781890c9a106c1ce880b02fa0644a2285c90baa404c10c828e8323193420d85c90baa0864326841b0b92175480b864d101605f420d839d0312159c3a841898c9a004420d85c921e905d62d682128263172c097c277009d049e0088fda8237191409840f9803e0cca07ac2a3168e1b8417440eb860606ca057d12500ff027c81c401f809e13542fa85a70cce19a430f800700fe007c0058013003618cc133817525e203ac99d83f910fe0fcc24680af065a03d400382ef002213a4992817301f21094219811b033e29a207cc0f9085229c429c9145081244e207ccb9b159a14e42c140f58026002c4bc92c702fe062428740af815e004427481630b760c0c0c840eb809e007c00980070036002c333817504ce01fc2fa8669042e03ac0b6812f01f21444135810f009e19a433385f500fe007c133821701d603d207ccc2701020ff207ac511059e)) (q (ReplayFast.packedGroup 6 0x20c00393d92a621ca43ab87f10e9e372c1ae834b0e2e06fc0e5927d03ca1a0c96081ef0baa07c40fd82cf04ca0f5c14f8fd7208245c41cc915a853f0edc89a9035227e1f247e54265891a06820f7c21901ad07963d487570e9e0d2c38b81bf1b962e4408c41bf84621b940448400803b0a7c3d481bf003906062b68580803b020c2fb85c90f52282c32d8007003a09941fc87a3059a0abc146401d81061ea40c0871b003a0fcc9768734803b10040f28167003a043a0e7c083000e1ea42b4817b039e1d5c3a78b9106ba0b3438b844b0baa07bc1eb837d055f0ee417641cf86320bf43d4856902f6159404182e1000e54c431683f9039e0bec46f91d502ce04640878b470efa112c2f185cf091a0abc2c7431981060b8417d8bc085c3001c3d4863305861d5c5c8835d0ad2172c2b042c3aa4e2b82151c083072e002414f95310f520fcc63285650ad2140c0be876700d601948ab429f8f52549c56441cb8c9e4962035c06b0e95020e31a85b505c2004431a85b50eae16ac9c387a90e9e1c6c1968dcb0fe216e41ca83910aea16442b993d92a621ca416181ad0d064b0446a8df3088612e40fa80fb053e020c2f241ad8e0a06b491d941b0036068415141ad83962fcc5e98b6f17b206b491d41cb80ce48bc3de81cb0c720aec09d83b50f810a7e5f9829f17b10b0e17d831885470c5415182c304b23f6218cc5730b5618d42da83910b72004418c8dcb072a4f6491d8683258212e40fc8218863307ec3ab87a90e9e1c6c6e587f10e521b94a0d92ed00360684917835908fa0c541a3878f02ed0c56396846f090e457a17ac6db04310b861678756841b0a1c200404d809a0832164c04d0699046e026811a819301340644129809a04a2163c04d08810af6026838a8123013404840a3809a028a14ac04d0639099602682648527013420b4051809a0142141c04d0d7506a602681a884b7013418a424f809a1a6211dc04d0505086e026843e841f01341074151809a0542100c04d09f50796026857a8087013402141e3809a079205ec04d017906ee02681ba836301340d841ab809a06aa0d0c04d0341064e0268192830301340c04171809a05c20b6c04d02d905ae026816a828f01340a340df809a037a06cc04d01b1075602687a70e32051a08bc04d000e4a0c08b851e837f1c042b2406f8cde17d40df806f0cc906fe53f8071149d06f624f843315610676026814d07da054c0df419991c608920c3c295284e102c658853f195501d6242807482ff12649d5412b8dae2a2421a8c00823b55b42a84111809a0442055c04d0f6a191c9358aed0156185a07dc087202d039604382e0812750ec4b9819c810b1914a1d863c80eb120c093406b88521142031c6450472312201acf591f9e454409d85a3038e01ac4248035224a09648aa85b107e64504274838100ea018c05f80c122121a440d2828b07860c6416382b90c9e07bc1ec4063806e06dc24b80e517a21f64031851a80cb529481c8fcf0d2a0fe443f8f5907e60024005800d22a217948a084e9027601d4035885300ca15bc33b83e10a261172032c8c70702168c34a8037036e1a8c350873d0dba445404286030c124314118830d063244240608d61092e01945e84085809a214c1c087fb07be0f842de84070a260e9c22e80850d1a1a2407d8a0a80d704ec3ef87cb100e024c001806b05c9028633c84750186303a04ec3d10e0502168a985bf2265020e1e8854a80f30f14140407780220a4a039c06d1505014e24a8650809b0044043875d009a014c36e811d19f5014e0298e2b00ee34e403c836502fe061c1b1807305920b44700815f021a027404283f90ed901ce0298e2b00f21074042404d80ee014c715836502fe061c1b1804d0dee0b44700815f17090136711808319f6388c2e08d7d0b3201dc69c80531c560b046fe803710fa1ffc3dd85e70ffa2024060807903aa0d8c3e986f90432341402681e3134e2f8454680732771014e6be80771a7200dc67d85a300a6388c100887d100622bc0508e15295237f433d812b0d42121c70e412b8dba33ec029811d83aa0d9c1b182190615028667d8d7d00a6388c10080771a7200dc43e88050fba1ff442f867908ea0dcc22392750a723872029c21b1afa01dc69c85a3006e33ec2ec875d05ca1ff4401880910be22bc0508dfd2952385433c80c308ea0dcc04c844529361e4425e812b00a502866be80771a721d741728803115e20143ee87fd10be20744048cfb043601342ec85a3006e3394060867b298208ec70a847506e606f4223949324ea0264a4d8791023a12f40cc83750142351a11dc21b059201e424695070109086e6be80771a72168c3ae82e5100a0d143ee8e15295237f406088f280ef01dc042408385920f3470740798022020c03c836506d238046ea93ad294e389412d8d048107086c03c8087010501e61678079011a021c0424079810e01e20edc4bf29c9075e0eb90c081733d8c05c9154816f02dc05d8f8e81e31ae405c80bb1ec9021e16a808701e2042e008915681e30b54043838307a200448b84087821603c415e823b0b2a021c01581db294a11841278731026e0ed41e983d1230207a48c1424f859a076ca52846101e200ac043823b0b2a042c15e824f0e5e0ed41e89176849f0b3411d83d12355076e1c182cd220203c401580870476) (q (ReplayFast.packedGroup 6 0x61e2f885f5003e17ac00387b30802141c0c383eb08a6163a0d4c1a90476068413f84c1050906d62f8848d072e00342fa85eb000e25741b894ab0d0a13043d3821f0591005e99d801f002e06d43e980111ec506d600f81fb002203467ec915d00560342014c34115de14cc57a4017a676007c0fd8029036a005c00880d083974e9c28840d181a23f648b9818d2085005e99d838d003e12640088fd9208604ec237801700ea29aa0dac01122b9063617288050fba1ff442f8373054214e493a409985ca200c45788050fba1ff442f85a3018619e41b9844524ea21c404c411b803e0cc40b7818d091a046a0c6c01f0be217d42f5818d066205bc187800708020f9c2c78693056a001ca6883930a1e1d64012418d803e0cc40b78499023504568aa903904ae0b3c88a411380fa0632077c5f50be25542070c20d27e632fa041c7b3046d005e2fa85a92956089433b8681000e03bc14a87b3002e007c070808322ba449ca83878c81c317d41e785111fa5020e00f821703f600dc07087fd217e44bca83808281c317d400382250d0203bc14a87b301c2534429740e18b5217d4a5582250cee1a0400380ef052a1ecc00b801f042e03841e7851122c903862d483970016541c40e80c3044a19dc6c68e21247609641188c931ea1005e2fa801f042e07ec8a68fcf22aa00dc85f87fd10be005c8929507067d005e07080170e1212b40f240ef8bea089433b85a92956007c10b81fb022603bc16882d70a1a12b408a820902ca09f464a83c50ffa45347e7885f002d05961139038822b107406a40ef8c8a17d408982250d0216a4a5585eb2a7230c413691370772453a06fc7b30a21029608a81f480eb059406f8075000e4b349ec83550d5a1ad435f80ef039606d40f382c12a9e02942758a5b11be4c520f3c07527b24b0a0dac7410e8e0af4141416581be01d416f852302c9037e043807503961d340da8163021e0b2c0e580750b5e1d343a08747000e553c36081e701be1ab446c41e78c2216bc3c1868100a20f0a0dac07505ae088403a81cb0e9a07240f3801127b20fdc0da836d000e029c93742218c66072a0f3c0750396079c52d421f8e921d0c06f41cb80ea1afc0e5420d83ee05647cd41e78582553a0e5c1cb06aa01d416080872a9e4f8419241cb81de01d435e886881df0d5403a82d702c5029e35686bd11fd01d61aa807501de058a03ac1e706aa1e8c03a80a705f60d5404381cb01de4b349ec959103922f3c106841109561c6c64e84af285a024c13c926f042a00448e0420d98ca1444297407581de072c9ec8461041a144403a420d86aa1e8a0f3c633014e001c33e87a71b9619b20e5c307014d05862b8821881df564407986350c66058404380ef014e07ec9ec8307066653442758edd039505860798ae481df03bc0be818507f20582077c0a703f6001c9ec8087060e03a407980ef0a2213ac3688633039749bc1bb40a7ab22021c0538355034a18cc1aa80870396564405382bf2a9e4f640f3940124dd072e053816586aa058a053c3550396039404380a7259a0724ac88bcf041a0fe4208812502ca1b1a106d3d90e5204d41fb937b10162c7c00881ef0c6649ba0f7d0391f9e1d8c8ab41cb814e4b340f783f9061606fc46f81d2814f072c00380a7012a0fb2053c1cb06aa03941569129000e029a0e5c35527b256445e782fd00220fe40e5863324de17fc8e041f18dd611ac54d41ef82b21d5a0f2c509229d077600882e880eb11dc23f824500ea400a0edc21f044106c602681e3036106fe1fc81be839f05441ab41cb81624dd20dfc22b066506ee24781da835b16bc3a3862d0376163a0b3c07b0a2104fe0fd809e8123007c04841279102151206bc6f701ae04763a680fd058d035e16a808385a2035203dc7a900f600743198007127219c203dcb3b003a126437c87d302fe1434005800d0d5a0b4400e84990106001c3d4856902f205ec0be807b0302035c31683f309a61ccc59b40d78f520f8c106875480f7131425f82c924ca06ec0628287041e100200ec01d08c2020ca47807b003a0044068c72d062a3f44236812680f703443d4807b07e62bc400e846101ae159422c84bf0106523c1fc81a10a06242c00887390652121c26e40d18f5201ec1f98af1003a118406b856508b212fc0d085031216020ca47801101a21ce4243832881a31ea403d863307e62bc400e846101ae159422c84bf0106523c0b381a10a06242c068823f053a0efc87540d18f5201ec2b283f315e2007423080d708b20684281890b097e020ca4794a5002203447da40d7803a1184041813e81a300740689091077e41c2068c487062d01ee00e846101061ea43f88dcb027e0682028c1eb0239007600e82c3039e020c9ec95310f521ca4028876f10d25294a478c65072e0034217834b01a21fc43a78dcb060e01ec0d640d180a21dbc041948f05450146043801103ba06fc1fc81cf0f52035c0688bcf01ca014408740d7839e00743d48565037e0fcc1fc8af103ba1ca404182c30ad2072c316817d000e1d1415d80d702ce086408a858f0cee0794246858b0ae201ac14541e5a45e07ec39481770646166443e82f510061efc39d41dd8f5215940418298839741048b891691ec2451c2d1803305323d847eb935500620ed48ad81dd221906fe3d4856902fa159400e82c3039e) (ReplayFast.packedGroup 6 0x8c01280170bee1724838824d227d00962d595510bfe4bbc2fe8c4923fe171c12388d1003a4e9c9d787c3049205ec22591a28047042c1dc83cf017a541c2d583f500820c1c3b787010dde47fc3108023004a091a05ec08702160fd40fd83cf077202f4380908923fe07fc4b490b8817b07ec2d5930f25de42cc0ff907081770fe408585ab017602f2065c25d083502f61e783b924460dac90240bb802e0c1c2fb85c90772481205bc701016e013c13440b78c8e039a05ac5c9015500160db800481571f3400b8438815302ac93f40a391a249ba034c2dd15a101762368da880b7005c10c405785660e2202ac0550169012692592f10cd9008e00388c90c8a4bc402d8022806f108c16c401f8cde005e10b80172b2e007c0088036804b001c4058063066e1b4200fc0110bea01a4012804909d629e400b87b324c205ec2f885eb003e001c19880a9046e163c13b80230809012610b85f500d2005c012801f042a565c48b8007061e0cdc02b80490cb20d8202bd597122e001c1878337072619640cb4025842e007c2fa80170bd617c40349225000e21a41fa959702de245c01284a30b0a11349df80b7014500960b788692b2e245c1878007066e045c0208081094e13b402e80250926015c32f8041000e245c040810324c6054406e8173049501a610b8069002e007c2f881fb1f36459481e8fd30caa21a402083f508c2450c8b086050172459c2499165207a167c7e9853703ee498c09a82c50b1a125a05cc59f05ca1cbc3454069802e14ba01bc0370bea245c00b801f00d100de00b801f006e01a60708f9a806f00dc03480b900264bc40568e8a817300dc2f8801f017236941fd40b98bea13ac03485eb003e005c01b80b7099e1dcc93683a7002a00242f880070776076c07980eb000e093c099831b27e6035205bc18302f6062c74580bc80d3005c05b8105031605ec03480370be2007c2f58007017254e41dd811f09c902e66d2922a816f00dc00b85f1003e001c26884cd0776369405b8081080502de00b84d10be2133406680070f061dcc2f580b70d3a03cc0d040b7803e005c26685f11b4a4fbc2024069989200de01b83f5244900de077801f006e181c2e14037802e17c42fa85eb000e00dc980861b014611342754037803e48ea00bc01f006e085c00b83c50519005e00b801f07f625cc00b801120d603bc3034037803e005c01b8011225d00de00881fb003e005c10b912b206600b403480b70b3e17c42fa85eb0502095c88881cd1aca3f24819859f2256001c32a87fd1002207442f88a70172189c3948519058a07c4893910722fa342429c803681733f242b786030b1e37cc3438685061a441c8be82a8816f40cc2cf865522621cbc1408257222235947e482e51006200445788a70d4e23b2034c017003e1012025c0690a1d00e6893809f207500de24b80392065005e01b8017267617c400f80b710d211842468217008207ec0088fd5207e45642cf80c3092e012c17540b7803e005c10b8338811b40d412c8f54806f005c00f801122d5005e0fd801f2676005c01b80cb016e17c4434848d0172023410b84870d2a034405d920b005241ea05cc5f1016e21a424683f5003e05bc2928007006e1a5433e80170662198c2f880b710d21234020933b07ea0792046c0370e5e007c05b816f061e023406580070d2a19f400b85f500da02e446893a70a9e2ccc5848b6916822c743ce813d08524e0a05cc0370196121c397801f000e1a5433e8173002e01b42cd85f1016e21a4246816f07ea17ac0fd86550172180c2c28627094622ac45688a90fba201c45782e52246000c83981352b1102e62f585f1016e21a401b80cb0e5e007c00386950cfa05cc00b806d091a0fd401586550b1e19dc2cd872f090e23b446288c10fba229c07186270186181490340b7806e032c243801f000e1a5433e8017016e1cbc05c848d00da2d3205cc01f0802046c10b8288816f02dc05c40cb802e4cec065848d2a0e037a065c01f006e005c99d86550196118407883f500223f3c7e88fd91f9a1cbc2cd86050a2a189c455843310c103c600b933b01bf198405d85ee819717c42fa801f2a0e0e5c004800b030e032a01bc0170be200dca8383970012002c07881b5030e17d400f80cb81be19c201bc0170932032c01b815b042e41120adc0bb042e41f2065c3f501e100de0e3848d0932005c99d801f03f600dc06880bb243900de00f84010bd617c4003848d0622071c24c867d07264cec126824121a2498c0f281ca805300dc0c64017842e056c99d85f10bea007c2f58007002e06a424c867d019649b4014801f250e065a014c499000e0fd400883110396079c3978afb14ee00a446884ff158a29746da8ae683cf455c37983b9264a522489f41cb826a4e9c0f340cb803e001c00b81a9093219f41c9815b267617c42f587b303960fd400883110052032c0f281e783ce1cbc8ab86f32649079e0b981ee83cb025400380631d16040c0c281c90aaa1b420e5c15b003e10040e5811b87d2046a0e5c01f051106a62fa80df02b6541c2f883970012002c11781878bea007c322924b0802184c982850c82b717c42fa801f0bd6001c24681b52a0e0e5c33e800b001a072c0c381a90802056c28640178be217d400f85eb000e005c2469507072e00340da867d0396061c0d48647032d)))) (q (q (ReplayFast.packedGroup 6 0x11601f804500c6179400781bb001a05fc8e0404580e201148cc407185ae455c8a980712072166436c800f019a00fc23082cf057e03dc88a910900ea350433d8803115e018c25f80730e7a1a7a039c4610dba1a6c28592d1065501c600781e92331018e3cb9152807f003c03191c103d2018c36c803f1f9e018c8e08045001e124406682d7059e03dc88a80750e7a2fda031c03f1f9e4cec007870120d6238c97b403f801e00fc38080630b9212fc1d1850f0bfe03441984063810e018c01f8701001e41ac246865d040601ca01fd153010e1e5c0389109001e12fc8a99039007e166445791c1091a143436e86f9291a455a038c00f097e116c24691c080c700ac00780710fb6038c060910900c6454c8e083bf091a1b8c89940638172003c01580710fb6021c07180c122121a440e280bf00c603b45878691038a080c2e582f10576163c15c929d0452063a076c00f091a41aa031c5c9097e50f42c7845f07ba0fbc03140b9805601c43ed80872072038c0609109001e02e425f845b091a44948a892b3040609ba05cd133077e454c2d5906a80e3021c01fc803001e40e401f9157091e1a1408085b51a82454c37a94e30bfe1b0c00680ab03aa2cda01fd0391006003c17286d904061c0432e858b20d5003e0438071001e455c24c8461007e1b6403f403f80e2003c8ab849901e1003e038803f010e40e4007849b1f9e0b940fd86d904061c0432e400f810e00fc8a686792382454481c9125005a32540078203011e455201fd14d0cf201c423087fd1006217c05c849b1f9e45440618d57088a450425683f507e63d6401f915481732014423807108c2449401785a1071d01c68a680b922ae021c81c85a301da3f3c03887fd1006217c45780a080e303b47e78087207202e48ab82e503f61b6410187010cba01c2076c087207203b48a98d4101da454c3fe91b710be453405c808701da1b6481c802d22ae0afc88491510e4a12dc1b991410e5e0fcc8aa40ed810e40e405c9157229a4cec8928471057e4424076909f04c21ff442f94930e023142076c087017245348ab933b224a11c433c85cb01d9023e2d3808e81db449481c81410dba034408a40b98172453416b8fcf08de454205cc0ed010e080c05c86d881db03b47e793e30201041637a810a81db453437c8105224a03b48a9810b8156059c14840ed820a4494a5290390582442433f8d410b321ff4a78885f01da0fd48a88d57228104161c68101a38203c605a906a80ff4494043807e81df0aec88440ed9eb204e4168911480e345348ab8087224a01c48928473015d01c6061807105cd03ae2e48022814f1d1c3a086350c5a001ca1d80a724fa1ab42c7853b028e0fcc1d840a78e9a1d1c003837b02fa029c21040e78df212641a940e181b617243d540dba3da0c1ca9540d7809e13e2069c0fb06b61b62068c5a7004502e62e580aa80bb524402e406f829e055406c40618afa15d4011405181ae0182023c01525e500fe39788af110a373c2a386dd01b50096107874702d606b2011c5fd002e17da00ec0050b560094485803f0bfe17dc1f980230b92349c20d8047003a49bc0d2403f921600142d58017009e19a498b91d5261e4cec0a3810f01ca0c8456f4025800a009400b85d2804b17fc0028023008e0352011c017126216ac2fb85cb000a196c2e480230a820094200897304a5009600b89310b5617dc002865b0b92008c003871f0c6e007493780870349008e1cb8007003603b407280d305620d7c11882530c6e129400e850e800b0fd40028023002e0c1c06f4023aa0e0fd402085ab04ba032c405823925de001c0704005810e009401183f907ea001407382cf007e01442ff8655002245448a0903922aa3f3c30280b880a3021c002803f01ce16acaa8806f07f2010400b85f70cb6282c068805106920f52068c0cf051900fe07385ab000a0b3c0378087004a541c1fc804101a2005c2fb865b0b9203ac0ab8349007e0aba075d263055d039ea83876f004a0c1c123800500de021c1fc81110dca0a32037c005065a0094a8383f90b561714073931b0bfa001c46486470ede091c209830505fa01bc14794bb0831039e2d580ea800b021c01285ab000a039c075c017060e5572073c5c52a0e16ac1fc931b0bfa1904323876f048e0f5a002c00507f2021c012950704e6034606886710f66091a068c2dd0bfd00161fc80870046541c23083f501ce03ac2de85cb0b92034407781b922a245048aa8005229903be24683c681a317b42e4950707f2005c3ab830324de037406840eb802e16ac18385f681cf005ca83821501fa0c0c93e93b304f223544a881c881c3040436840df8b5624c49b685f681a3088c05ec0bd084e2d9c63a8cdd1b6a332a05ecb4118be32846da8c8c804b021c012820303f60fe42d585cb261e0d442db4025aa0e009407983f9008202ee16982cf00ef498c1924025aa0e07ec8ea80250e02129417e86fd0dba16ac1fa8007017617a403b86252aca108c00a811102da1c7422f40778e0201da05dc5ab0bf60624034407783f6475403b402583f601042d595510bfa56142e280250102130c9318d371be604942a0834928bd00962d59551004a01de1e7840e804b07ec2d585fd0b7a0fd4aa880112a0e11841fc848d037207fc03b4023817a02ec043810b2a0e16ac1fa83cf0772) (ReplayFast.packedGroup 6 0x17c01d4047808e0bfc02c405f941601f429d40258ad60174008806507fa00940ef81fd09f2021c02a890b0231009600380a7082a009202cc065083e01640b0405d8ad60044032805d2ac6021c02f405d80ba084a02fc05d0ad600447de83f3083e106c02cc4b5008d00ee2b5830300b2004403f803a80bb013c4c883130c1a044403040598ad60c0c17c8305002205d401d8065006e03ea023c0d30075011600b86f7018500ee02e800e806312fc0239496803b021c03180590e0200ec0228973285a00442ec8031003a0ff2022c70100fa004402283f920d500ce0478701278e021c00b93a7006601f4068830b0a1e0ffc0b181c909ee041c04b809500bd023e04380628077021c01d8063809e00ca01dc0b70c8e005c0438061011e018c01d8275026200ca047c647002e1ed4a1f813115d9018e05b80610c8e005c04380d5021e0244098805507b20c840cd8e748077004400385d91be60164018804f012200ec190926b01de039202cc087006500ee047804e8067005c06a8325007634dc05b943f00660b0403180592551018e19280d5007637cc019831f02de34dc187854f0c8e0514a1f8011001e005ca02926b02fa06f4123843d067a0cec366805302bd00ce19280d5007637cc69b8647016e05bc3388327246206149f9926b0b9600cc072403b864a018c0304031806200ec37b807d20d500ee16882c1010e00c416b803a8187018408e8990807745a4896911d221a3f5c2bc84c88063032406b80310df2458c9f183f91fae4d547b0847b001e21442ae83f3228e00ec8ad849303222b5a01dc0c30a2a00ec093403187f2032406b80310e9a021c121403187e6451c9f18fd707f23d842d783a10062456a06bc6f7006604742bf80e7009e349a064d1690dee01f489c83b9001d031e0638433086a2d7a063ca590862295a040c0fd0d6501f62e480d080ab171c068405381e6035c0298159198d014e06b805502b203f401e80f700a60b5c06b805500fa031c17e80050212103203ec0ff00fa01540a9814d01b24cb40ac80fd007a03a44a386d101e1014e16b80d7007a01540ac80fd029a054c02985730afa138408080c902e206740a9814d02b203f404086b08193062c06382fd019204240f186b08203056407e803d01ef04040ac80fd02a603dca87405382a6053407f807d00aa4cb40818bc7052603ec029410380aa0b5c06b84d902a6053407f815901fa251c06c88b504f103fe18380d7812a0154996815901fa06743ca407d81ae01f207bc1710339035e02a83f901ad01f600f82d7029a054c01e82bf00aa056407e809507da06740f193c501fa01f40df862b0c620a5a03ec0fd00fa03fc185830f05ed01f669580050819015603e80550a1a015437f807d02a615a4284405580fa056401e80fd020203a4081810502b24b4407b82d301fa05340a9803d01b205c4368819d00aa18a410c950720d504160ac92d10a060afc07e814d02a60c2c364810703c605c41f6410382b200f40a680f701fa054c28886ff0e024c9c04a810301b2041493e806501620fb2082c1bf0cdd040604a810281ef00f40ac80fd029a054c04a8103128e0362078cbc700c903be4a3811281db0b3c259402988da00a2042c017010901360c1804c8173060c05c401b8016006a071c1af282d033624c810481831c4425540bf80222d1a05cc123024102be07e82628103078c1f6407f8dd203ea039c08111a9006e00d8081040901c6308947704590196937800e80c7185430c811080bb04ac9eb824680a704ac0074051a142069c11e82551e950116043810e807f004400740358e5e144c2a140338b52008a007c03322a6003c1e9914e806700fc01991570dee16d4007914f077a018a019c00f0a5e00cc7e780872072003c8a7803503f60b9440287dd008a23cc88a80c101dd00d601a910905764454022c0872072003c8a7869507a6454c002829a806b021c81c85a300663f3c007914f09021a5406080350fb61f7440188c505ca52346de86dd22a600142d58203067e013c96f403580663f3c00788f3229d00ce169800f229e00d48a9805300661b84028403380a604541fc8053008a4424165915722a200d481c91530b32019424a914d00ba40e47ac8033006a1b6443e915280cb014c5728114808b014c08a80350db2011481c915300a21664a4688c7100e52fc01983f91eb1014e01a86d900fe0116007914f05ae455c23c9150806b003c8a78045229a014c23084650069014e8a8800f00a614ba031c0eb2265014e022914d2072003c2d58115009e4f8c01687d10406455c2d18373039a1ca43fe83f3109a45043f9851529624312028d3e322ad0116029803f801e14ba01ac6512249003e043803522ae040401a91570df2003c247803f00ca005ca838050806b003c038848d00e240e4039806322a201147e78487006901ce0389151008a3f3c2439039007e003c2c58219006b541c01a4071808a3f3c8a88487007e07ec0574045808a003c2488065294a4702032c03f001e08642c58062808b4cec00784910e02143425f906a807f003c01f8461008a01cc05c915700e24ceca8381e900ca0cfa038c00f007e1184022807120d502e637a80ab03322cdc0ea85fe80e7003c01f8461008a0034066949f289d01c62e484bf292e0e8c00a92f30aee1a34471825d0325)) (q (ReplayFast.packedGroup 6 0x2e00686f70b52008c2e4800b0819003600682d1010e000406a80730649003616880330dee16a401185c50b9215fcaa882d105ae17fc18181c9225210842a880b924fa05a4032400b801a033400580170f9e011437a85a901560184aae85cb004a009ca1d840507f6006c1f8802b075609ea015c18502fa4b6c29440278056009c005801724f900ae0058017019a1f3c83540278606002a012c011001e02ac2e3800d0016005c3e786f50b525574025926e802700ac7d6400d891e1bd42d485190016011400b800d00262cdc10083e30be5004e03a8682801b004c24785a90dea14640058045004a2cdc00694e3080900960058045002e1bd4200840507ca078403d820124de13d2009c6f50b52146400580170f9e011404980130c3602241f892ed06964f442f94013891e16a437a8519001601140098b3726f61c649ff83fb11aa1002009c00b008a0034a7183fa80170334005800105a20b0405a821107f5002e00586f50bfe066412d801c8017000424c86f50b5202d498782d1010e11842ab83af013e075a004cad900da2d22003c9a120d50006000800901f20fe400380750012000407c83f30016005c1bf8087060e4e9c1c9912926d613ac28883491f12099c0a1825e80170024000808700b603e42d8801710ce0c1c0038397274e0fcc0798195258e3a2c63084d7196a291a003c0090c66004400480070002005c8cc40078012000400b886706fe001c2d883f9010e00943d9808304e2009c0d588d10ad215940bc85a510ee08b40058013072e05fc02d848d056e1a4a012c0090c5600042d8830707e6021c1fc801710ce0dfc02d802503b20cbc630803705ae0b3c15f8da500e21a4c0f5821c806f0c0c043922f007e06f40088739062e07ec17781c329a21264246852708c21cec8fb809916c5009601b828a8013021c008800f004a002401d926e804b002493783f3083e000417d802504320bd42b8403b866600960438001060e001c10a85a701b6017c02a955d280a349c1fb8973023100260128001001201142d786372ac6349c21b83070c1e1b0c01d8043265a13fc5758ef8808716bc0008d270fe60b4416080af0606011411a9100807700242d782d1008d0026000803b0b6201ec1f985e1010e18dcab18d27009a0e5c0048051009e015c021885080af01842868a79148d013e000803b07f201ec1f988d1010e16c431b87f31a4e0134572839700121784ab18437001a013c02c806104320bec0fc821d030a0e142a9405187520e9c02c841f00c20bd2027c4df265a4dbc9b592c7032a14343b9845d10162d4a026c03b00f616c446886370c0610dc69395630fe6021c1f983f9000e00040fd846107261dbc030804d265a038c27f848d09361d6c575801102ee003c153804e809b00ec03d85b111a218dc3b7806108c2180c69395630fe6021c2f083f307f200040fd804d070a0b3c0bc81850ace004440584ff091a003c57582a702ee013e05e8069036e077428b80bf0bb6177434b946305c9013601d85b100f6011e04383f90aa500ee01d804d0c6a2cec0008051009e1ca400383070a1a015c023833280af021c00081fb00d6038477c81c1091602cc25f8373013e471a028d47102fa2cec9ec87a90dbe0b3c089830701021c1c28680c50d6d013e0089208809b349c06d8332808f169c094807d14161ea40c0403b8ede009469380d10665009603d80e1066500060008025002201ec0319198804b00ec012801100021ebc02386f1043616c40e940478aca000201dc0250bfe004401d83f9233100ee01285ff007e021c00881d30b621fcc01bc3d1017d00960438001274e18cc3d988d1275e05e4012813106fe4cd40528013258220442d2402580024ebc0be88d1010e4e9c315863324d600941168357003a011a012c001275e05f4935817b02f21eccacb88d10c6218ac00380250e0214140df802700ae0944408402585560c2a000c03f009e01fc01d80870116091c07d8969000218c4315837f013603ec01b83db05b607b410540018076022c12380fb12d201fc4338631000e00043da802500a2009c179830106121b2a000c03b0116091c07d807f0c5600040339545045a204409681b3009a0362033c03b0116091c07d896900ce0fe477c4001811600ec12380fb00fe0dfc043800100a20bc403880468003000407d806f00ce0d249bb406f82ae06c2033c0870022027405f4001826a03ec4b4862b0c66021c0088183030a08cc0928001039e01bc1fe806705760b44015873b0f8218e4243838705c60142000c10f00020fe4606408b807601fc433862b0c6619143748e8b03b20f049d18185015a02c4045817d030a18c4003808f11ee0574a4783fc811f062c02982a50391022e1bf808700220e1408788d5233101fe01d926f025601fc027c03b07e60cca01dc5a7009e49bc0a5803b07e6023a027c011000e18ac097804f026208ac048801d00aa143c288907901520df403183f907e6022c65a404786de0fe402384f4811f13e4008806383a204bc835405d8b5603aa02cc50310a101463b587ad006d011e1e880508077081c0654025860a00943da804f0ce6191499a8011001e15aca14803b07ee25cc043804f01ea0b44087403b804a013c01d40258ad60044032802507e6021c06f8046804b00942b5805d0022019431a800707ee) (q (ReplayFast.packedGroup 5 0x363e9800c803f006c007801f000200ac91d83cf07ea32fc38080248057024c010830700b9006e00780010a5e01e400d8701005601840cf4007800e0de2015c007006500260038008804b001c06f4021800e188200bc0071415003601083f5010e00040018785004a00ac006904122e245a400b802d1fae121c2a586e500e64dac09a8137076a456c886848d163d00ae007800107a2010a012c00101ba0fd4007808700820004012841f0056025402981c927ca0c92015c00100ed00860438001000a0082012c00700ca01ec01740218002000c0078149048200ac02083f5072e1294010826b083e039406790c9004a4332010c007001e0004051801f265a01ec2b385650ee2008406e802f800e00ba010c179008200841c2402b800e157c00783f50082000400185750b720e44004802b2082095c120839f219a008469b8567083e0192015c0010cae000a013c007029500961e6800e8047001c063401f800e019200ec08700224cec00b81648037001ca194017800200140e384e4800b014c01e80ba8007000c002912f0036459499d8016800b0f140074003800e000c897800522de002c04387b920860f248b2813f029500163d88003810e410c00b8fd9000604348b2800f0e0201741dc913c800745ac0038fd9001645cc24385ab0d9e42940ff82e5100a1f74001813b000a3d8a00dc3cf001d005e8b7800d87a2003a003c01f003600341858087000e000400b80d506864bb400380010801003601182f90036003400f803f0056013c00e82bb20f2066c48b850f075a004400c4023803600ac01180070075006e3d6802500a2006c00f800d004e091c01f4027804a1df4323805901f5009600d8055003e003401f82470c8e1df43808059079e009200dc7ad0089003600d802b0f66001c00080370c86003200dd5970e0200aa006c01b0809001e015800b000a016c00f802b00961c040008007061600443da834f008a4b04024906a800f00ac02580570cea003400380470e02144400f800107f603b42f9858b004d001e00f804f009a153c0088006801b00340154057809e00ac025870105f2112c02b817b275d012e008802b0016012a02dc01d0055016600f87ad05fa07ca02bc01f245901563d6803680a30004336404f80020c3a026c00102dd00be0178af90852327a017c435084e2b4a009c02f005a004a025c0050a5d011e04a81b302e1009e030802707e10116000926c808745bc8b8872f22d100ee0008404806f00043384033a80a0192015c0010cdd009e04285fe803f000400f4025810e103a011c5ab2aa1006e2d58022802f000439a400d842a000417c943f2539) (ReplayFast.packedGroup 3 0x11001e000c8cc8001000a00340438024800b003c00183cf21e9000e00780190006001c00240038002000c00585d9001e006c26a801d000e1c04013801703f6007c835906702ca004c0e687fd100a200c42f8887115e00540188c11001210d41818adb1572027c01c81a30dce02847e44015802e118427f9495002a027c89884610ab6000c89580350181007e02e873f003e527c24683b91f9640d489c80292269007e02083b90119006e00780198a5e006402e852f001e0064183802080330f3c00c4005800a006c8cc4005801e000400f8025001a0f4487a8023000a1eda012c3d128a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33534 : (runProg 6 (evenMask 217) (s33534,get4 s33534 0) p33534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h22 h36 h72 h76 h88 h90 h92 h100 h102 h104 h110
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33534 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7162,(R u1 Z4 1)⟩,⟨Z974,Z4646,Z7794,Z974⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5307,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R Z2699 u100 100),(R Z6358 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7282,(R u65 Z226 65)⟩,⟨(R u22 Z1185 22),(R Z4776 u72 72),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2152,Z5821,Z2152,Z2152⟩,⟨(R u113 Z2940 113),(R Z6555 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3971,Z7486,(R u79 Z551 79)⟩,⟨(R u92 Z1427 92),(R Z4914 u76 76),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2271,Z6043,Z2271,Z2271⟩,⟨(R u92 Z3117 92),Z6703,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z746 79),Z4170,(R Z7612 u104 104),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6182,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),Z6999,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,Z7192,(R u65 Z31 65)⟩,⟨(R u22 Z1031 22),Z4694,(R Z7845 u110 110),(R u22 Z1031 22)⟩,⟨(R Z2028 u104 104),Z5501,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u22 Z2762 22),(R (R Z6388 u88 88) u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,(R Z7315 u88 88),(R u15 Z314 15)⟩,⟨Z1235,(R Z4811 u72 72),Z1235,Z1235⟩,⟨(R Z2183 u110 110),Z5837,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2989 u26 26),(R Z6588 u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4018 u72 72),(R Z7521 u88 88),(R u79 Z645 79)⟩,⟨Z1491,(R Z4983 u76 76),Z1491,Z1491⟩,⟨Z2338,Z6092,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6906,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4241,Z7703,(R u15 Z763 15)⟩,⟨Z1811,Z5171,Z1811,Z1811⟩,⟨(R u49 Z2549 49),(R Z6218 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z7033 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7212 u88 88),(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),Z4726,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2104,Z5688,Z2104,Z2104⟩,⟨(R u127 Z2834 127),Z6431,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3845,(R Z7402 u88 88),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4856 u72 72),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2218,Z5855,Z2218,Z2218⟩,⟨(R u90 Z3011 90),(R Z6636 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z692,(R Z4064 u76 76),(R (R Z7539 u88 88) u104 104),Z692⟩,⟨(R u22 Z1520 22),(R Z5035 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2367,Z6120,Z2367,Z2367⟩,⟨Z3208,Z6936,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4468,Z7736,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1829 36),Z5214,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2598 49),Z6256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7078 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3699,Z7252,(R u4 Z146 4)⟩,⟨Z1129,(R Z4753 u72 72),Z1129,Z1129⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨Z2881,(R Z6520 u110 110),Z2881,Z2881⟩⟩,⟨⟨(R Z482 u26 26),Z3876,Z7444,(R Z482 u26 26)⟩,⟨(R u90 Z1339 90),(R Z4890 u72 72),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2248,Z5883,Z2248,Z2248⟩,⟨Z3085,(R Z6674 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R Z721 u110 110),(R Z4112 u76 76),(R (R Z7557 u88 88) u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5052 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,(R Z6154 u110 110),Z2478,Z2478⟩,⟨(R u63 Z3235 63),(R Z6956 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z935,Z4530,(R Z7765 u110 110),Z935⟩,⟨(R Z1896 u38 38),Z5266,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2665,Z6314,Z2665,Z2665⟩,⟨Z3432,Z7120,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7169 u110 110),(R u65 Z19 65)⟩,⟨(R u4 Z982 4),Z4658,(R Z7820 u104 104),(R u4 Z982 4)⟩,⟨Z1978,Z5312,Z1978,Z1978⟩,⟨(R u49 Z2719 49),(R Z6364 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z7286,(R u65 Z239 65)⟩,⟨Z1190,(R Z4780 u72 72),Z1190,Z1190⟩,⟨Z2156,Z5825,Z2156,Z2156⟩,⟨(R u113 Z2952 113),Z6562,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3980 u72 72),(R (R Z7494 u88 88) u104 104),(R Z562 u76 76)⟩,⟨(R u92 Z1438 92),(R Z4920 u76 76),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6058,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),Z6708,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4178,(R Z7616 u104 104),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6195,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z7017 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,(R Z7198 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1064,Z4701,Z1064,Z1064⟩,⟨(R u36 Z2037 36),Z5605,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2781,(R Z6396 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z320 15),Z3814,Z7343,(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z4833 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2187 u110 110),Z5842,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z2995 90),Z6600,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4032 u72 72),(R Z7526 u88 88),(R u79 Z656 79)⟩,⟨Z1497,(R Z5004 u76 76),Z1497,Z1497⟩,⟨(R Z2344 u110 110),Z6096,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,Z6912,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z767 15),Z4250,(R Z7712 u104 104),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),Z5176,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2569 113),Z6224,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),(R Z7039 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3641,Z7238,(R Z87 u68 68)⟩,⟨(R u22 Z1087 22),(R (R Z4734 u72 72) u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2109,Z5694,Z2109,Z2109⟩,⟨(R u127 Z2846 127),Z6440,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R Z7406 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1323 90),(R Z4877 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z6652 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z696,(R Z4078 u76 76),(R Z7544 u88 88),Z696⟩,⟨(R u90 Z1532 90),(R Z5039 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2401,Z6131,Z2401,Z2401⟩,⟨Z3216,(R Z6942 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u22 Z876 22),Z4490,(R Z7749 u104 104),(R u22 Z876 22)⟩,⟨(R u36 (R u4 Z1833 4) 36),Z5220,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨(R u113 Z2623 113),Z6276,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R Z7085 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z3706,(R Z7258 u104 104),(R u36 (R u4 Z156 4) 36)⟩,⟨Z1154,(R Z4760 u72 72),Z1154,Z1154⟩,⟨Z2140,Z5739,Z2140,Z2140⟩,⟨Z2896,Z6528,Z2896,Z2896⟩⟩,⟨⟨(R u90 Z491 90),Z3881,(R Z7454 u104 104),(R u90 Z491 90)⟩,⟨Z1357,(R Z4894 u72 72),Z1357,Z1357⟩,⟨Z2252,Z5915,Z2252,Z2252⟩,⟨(R Z3096 u28 28),Z6680,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4120 u76 76),(R (R Z7561 u88 88) u110 110),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5056 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6159,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3239 63),Z6982,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z949,Z4544,Z7771,Z949⟩,⟨(R u102 Z1901 102),Z5288,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2678,Z6330,Z2678,Z2678⟩,⟨Z3452,Z7125,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7178,(R u65 Z23 65)⟩,⟨(R u92 Z998 92),Z4670,(R Z7825 u104 104),(R u92 Z998 92)⟩,⟨Z2001,Z5450,Z2001,Z2001⟩,⟨(R u113 Z2733 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3761,Z7291,(R u22 Z264 22)⟩,⟨(R u22 Z1194 22),(R Z4800 u72 72),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2166,Z5829,Z2166,Z2166⟩,⟨(R u113 Z2958 113),Z6567,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,(R Z3990 u72 72),(R Z7512 u88 88),Z618⟩,⟨Z1464,(R Z4931 u76 76),Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u100 100),Z6072,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3139 63),(R Z6887 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4188,Z7630,(R u79 Z754 79)⟩,⟨(R u102 Z1755 102),Z5146,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2541,Z6202,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z7021 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z7204 u88 88),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z4708,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2047 36),Z5647,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u102 Z2791 102),Z6410,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,Z7352,(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),(R Z4841 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2197,Z5846,Z2197,Z2197⟩,⟨Z3002,(R Z6616 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z660 79),(R Z4040 u72 72),(R Z7530 u88 88),(R u79 Z660 79)⟩,⟨Z1503,(R Z5010 u76 76),Z1503,Z1503⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨Z3195,Z6916,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z794 79),Z4352,(R Z7719 u110 110),(R u79 Z794 79)⟩,⟨(R u36 Z1821 36),Z5182,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2573 113),Z6231,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),Z7047,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,Z7242,(R u1 Z100 1)⟩,⟨(R u22 Z1091 22),(R (R Z4743 u72 72) u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2115,Z5704,Z2115,Z2115⟩,⟨(R u127 Z2852 127),Z6495,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R Z7410 u88 88),(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4881 u72 72),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2240,Z5865,Z2240,Z2240⟩,⟨(R u127 Z3050 127),(R Z6659 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z705,(R Z4096 u76 76),(R (R (R Z7548 u88 88) u104 104) u110 110),Z705⟩,⟨(R u90 Z1539 90),(R Z5043 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6140,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,(R Z6946 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u90 Z905 90),Z4498,(R Z7753 u104 104),(R u90 Z905 90)⟩,⟨(R u36 (R u4 Z1837 4) 36),Z5247,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨(R u113 Z2634 113),Z6288,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z7089 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3718,Z7264,(R u36 (R u4 Z161 4) 36)⟩,⟨Z1171,(R Z4764 u72 72),Z1171,Z1171⟩,⟨Z2144,Z5749,Z2144,Z2144⟩,⟨(R (R Z2909 u88 88) u104 104),Z6540,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z503,Z3885,(R Z7469 u104 104),Z503⟩,⟨(R u92 Z1369 92),(R Z4898 u72 72),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u36 Z2256 36),Z5942,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u92 Z3107 92),Z6687,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z734 15),Z4142,(R Z7565 u88 88),(R u15 Z734 15)⟩,⟨Z1630,Z5070,Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z6167,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z6987,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z964,Z4626,(R Z7780 u104 104),Z964⟩,⟨Z1923,Z5294,Z1923,Z1923⟩,⟨Z2686,Z6339,Z2686,Z2686⟩,⟨Z3458,Z7131,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7186,(R u65 Z27 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4682,(R Z7830 u104 104),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2022,Z5463,Z2022,Z2022⟩,⟨(R u113 Z2744 113),(R Z6382 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3765,(R Z7307 u88 88),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1198 22),(R Z4807 u72 72),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2176,Z5833,Z2176,Z2176⟩,⟨Z2976,Z6580,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z630 15),(R Z4002 u72 72),(R Z7517 u88 88),(R u15 Z630 15)⟩,⟨Z1478,(R Z4936 u76 76),Z1478,Z1478⟩,⟨Z2304,Z6080,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R Z6897 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4230,Z7694,(R u15 Z759 15)⟩,⟨Z1765,Z5167,Z1765,Z1765⟩,⟨(R u49 Z2545 49),Z6210,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z7028,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R (R Z7208 u88 88) u104 104),(R u1 Z44 1)⟩,⟨(R u22 Z1079 22),Z4716,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2054 u38 38),Z5660,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2806,(R Z6422 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z366 4),Z3830,Z7391,(R u4 Z366 4)⟩,⟨Z1287,(R Z4852 u72 72),Z1287,Z1287⟩,⟨Z2211,Z5850,Z2211,Z2211⟩,⟨(R u90 Z3007 90),Z6627,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z688,(R Z4052 u76 76),(R (R Z7535 u88 88) u110 110),Z688⟩,⟨Z1510,(R Z5031 u76 76),Z1510,Z1510⟩,⟨Z2358,(R Z6114 u88 88),Z2358,Z2358⟩,⟨Z3199,Z6930,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,Z7730,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5189,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R u113 Z2577 113),(R Z6240 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3317,Z7052,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7246,(R u65 Z128 65)⟩,⟨(R u22 Z1095 22),(R (R Z4748 u72 72) u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2131,Z5728,Z2131,Z2131⟩,⟨Z2872,(R Z6508 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z460,Z3866,Z7439,Z460⟩,⟨(R u90 Z1331 90),(R Z4886 u72 72),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u36 Z2244 36),Z5869,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3062 127),Z6668,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z714,(R Z4104 u76 76),(R (R Z7553 u88 88) u110 110),Z714⟩,⟨Z1553,(R Z5048 u76 76),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u110 110),(R (R Z6952 u88 88) u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z924,Z4508,Z7760,Z924⟩,⟨Z1885,Z5261,Z1885,Z1885⟩,⟨Z2647,Z6298,Z2647,Z2647⟩,⟨Z3415,(R Z7093 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,(R Z7275 u104 104),(R u1 Z207 1)⟩,⟨(R Z1180 u88 88),(R Z4769 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2148,Z5817,Z2148,Z2148⟩,⟨(R u49 Z2920 49),Z6548,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3907,(R Z7479 u110 110),(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4902 u72 72),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u36 Z2260 36),Z6036,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u92 Z3113 92),(R Z6696 u110 110),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z742 79),Z4160,Z7585,(R u79 Z742 79)⟩,⟨(R u92 Z1651 92),Z5099,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u113 Z2528 113),Z6174,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z969,Z4634,(R Z7787 u110 110),Z969⟩,⟨(R u102 Z1969 102),Z5299,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2695,Z6346,Z2695,Z2695⟩,⟨Z3465,(R Z7138 u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R Z7163 u110 110),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z4648,Z7795,(R u4 Z976 4)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5308,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2700,(R Z6360 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R Z7283 u110 110),(R u65 Z227 65)⟩,⟨(R u22 Z1186 22),(R Z4777 u72 72),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2153,Z5822,Z2153,Z2153⟩,⟨(R u113 Z2943 113),(R Z6556 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3974 u72 72) u76 76),Z7487,(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z4915 u76 76),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2274,Z6044,Z2274,Z2274⟩,⟨Z3118,Z6704,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z747 79),Z4172,(R Z7613 u104 104),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5135,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6184,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z7005 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7193,(R u65 Z32 65)⟩,⟨(R u22 Z1032 22),Z4696,Z7848,(R u22 Z1032 22)⟩,⟨Z2029,Z5505,Z2029,Z2029⟩,⟨(R u22 Z2768 22),(R Z6390 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,(R Z7317 u88 88),(R u15 Z315 15)⟩,⟨Z1247,(R Z4812 u72 72),Z1247,Z1247⟩,⟨(R Z2184 u110 110),Z5838,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2990 u26 26),Z6591,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4022 u72 72),(R Z7522 u88 88),(R u79 Z646 79)⟩,⟨Z1494,(R Z4986 u76 76),Z1494,Z1494⟩,⟨Z2340,Z6093,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6907,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4242,Z7704,(R u15 Z764 15)⟩,⟨(R Z1812 u100 100),Z5173,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6220 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z7034,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7213 u88 88),(R u65 Z69 65)⟩,⟨(R u22 Z1084 22),Z4730,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2105,Z5689,Z2105,Z2105⟩,⟨(R u127 Z2837 127),Z6432,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R Z7403 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),(R Z4857 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2219,Z5856,Z2219,Z2219⟩,⟨Z3012,(R (R Z6640 u104 104) u110 110),Z3012,Z3012⟩⟩,⟨⟨Z693,(R Z4072 u76 76),(R Z7541 u88 88),Z693⟩,⟨(R u90 Z1527 90),(R Z5036 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2369 u38 38),Z6125,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3210,Z6937,Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4470,Z7738,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1830 36),Z5215,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7079,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3701,Z7254,(R u4 Z147 4)⟩,⟨Z1130,(R Z4755 u72 72),Z1130,Z1130⟩,⟨Z2137,Z5734,Z2137,Z2137⟩,⟨Z2883,Z6523,Z2883,Z2883⟩⟩,⟨⟨(R Z483 u26 26),Z3878,(R Z7446 u104 104),(R Z483 u26 26)⟩,⟨Z1341,(R Z4891 u72 72),Z1341,Z1341⟩,⟨Z2249,Z5895,Z2249,Z2249⟩,⟨(R Z3093 u28 28),(R Z6675 u110 110),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4114 u76 76),(R Z7558 u88 88),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5053 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2479,(R Z6155 u110 110),Z2479,Z2479⟩,⟨(R u63 Z3236 63),(R Z6957 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z940,Z4534,Z7766,Z940⟩,⟨Z1897,Z5267,Z1897,Z1897⟩,⟨(R u36 Z2666 36),Z6316,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3434,(R Z7121 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7173,(R u65 Z20 65)⟩,⟨Z983,Z4660,(R Z7821 u104 104),Z983⟩,⟨Z1983,Z5436,Z1983,Z1983⟩,⟨(R u113 Z2727 113),(R Z6368 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3758,(R Z7288 u110 110),Z244⟩,⟨Z1191,(R Z4781 u72 72),Z1191,Z1191⟩,⟨Z2159,Z5826,Z2159,Z2159⟩,⟨(R u113 Z2953 113),Z6563,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u4 Z567 4),(R Z3981 u72 72),(R Z7496 u88 88),(R u4 Z567 4)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z4922 u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R Z2291 u76 76),Z6062,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3127 63),Z6711,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4182,Z7618,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5141,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6196,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R (R Z7018 u104 104) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z7199,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),Z4703,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,Z5607,Z2038,Z2038⟩,⟨(R u102 Z2782 102),(R Z6398 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,Z7344,(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z4834 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2188 u110 110),Z5843,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2997,(R Z6604 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z657 79),(R Z4034 u72 72),(R (R Z7527 u88 88) u110 110),(R u79 Z657 79)⟩,⟨Z1499,(R Z5007 u76 76),Z1499,Z1499⟩,⟨(R Z2345 u110 110),Z6098,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3183,(R Z6913 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z768 15),Z4326,(R (R Z7714 u104 104) u110 110),(R u15 Z768 15)⟩,⟨Z1817,Z5177,Z1817,Z1817⟩,⟨(R u113 Z2570 113),Z6226,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),Z7042,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7239,Z88⟩,⟨(R u22 Z1088 22),(R (R Z4736 u72 72) u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2110,Z5698,Z2110,Z2110⟩,⟨(R u127 Z2847 127),Z6444,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R (R Z7407 u88 88) u110 110),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),(R Z4878 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2236,Z5861,Z2236,Z2236⟩,⟨(R u63 Z3037 63),Z6654,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z697,(R Z4080 u76 76),(R Z7545 u88 88),Z697⟩,⟨(R u90 Z1533 90),(R Z5040 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,Z6943,Z3218,Z3218⟩⟩,⟨⟨(R u22 Z877 22),Z4492,(R (R Z7750 u104 104) u110 110),(R u22 Z877 22)⟩,⟨(R u36 (R u4 Z1834 4) 36),Z5221,(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R u113 Z2624 113),(R Z6280 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R Z7086 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3708,Z7260,(R u4 Z158 4)⟩,⟨Z1155,(R Z4761 u72 72),Z1155,Z1155⟩,⟨Z2141,Z5743,Z2141,Z2141⟩,⟨(R Z2906 u104 104),Z6535,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z492,Z3882,(R Z7457 u110 110),Z492⟩,⟨Z1361,(R Z4895 u72 72),Z1361,Z1361⟩,⟨(R u36 Z2253 36),Z5922,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3097 u28 28),Z6682,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z730 15),Z4122,(R (R Z7562 u88 88) u110 110),(R u15 Z730 15)⟩,⟨Z1606,Z5058,Z1606,Z1606⟩,⟨(R Z2505 u104 104),Z6160,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3242 63),Z6983,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z950,Z4546,(R Z7776 u104 104),Z950⟩,⟨(R u102 Z1905 102),Z5289,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2680,Z6331,Z2680,Z2680⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7181 u104 104),(R u65 Z24 65)⟩,⟨Z1000,Z4676,(R Z7826 u104 104),Z1000⟩,⟨Z2002,Z5460,Z2002,Z2002⟩,⟨(R u113 Z2738 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3762,Z7292,(R Z269 u38 38)⟩,⟨(R u22 Z1195 22),(R Z4802 u72 72),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2170,Z5830,Z2170,Z2170⟩,⟨Z2961,Z6568,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),(R Z3992 u72 72),(R Z7514 u88 88),(R u15 Z619 15)⟩,⟨Z1465,(R Z4933 u76 76),Z1465,Z1465⟩,⟨Z2295,(R Z6075 u104 104),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z6894 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4202,Z7688,(R u79 Z755 79)⟩,⟨(R u102 Z1756 102),Z5147,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2542 49),Z6204,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z7023 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7205 u88 88),(R u1 Z41 1)⟩,⟨Z1075,Z4710,Z1075,Z1075⟩,⟨(R u36 Z2048 36),Z5655,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u102 Z2793 102),Z6412,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3827,Z7369,(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R Z4844 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2198,Z5847,Z2198,Z2198⟩,⟨Z3003,Z6619,Z3003,Z3003⟩⟩,⟨⟨Z669,(R Z4042 u72 72),(R (R Z7532 u88 88) u104 104),Z669⟩,⟨Z1504,(R Z5011 u76 76),Z1504,Z1504⟩,⟨Z2352,Z6104,Z2352,Z2352⟩,⟨Z3196,Z6917,Z3196,Z3196⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4422,Z7721,(R (R Z810 u72 72) u76 76)⟩,⟨(R u36 (R u4 Z1822 4) 36),Z5183,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R u113 Z2574 113),Z6232,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3298 127),Z7048,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7243,(R u1 Z104 1)⟩,⟨(R u22 Z1092 22),(R (R Z4744 u72 72) u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2121,Z5725,Z2121,Z2121⟩,⟨Z2855,Z6496,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3862,Z7421,(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4882 u72 72),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R Z6660 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z708,(R Z4098 u76 76),(R (R Z7549 u88 88) u104 104),Z708⟩,⟨Z1542,(R Z5045 u76 76),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6142 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u110 110),(R Z6948 u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z913 u86 86),Z4502,Z7754,(R Z913 u86 86)⟩,⟨(R u36 (R u4 Z1838 4) 36),Z5251,(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨(R u113 Z2635 113),Z6292,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z7090 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3719,(R Z7272 u104 104),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z4765 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z5750,Z2145,Z2145⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6544 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z504 90),Z3886,(R (R Z7470 u104 104) u110 110),(R u90 Z504 90)⟩,⟨(R u92 Z1375 92),(R Z4899 u72 72),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u36 Z2257 36),Z6030,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u92 Z3110 92),Z6688,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z735 15),Z4144,(R Z7566 u88 88),(R u15 Z735 15)⟩,⟨(R Z1631 u28 28),Z5072,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2525 113),Z6168,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z6988 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z965,Z4628,(R Z7781 u104 104),Z965⟩,⟨(R u102 Z1956 102),Z5295,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2688,Z6340,Z2688,Z2688⟩,⟨Z3460,Z7132,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7188 u88 88),(R u65 Z28 65)⟩,⟨Z1023,Z4686,(R Z7831 u104 104),Z1023⟩,⟨(R Z2024 u104 104),Z5484,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2745 113),(R Z6384 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3769,(R Z7309 u88 88),Z300⟩,⟨Z1200,(R Z4808 u72 72),Z1200,Z1200⟩,⟨Z2177,Z5834,Z2177,Z2177⟩,⟨Z2977,Z6583,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z632 15),(R Z4003 u72 72),(R (R Z7518 u88 88) u110 110),(R u15 Z632 15)⟩,⟨Z1481,(R Z4955 u76 76),Z1481,Z1481⟩,⟨Z2318,Z6082,Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6899,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4234,Z7695,(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),Z5168,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2546 49),Z6212,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7029,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7209 u88 88),(R u1 Z45 1)⟩,⟨(R u22 Z1080 22),Z4718,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6426,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u4 Z372 4),Z3831,(R Z7398 u88 88),(R u4 Z372 4)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4853 u72 72),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2212,Z5851,Z2212,Z2212⟩,⟨Z3008,Z6628,Z3008,Z3008⟩⟩,⟨⟨Z689,(R Z4054 u76 76),(R Z7536 u88 88),Z689⟩,⟨(R u22 Z1514 22),(R Z5032 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2360,(R Z6115 u88 88),Z2360,Z2360⟩,⟨Z3200,(R Z6932 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4454,Z7731,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1826 36),Z5209,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2593,Z6244,Z2593,Z2593⟩,⟨Z3320,(R Z7054 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,Z7247,(R u65 Z129 65)⟩,⟨(R u22 Z1096 22),(R (R Z4749 u72 72) u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2133,Z5729,Z2133,Z2133⟩,⟨Z2875,Z6512,Z2875,Z2875⟩⟩,⟨⟨Z472,Z3868,(R Z7440 u110 110),Z472⟩,⟨(R u90 Z1332 90),(R Z4887 u72 72),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2245,Z5870,Z2245,Z2245⟩,⟨(R u127 Z3063 127),Z6670,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z718,(R Z4106 u76 76),(R Z7554 u88 88),Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5049 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z6148,Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z6953 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z925,Z4510,Z7761,Z925⟩,⟨(R Z1892 u38 38),Z5262,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2655 36),Z6306,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3417,(R Z7094 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3737,(R Z7276 u104 104),(R u1 Z213 1)⟩,⟨Z1181,(R Z4771 u72 72),Z1181,Z1181⟩,⟨Z2149,Z5818,Z2149,Z2149⟩,⟨(R u49 Z2921 49),Z6551,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3927,Z7481,(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4903 u72 72),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2261,Z6038,Z2261,Z2261⟩,⟨Z3114,(R Z6698 u110 110),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z743 79),Z4162,(R Z7590 u104 104),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5127,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2529 113),Z6176,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z6994 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z970,Z4636,Z7788,Z970⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5301,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2696 u100 100),Z6348,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3467,(R Z7156 u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7165,(R u1 Z12 1)⟩,⟨Z977,Z4652,Z7796,Z977⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5310,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2706 49),(R Z6362 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7284,(R u65 Z232 65)⟩,⟨Z1187,(R Z4778 u72 72),Z1187,Z1187⟩,⟨Z2154,Z5823,Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z6559,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3976 u72 72) u76 76),Z7488,(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4916 u76 76),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2280,(R Z6046 u88 88),Z2280,Z2280⟩,⟨Z3124,Z6706,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),Z4174,(R (R Z7614 u104 104) u110 110),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6190,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z7006,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7195 u104 104),(R u65 Z34 65)⟩,⟨Z1037,Z4698,(R Z7849 u110 110),Z1037⟩,⟨(R u36 Z2035 36),Z5507,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u22 Z2771 22),(R Z6394 u88 88),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3810,(R Z7318 u88 88),(R u15 Z317 15)⟩,⟨Z1248,(R Z4826 u72 72),Z1248,Z1248⟩,⟨(R Z2185 u110 110),Z5839,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2991 u26 26),Z6596,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4026 u72 72),(R (R Z7524 u88 88) u104 104),(R u79 Z647 79)⟩,⟨Z1495,(R Z4991 u76 76),Z1495,Z1495⟩,⟨(R Z2342 u110 110),Z6094,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3166 127),Z6908,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4243,(R Z7705 u104 104),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),Z5174,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2551 49),Z6222,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z7036,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R Z7214 u88 88),(R u65 Z70 65)⟩,⟨(R u22 Z1085 22),Z4732,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2107,Z5692,Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R Z6436 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3848,(R (R Z7404 u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),(R Z4858 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2223,Z5857,Z2223,Z2223⟩,⟨Z3018,(R Z6644 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z694,(R Z4074 u76 76),(R (R Z7542 u88 88) u110 110),Z694⟩,⟨Z1529,(R Z5037 u76 76),Z1529,Z1529⟩,⟨(R Z2370 u38 38),Z6128,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3212,(R Z6939 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4482,Z7739,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z5218,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R u113 Z2621 113),(R Z6268 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z7080,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3703,Z7255,(R u4 Z149 4)⟩,⟨Z1150,(R Z4756 u72 72),Z1150,Z1150⟩,⟨Z2138,Z5735,Z2138,Z2138⟩,⟨Z2884,Z6524,Z2884,Z2884⟩⟩,⟨⟨(R Z484 u26 26),Z3879,Z7450,(R Z484 u26 26)⟩,⟨Z1355,(R Z4892 u72 72),Z1355,Z1355⟩,⟨(R u36 Z2250 36),(R Z5899 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3094 u28 28),(R Z6676 u110 110),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4116 u76 76),(R Z7559 u88 88),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5054 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6156 u110 110),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3237 63),(R Z6958 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z941,Z4538,Z7767,Z941⟩,⟨(R u102 Z1899 102),Z5285,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2667 36),(R Z6322 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3437,Z7122,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7174 u88 88),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4662,(R (R Z7823 u104 104) u110 110),(R u4 Z986 4)⟩,⟨Z1989,Z5439,Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R Z6371 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3759,(R Z7289 u110 110),Z247⟩,⟨Z1192,(R Z4782 u72 72),Z1192,Z1192⟩,⟨Z2164,Z5827,Z2164,Z2164⟩,⟨(R u113 Z2955 113),Z6564,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u4 Z580 4),(R Z3982 u72 72),(R Z7498 u88 88),(R u4 Z580 4)⟩,⟨Z1447,(R Z4926 u76 76),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u100 100),Z6064,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3128 63),Z6712,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4184,Z7620,(R u79 Z752 79)⟩,⟨Z1712,Z5144,Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6198,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R Z7019 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z7200,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1071 u86 86),Z4704,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2039,Z5643,Z2039,Z2039⟩,⟨(R u102 Z2787 102),(R Z6400 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R Z7346 u104 104),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),(R Z4835 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z5844,Z2189,Z2189⟩,⟨(R u90 Z2998 90),Z6611,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4036 u72 72),(R Z7528 u88 88),(R u79 Z658 79)⟩,⟨Z1500,(R Z5008 u76 76),Z1500,Z1500⟩,⟨Z2347,Z6099,Z2347,Z2347⟩,⟨Z3185,Z6914,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z787 79),Z4328,(R Z7715 u104 104),(R u79 Z787 79)⟩,⟨(R u36 Z1819 36),Z5178,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2571 113),Z6228,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3295 127),Z7043,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3661,Z7240,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1089 22),(R (R Z4738 u72 72) u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2112,Z5700,Z2112,Z2112⟩,⟨(R u127 Z2849 127),Z6446,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3859,(R Z7408 u88 88),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4879 u72 72),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2237,Z5863,Z2237,Z2237⟩,⟨(R u127 Z3045 127),Z6655,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z702,(R Z4090 u76 76),(R (R Z7546 u88 88) u104 104),Z702⟩,⟨Z1536,(R Z5041 u76 76),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6135,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,Z6944,Z3221,Z3221⟩⟩,⟨⟨(R Z888 u26 26),Z4494,(R Z7751 u104 104),(R Z888 u26 26)⟩,⟨(R u36 Z1835 36),Z5243,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2632 113),Z6284,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7087 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3710,Z7262,(R u36 (R u4 Z159 4) 36)⟩,⟨Z1167,(R Z4762 u72 72),Z1167,Z1167⟩,⟨Z2142,Z5746,Z2142,Z2142⟩,⟨(R Z2907 u88 88),Z6536,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z495 90),Z3883,Z7458,(R u90 Z495 90)⟩,⟨(R Z1364 u28 28),(R Z4896 u72 72),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,Z5931,Z2254,Z2254⟩,⟨Z3105,Z6684,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z731 15),Z4132,(R (R Z7563 u88 88) u110 110),(R u15 Z731 15)⟩,⟨(R Z1627 u28 28),Z5062,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u49 Z2510 49),Z6164,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z6984,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z960,Z4550,(R Z7777 u104 104),Z960⟩,⟨(R u102 Z1906 102),Z5292,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2682,(R Z6334 u110 110),Z2682,Z2682⟩,⟨Z3455,Z7128,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z7183,(R u65 Z25 65)⟩,⟨(R u92 Z1005 92),Z4678,(R (R Z7828 u104 104) u110 110),(R u92 Z1005 92)⟩,⟨Z2015,Z5461,Z2015,Z2015⟩,⟨(R u113 Z2739 113),(R Z6378 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3763,(R Z7293 u88 88),(R u102 Z282 102)⟩,⟨(R u22 Z1196 22),(R Z4805 u72 72),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2171,Z5831,Z2171,Z2171⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),(R Z3998 u72 72),(R (R Z7515 u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1470,(R Z4934 u76 76),Z1470,Z1470⟩,⟨Z2300,(R Z6076 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6895,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4206,(R Z7690 u104 104),(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),Z5165,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2543 49),(R Z6206 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7026,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7206 u88 88),(R u1 Z42 1)⟩,⟨(R u22 Z1077 22),Z4712,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u36 Z2049 36),Z5656,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u102 Z2796 102),Z6414,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z349 u72 72),Z3828,(R Z7380 u104 104),(R Z349 u72 72)⟩,⟨(R u90 Z1271 90),(R Z4848 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2203,Z5848,Z2203,Z2203⟩,⟨(R u90 Z3004 90),Z6620,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z671,(R Z4046 u72 72),(R Z7533 u88 88),Z671⟩,⟨(R u22 Z1508 22),(R Z5029 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2354,Z6110,Z2354,Z2354⟩,⟨Z3197,(R Z6918 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z811,Z4426,Z7725,Z811⟩,⟨(R u36 Z1823 36),Z5186,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2575 113),Z6234,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),(R Z7049 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7244 u110 110),(R u65 Z126 65)⟩,⟨(R u22 Z1093 22),(R (R Z4746 u72 72) u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2122,Z5726,Z2122,Z2122⟩,⟨Z2859,Z6500,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3863,Z7434,Z455⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z4884 u72 72),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2242,Z5867,Z2242,Z2242⟩,⟨(R u127 Z3057 127),Z6663,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z709,(R Z4100 u76 76),(R (R Z7550 u88 88) u104 104),Z709⟩,⟨(R u90 Z1545 90),(R Z5046 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u110 110),(R Z6950 u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z917,Z4504,Z7758,Z917⟩,⟨(R u36 Z1839 36),Z5255,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2636 113),(R Z6294 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R (R Z7091 u88 88) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3722,(R Z7273 u104 104),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R Z4766 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z5751,Z2146,Z2146⟩,⟨(R (R Z2911 u88 88) u104 104),Z6546,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3895 u72 72),(R Z7471 u104 104),(R u90 Z505 90)⟩,⟨(R u92 Z1376 92),(R Z4900 u72 72),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2258,Z6032,Z2258,Z2258⟩,⟨Z3111,(R Z6691 u110 110),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z737 15),Z4146,Z7578,(R u15 Z737 15)⟩,⟨(R u92 Z1644 92),Z5090,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2526 113),Z6170,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z6989,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z966,Z4630,Z7782,Z966⟩,⟨(R u102 Z1957 102),Z5296,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2691,Z6342,Z2691,Z2691⟩,⟨Z3462,(R Z7133 u110 110),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,Z7189,(R u65 Z29 65)⟩,⟨(R u22 Z1025 22),Z4688,(R Z7832 u104 104),(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),Z5490,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2750,(R (R Z6386 u88 88) u110 110),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3771,(R Z7310 u88 88),(R u15 Z308 15)⟩,⟨Z1201,(R Z4809 u72 72),Z1201,Z1201⟩,⟨Z2178,Z5835,Z2178,Z2178⟩,⟨Z2986,Z6584,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z633 15),(R Z4006 u72 72),(R Z7519 u88 88),(R u15 Z633 15)⟩,⟨Z1482,(R Z4965 u76 76),Z1482,Z1482⟩,⟨Z2319,Z6083,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6902,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4236,Z7696,(R u15 Z761 15)⟩,⟨Z1808,Z5169,Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6214,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7030,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7210 u88 88),(R u65 Z66 65)⟩,⟨(R u22 Z1081 22),Z4720,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2084,Z5662,Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z6428,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z377,Z3832,(R Z7400 u88 88),Z377⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4854 u72 72),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2214,Z5853,Z2214,Z2214⟩,⟨(R u90 Z3009 90),(R Z6630 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z690,(R Z4056 u76 76),(R Z7537 u88 88),Z690⟩,⟨(R u22 Z1515 22),(R Z5033 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2361,(R Z6116 u88 88),Z2361,Z2361⟩,⟨Z3201,Z6933,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4458,Z7732,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 (R u4 Z1827 4) 36),Z5210,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨Z2594,Z6250,Z2594,Z2594⟩,⟨Z3323,Z7057,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,Z7248,(R u65 Z130 65)⟩,⟨(R u22 Z1097 22),(R (R Z4750 u72 72) u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2134,Z5730,Z2134,Z2134⟩,⟨Z2878,Z6514,Z2878,Z2878⟩⟩,⟨⟨Z474,Z3874,Z7441,Z474⟩,⟨(R u90 Z1333 90),(R Z4888 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2246,Z5872,Z2246,Z2246⟩,⟨Z3071,Z6671,Z3071,Z3071⟩⟩,⟨⟨(R Z719 u110 110),(R Z4108 u76 76),(R Z7555 u88 88),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5050 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2465,Z6150,Z2465,Z2465⟩,⟨(R u63 Z3233 63),(R Z6954 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z926,Z4522,Z7762,Z926⟩,⟨(R Z1893 u38 38),Z5264,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2661 36),Z6310,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3418,Z7118,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3739,(R Z7277 u104 104),(R u65 Z221 65)⟩,⟨(R u22 Z1183 22),(R Z4772 u72 72),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2150,Z5819,Z2150,Z2150⟩,⟨(R u49 Z2930 49),Z6552,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3931,(R Z7483 u110 110),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4909 u76 76),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u36 Z2262 36),Z6040,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u92 Z3115 92),(R Z6699 u110 110),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z744 79),Z4166,Z7591,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6178 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z6996,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z971,Z4638,Z7789,Z971⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5302,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z2697 u100 100),(R Z6350 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3488,Z7158,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7166,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4654,(R Z7797 u104 104),(R u4 Z980 4)⟩,⟨Z1977,Z5311,Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R Z6363 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3747,Z7285,(R u65 Z237 65)⟩,⟨Z1188,(R Z4779 u72 72),Z1188,Z1188⟩,⟨Z2155,Z5824,Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z6560,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3978 u72 72),(R Z7491 u88 88),(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4917 u76 76),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2289 u100 100),(R Z6048 u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3125 63),Z6707,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4176,(R Z7615 u104 104),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5137,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6194,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),Z7007,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z7197,Z35⟩,⟨Z1063,Z4700,Z7852,Z1063⟩,⟨(R u36 Z2036 36),Z5591,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2774 u38 38),(R Z6395 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,Z7321,(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z4827 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2186,Z5841,Z2186,Z2186⟩,⟨Z2992,Z6599,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z648 79),(R Z4030 u72 72),(R Z7525 u88 88),(R u79 Z648 79)⟩,⟨Z1496,(R Z5001 u76 76),Z1496,Z1496⟩,⟨(R Z2343 u110 110),Z6095,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3175,(R Z6910 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z766 15),Z4247,(R Z7708 u110 110),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),Z5175,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2568 113),Z6223,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z7038,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7220 u104 104),(R u65 Z71 65)⟩,⟨(R u22 Z1086 22),(R (R Z4733 u72 72) u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2108,Z5693,Z2108,Z2108⟩,⟨(R u127 Z2841 127),Z6439,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R Z7405 u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1322 90),(R Z4876 u72 72),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2224,Z5858,Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R Z6648 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z695,(R Z4076 u76 76),(R Z7543 u88 88),Z695⟩,⟨Z1530,(R Z5038 u76 76),Z1530,Z1530⟩,⟨(R Z2374 u38 38),Z6130,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3214,Z6941,Z3214,Z3214⟩⟩,⟨⟨Z864,Z4486,(R Z7748 u104 104),Z864⟩,⟨(R u36 Z1832 36),Z5219,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2622 113),Z6272,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z7084 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3704,Z7256,(R u4 Z152 4)⟩,⟨Z1153,(R Z4757 u72 72),Z1153,Z1153⟩,⟨Z2139,Z5738,Z2139,Z2139⟩,⟨Z2886,Z6526,Z2886,Z2886⟩⟩,⟨⟨(R Z485 u26 26),Z3880,Z7451,(R Z485 u26 26)⟩,⟨Z1356,(R Z4893 u72 72),Z1356,Z1356⟩,⟨(R u36 Z2251 36),Z5903,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3095 u28 28),Z6679,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4118 u76 76),(R Z7560 u88 88),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5055 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6158,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3238 63),Z6969,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z948,Z4542,Z7768,Z948⟩,⟨(R u102 Z1900 102),Z5287,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2669,(R Z6323 u104 104),Z2669,Z2669⟩,⟨Z3451,(R Z7124 u110 110),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7177,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),Z4665,(R Z7824 u104 104),(R u4 Z989 4)⟩,⟨Z1990,Z5447,Z1990,Z1990⟩,⟨(R u113 Z2732 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3760,Z7290,(R u22 Z261 22)⟩,⟨(R u22 Z1193 22),(R Z4783 u72 72),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2165,Z5828,Z2165,Z2165⟩,⟨(R u113 Z2956 113),Z6566,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z588 u28 28),(R Z3983 u72 72),(R Z7499 u88 88),(R Z588 u28 28)⟩,⟨Z1452,(R Z4930 u76 76),Z1452,Z1452⟩,⟨(R (R Z2293 u76 76) u100 100),Z6068,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3137 63),Z6884,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4186,Z7624,(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),Z5145,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2540 113),Z6200,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z7020 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R Z7202 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1072 u86 86),Z4706,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,Z5645,Z2040,Z2040⟩,⟨Z2790,Z6408,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7351,(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),(R Z4838 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2191,Z5845,Z2191,Z2191⟩,⟨(R u90 Z3001 90),Z6612,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4038 u72 72),(R Z7529 u88 88),(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),(R Z5009 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2349,Z6100,Z2349,Z2349⟩,⟨Z3194,Z6915,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z788 79),Z4343,(R Z7716 u104 104),(R u79 Z788 79)⟩,⟨(R u36 Z1820 36),Z5179,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2572 113),Z6230,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),(R Z7046 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3665,(R Z7241 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1090 22),(R (R Z4740 u72 72) u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2113,Z5701,Z2113,Z2113⟩,⟨(R u127 Z2850 127),Z6494,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R Z7409 u88 88),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4880 u72 72),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2238,Z5864,Z2238,Z2238⟩,⟨(R u127 Z3049 127),Z6656,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z703,(R Z4092 u76 76),(R (R Z7547 u88 88) u104 104),Z703⟩,⟨(R u90 Z1538 90),(R Z5042 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6136,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u110 110),Z6945,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u90 Z904 90),Z4496,(R Z7752 u104 104),(R u90 Z904 90)⟩,⟨(R u36 (R u4 Z1836 4) 36),Z5244,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨(R u113 Z2633 113),Z6286,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R (R Z7088 u88 88) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3716,Z7263,(R u36 (R u4 Z160 4) 36)⟩,⟨Z1168,(R Z4763 u72 72),Z1168,Z1168⟩,⟨Z2143,Z5747,Z2143,Z2143⟩,⟨(R (R Z2908 u88 88) u104 104),Z6539,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z502 90),Z3884,Z7459,(R u90 Z502 90)⟩,⟨(R Z1366 u28 28),(R Z4897 u72 72),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2255,(R Z5939 u110 110),Z2255,Z2255⟩,⟨(R u92 Z3106 92),Z6686,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z732 15),Z4140,(R Z7564 u88 88),(R u15 Z732 15)⟩,⟨(R Z1629 u28 28),Z5066,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2518 49),Z6166,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z6985 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z961,Z4622,(R Z7779 u104 104),Z961⟩,⟨Z1911,Z5293,Z1911,Z1911⟩,⟨Z2684,Z6338,Z2684,Z2684⟩,⟨Z3456,(R Z7130 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7185,(R u65 Z26 65)⟩,⟨(R u92 Z1011 92),Z4680,(R (R Z7829 u104 104) u110 110),(R u92 Z1011 92)⟩,⟨Z2016,Z5462,Z2016,Z2016⟩,⟨(R u113 Z2743 113),(R Z6380 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3764,Z7296,(R u102 Z291 102)⟩,⟨(R u22 Z1197 22),(R Z4806 u72 72),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2172,Z5832,Z2172,Z2172⟩,⟨Z2966,(R Z6576 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z622 15),(R Z4001 u72 72),(R Z7516 u88 88),(R u15 Z622 15)⟩,⟨Z1471,(R Z4935 u76 76),Z1471,Z1471⟩,⟨Z2303,Z6078,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6896,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z758,Z4210,(R Z7693 u110 110),Z758⟩,⟨(R Z1762 u100 100),Z5166,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6208 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z7027 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7207 u88 88),(R u1 Z43 1)⟩,⟨(R u22 Z1078 22),Z4714,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2050,Z5659,Z2050,Z2050⟩,⟨(R Z2801 u86 86),Z6416,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u4 Z365 4),Z3829,Z7389,(R u4 Z365 4)⟩,⟨Z1274,(R Z4851 u72 72),Z1274,Z1274⟩,⟨Z2204,Z5849,Z2204,Z2204⟩,⟨(R u90 Z3006 90),Z6624,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z678,(R Z4048 u72 72),(R Z7534 u88 88),Z678⟩,⟨(R u22 Z1509 22),(R Z5030 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2355,Z6112,Z2355,Z2355⟩,⟨Z3198,Z6921,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4438,(R Z7728 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1824 36),Z5187,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2576 113),(R Z6238 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3300 127),Z7051,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7245,(R u65 Z127 65)⟩,⟨(R u22 Z1094 22),(R (R Z4747 u72 72) u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2130,Z5727,Z2130,Z2130⟩,⟨Z2871,Z6504,Z2871,Z2871⟩⟩,⟨⟨Z459,Z3864,(R Z7437 u104 104),Z459⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4885 u72 72),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨(R u127 Z3061 127),Z6664,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z711,(R Z4102 u76 76),(R (R Z7551 u88 88) u104 104),Z711⟩,⟨(R Z1550 u86 86),(R Z5047 u76 76),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6146,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u110 110),(R Z6951 u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z922,Z4506,(R Z7759 u110 110),Z922⟩,⟨Z1871,Z5260,Z1871,Z1871⟩,⟨Z2645,(R Z6296 u88 88),Z2645,Z2645⟩,⟨Z3412,(R Z7092 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3724,(R (R Z7274 u104 104) u110 110),(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),(R Z4767 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2147,Z5752,Z2147,Z2147⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨(R Z507 u76 76),Z3903,(R Z7472 u104 104),(R Z507 u76 76)⟩,⟨Z1393,(R Z4901 u72 72),Z1393,Z1393⟩,⟨(R u36 Z2259 36),Z6034,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u92 Z3112 92),(R Z6692 u110 110),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z741 15),Z4158,(R Z7581 u104 104),(R u15 Z741 15)⟩,⟨(R u92 Z1645 92),Z5091,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2527 113),Z6172,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z6990,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z967,Z4632,Z7784,Z967⟩,⟨(R u102 Z1960 102),Z5297,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2694 u100 100),Z6344,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,Z7191,(R u65 Z30 65)⟩,⟨(R u22 Z1027 22),Z4692,Z7836,(R u22 Z1027 22)⟩,⟨(R Z2027 u104 104),Z5495,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2753,(R (R Z6387 u88 88) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R (R Z7313 u88 88) u104 104),(R u15 Z309 15)⟩,⟨Z1202,(R Z4810 u72 72),Z1202,Z1202⟩,⟨Z2182,Z5836,Z2182,Z2182⟩,⟨(R Z2987 u26 26),(R Z6587 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4008 u72 72),(R Z7520 u88 88),(R u15 Z634 15)⟩,⟨Z1490,(R Z4980 u76 76),Z1490,Z1490⟩,⟨Z2321,Z6091,Z2321,Z2321⟩,⟨(R u127 Z3163 127),(R Z6903 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4238,(R Z7698 u104 104),(R u15 Z762 15)⟩,⟨Z1809,Z5170,Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z6216,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R Z7031 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R (R Z7211 u88 88) u110 110),(R u65 Z67 65)⟩,⟨(R u22 Z1082 22),Z4722,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2096,Z5683,Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6430,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3842,(R Z7401 u88 88),Z406⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4855 u72 72),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2217,Z5854,Z2217,Z2217⟩,⟨(R u90 Z3010 90),(R Z6632 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z691,(R Z4062 u76 76),(R Z7538 u88 88),Z691⟩,⟨Z1516,(R Z5034 u76 76),Z1516,Z1516⟩,⟨Z2364,Z6118,Z2364,Z2364⟩,⟨Z3203,Z6935,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4466,(R Z7734 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 (R u4 Z1828 4) 36),Z5211,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R u49 Z2597 49),Z6252,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R Z7068 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3697,(R Z7250 u104 104),(R Z139 u68 68)⟩,⟨(R u22 Z1100 22),(R Z4751 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2135,Z5731,Z2135,Z2135⟩,⟨Z2880,Z6516,Z2880,Z2880⟩⟩,⟨⟨(R Z480 u26 26),Z3875,Z7442,(R Z480 u26 26)⟩,⟨(R u90 Z1334 90),(R Z4889 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u36 Z2247 36),Z5879,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3073,Z6672,Z3073,Z3073⟩⟩,⟨⟨(R Z720 u110 110),(R Z4110 u76 76),(R Z7556 u88 88),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,Z6152,Z2477,Z2477⟩,⟨(R u63 Z3234 63),(R (R Z6955 u88 88) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z934,Z4526,(R Z7763 u110 110),Z934⟩,⟨(R Z1894 u38 38),Z5265,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2664 36),Z6312,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3420,Z7119,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3741,(R Z7279 u110 110),(R u65 Z225 65)⟩,⟨(R u22 Z1184 22),(R Z4773 u72 72),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2151,Z5820,Z2151,Z2151⟩,⟨(R u49 Z2932 49),(R Z6554 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3955,(R Z7484 u110 110),(R u79 Z550 79)⟩,⟨(R u92 Z1425 92),(R Z4910 u76 76),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2269,Z6042,Z2269,Z2269⟩,⟨(R u92 Z3116 92),(R Z6700 u110 110),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z745 79),Z4168,Z7594,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5131,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6180 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),Z6998,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u4 Z973 4),Z4642,Z7790,(R u4 Z973 4)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5304,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2698 u100 100),(R Z6352 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3489,(R Z7159 u110 110),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33534 ok33534)
