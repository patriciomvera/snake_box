import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s40870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 7305793440084505690132) (lf 57349)) (node (lf 12550758539) (lf 119859653066816) (lf 9003056050843736145988) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 945830694914506760) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986913395) (lf 990907373118521426) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957195) (lf 3539321) (lf 990885382684278826) (lf 1140957195)) (node (lf 2007225) (lf 8265069172313467502620) (lf 2007225) (lf 2007225)) (node (lf 1108007568553853078) (lf 882810540257738772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 9002776794681489833992) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 1135026965952036954) (lf 891820483057057840) (lf 10537312403)) (node (lf 16980091067) (lf 8264961095818015064110) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 103358321360944) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 7231790286609372577804) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 9150539902853831098384) (lf 8117414170323392626744) (lf 1319063)) (node (lf 1630345) (lf 9298276011418640646208) (lf 1630345) (lf 1630345)) (node (lf 13282196226605860028456) (lf 1062950674377728056) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359007) (lf 8707809035685718540300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3277145) (lf 9002920916466635718676) (lf 1597587)) (node (lf 26941189349391) (lf 138552693194836) (lf 9003074068540780544074) (lf 26941189349391)) (node (lf 1744981) (lf 105012756086796) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 1062977062656868447) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956871) (lf 107212047712272) (lf 8117414162626811232298) (lf 9731956871)) (node (lf 135802102669479) (lf 8855446047466539712540) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1062972117538930708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 7748434226463977652232) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 131951059927056) (lf 990907372917112880) (lf 6107389979)) (node (lf 1581247) (lf 8043744282121173909550) (lf 1581247) (lf 1581247)) (node (lf 17248821469) (lf 120959097602096) (lf 17248821469) (lf 17248821469)) (node (lf 8658034753) (lf 846753699786522636) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 116558702215196) (lf 9002920936257845018680) (lf 4362346525)) (node (lf 129207314768011) (lf 8265123246295321624660) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 1044957721713770556) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 6789167512429386874900) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 846767993437683750) (lf 11208302727)) (node (lf 62126769446959) (lf 837755296490520604) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 1004411577950584844) (lf 7852433429) (lf 7852433429)) (node (lf 16980582645) (lf 7453115184498247565320) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035244966473436856328) (lf 16644595832) (lf 8707809052178392956970) (lf 10035244966473436856328)) (node (lf 1405189058732695592) (lf 864793387331960872) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 6510321755) (lf 909818390569893926) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 7453331357280361742344) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 963849490866176016) (lf 7305757427780161077298) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 8265105215404137693238) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 16107044904) (lf 9002893916859104002108) (lf 30239724216359)) (node (lf 1495254456089526340) (lf 9298276025712291807322) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584210991) (lf 1044942872669577284) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 945837291111579668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9664798854) (lf 3260781) (lf 7231970444888118886438) (lf 9664798854)) (node (lf 16308986035) (lf 9297942725255005323292) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 1098955282677751820) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 954870336271843392) (lf 882806686598234160) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1117005965339246632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 882810541734133802) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 8707773004689676255240) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 7084387473004291375120) (lf 8560181060790966075442) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 9298276008120105762874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 882806688410271800) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 7453367388276404027404) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174537) (lf 119858981978166) (lf 9003074060844199149628) (lf 31338833174537)) (node (lf 16175079631) (lf 105012487651336) (lf 16175079631) (lf 16175079631)) (node (lf 62129856946281) (lf 1062958370959122502) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 7231952420594004721684) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3359055) (lf 8560172037099036901396) (lf 548869)) (node (lf 1053944579064422538) (lf 138551351017536) (lf 8560235114981610897478) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 1044909887320743944) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 3391869) (lf 6936777505910978658346) (lf 86321394720907)) (node (lf 16443220117) (lf 8043735265026314502172) (lf 16443220117) (lf 16443220117)) (node (lf 8120967255) (lf 1004411578487455764) (lf 8120967255) (lf 8120967255)) (node (lf 1121531563521933496) (lf 882780298319101960) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 116558702747794) (lf 1117024662070427760) (lf 1044942872669356080) (lf 116558702747794)) (node (lf 12953559197) (lf 9297996778346138517550) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 107756703440944) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8117234002149041668108) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 9298122862643030704144) (lf 7453367412465659838520) (lf 1269911)) (node (lf 15637979273) (lf 9298113889528636407886) (lf 15637979273) (lf 15637979273)) (node (lf 16712081641) (lf 1099000916973879352) (lf 16712081641) (lf 16712081641)) (node (lf 3522847) (lf 9003001976861882023948) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 9002956945263654748180) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 136353804124246) (lf 9003056058540317540434) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 801717705861644300) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250681444) (lf 1099008064269221996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 1597480) (lf 8707746001783609655338) (lf 13892706443)) (node (lf 135801968320663) (lf 9298239962830412316700) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139083) (lf 1004396186532397094) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 6420169578360718196752) (lf 1044956066809086000) (lf 14698127515)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 127558314950704) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 945832893065068556) (lf 17249050873) (lf 17249050873))) (node (node (lf 6510092321) (lf 131951865233436) (lf 8560280143281303289912) (lf 6510092321)) (node (lf 1053962173196812426) (lf 9298167936022699835476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1098981670956818492) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 7453250299084138692628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 990883183661023270) (lf 11208417415)) (node (lf 62125695639569) (lf 963856087935942684) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 945860934504169484) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 8707493781512778776584) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 9003056036550084984874) (lf 88520417976457)) (node (lf 16711688377) (lf 1116994970222805032) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 990883183862710310) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 8707709954294892953608) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 1116971880478474256) (lf 8707709977384637136946) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8855301948771138011194) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1004413779524010034) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 7453313345080875483148) (lf 3285391) (lf 3285391))) (node (node (lf 100617059360903) (lf 102266258800686) (lf 9002902924058358759484) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 122606687084582) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 1062972120760156228) (lf 7449731119) (lf 7449731119)) (node (lf 3244349) (lf 1098959680723877908) (lf 3244349) (lf 3244349)))) (node (node (node (lf 5033517067) (lf 3457393) (lf 8560172046994641551398) (lf 5033517067)) (node (lf 1515699) (lf 8855274910680699322396) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 860280997248581652) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 7231871349203642138632) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161207443) (lf 954876383787122766) (lf 990893079265738800) (lf 14161207443)) (node (lf 68723570860061) (lf 1117009263874179112) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1004413778987139114) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 9002956938666584981512) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 7822284257551779889168) (lf 8117513246216660074546) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 9298086860234290741312) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 1004411580903374904) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 8707745985290935238668) (lf 3457297) (lf 3457297))) (node (node (lf 57728186064937) (lf 138550679928886) (lf 8117477227315245695044) (lf 57728186064937)) (node (lf 1974417) (lf 860288693024784392) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242032) (lf 945866978798223434) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3342661) (lf 8117396136133673811988) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 7748524305053594992660) (lf 155659)) (node (lf 12684976269) (lf 123159127523406) (lf 8117513259410799607882) (lf 12684976269)) (node (lf 120410953375891) (lf 1099000913752653832) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 1044956066809110620) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771571798154) (lf 3506557) (lf 8560090984400371990570) (lf 85771571798154)) (node (lf 31339772796967) (lf 9298113862040845713436) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956272724) (lf 1004418175557320724) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389615707) (lf 1044909887320358920) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 100065222246416) (lf 990900775847247920) (lf 14429642899)) (node (lf 2072765) (lf 8265006131814288850990) (lf 2072765) (lf 2072765)) (node (lf 1843423) (lf 108858027065392) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 6789149493632830849036) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 9150666003643397701648) (lf 8707746009480191049784) (lf 1237135)) (node (lf 6107553867) (lf 8265123242996786741326) (lf 6107553867) (lf 6107553867)) (node (lf 7315742763) (lf 1004411581171810364) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 747678905225494548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3178845) (lf 8707908119275567382548) (lf 1105927)) (node (lf 1071961176664260774) (lf 138553095848026) (lf 9003074085033454960744) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 1004403881369075724) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 6124949611188743929864) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7600842263877932630150) (lf 13087801408) (lf 8707755008982864412714) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 864786790262095912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 1004400584578973734) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 7453313342881852227592) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 8855139796094808195088) (lf 1099005860212703280) (lf 14698111115)) (node (lf 96718788228421268288176160) (lf 9298239972726016966702) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942187) (lf 134153237332016) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 1098955282677366796) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329809) (lf 12214255656) (lf 9003056044246666379320) (lf 12953329809)) (node (lf 5033730061) (lf 9150566962934502342742) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 1004411581708681284) (lf 8389533805) (lf 8389533805)) (node (lf 3227955) (lf 8707628896098669903892) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3178857) (lf 7231925408891845099558) (lf 1122313)) (node (lf 1466419) (lf 1116978477548240924) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1004423672578670604) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 6789068426640514777096) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 136352529055784) (lf 882803388063301680) (lf 720655664502898824)) (node (lf 67624059232299) (lf 963875879145439272) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 1098983323579875366) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527069) (lf 8117450172732132589576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 7600842263873569800208) (lf 7748515314347014651954) (lf 121506572230805)) (node (lf 1663171) (lf 9150539925943575281722) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935))) (node (node (lf 100067236438150) (lf 123156980039726) (lf 8707773033276978577468) (lf 100067236438150)) (node (lf 16040714443) (lf 860264503768612872) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 909835982755938374) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 7305712375291212873748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3178869) (lf 8560280133385698639910) (lf 13624254603)) (node (lf 16443220147) (lf 7822284264148849655836) (lf 16443220147) (lf 16443220147)) (node (lf 5839052823) (lf 860285395295158292) (lf 5839052823) (lf 5839052823)) (node (lf 66528306077753) (lf 6567806576947399835656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 981901280086278228) (lf 882808885621522480) (lf 7748434236364146507923)) (node (lf 1423205656265465884) (lf 1117012562409111592) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053766813) (lf 1004423674591936554) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 8707908112678497615880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 9150449830861283524624) (lf 8560280139982768406578) (lf 8117414157133615890572)) (node (lf 14430036103) (lf 8265105220901695832128) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642343) (lf 945857083193573432) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 8707754992490189996044) (lf 3195157) (lf 3195157))) (node (node (lf 1400875) (lf 119859250413626) (lf 8117513256112264724548) (lf 1400875)) (node (lf 50033618231379) (lf 1004406080123928584) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 1044946177043005514) (lf 16175194349) (lf 16175194349)) (node (lf 3260743) (lf 7231970434992514236436) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 7748542319452104507412) (lf 1204359)) (node (lf 1941645) (lf 119860995244116) (lf 8560280153176907939914) (lf 1941645)) (node (lf 8043744303020015894674) (lf 860278797688422412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 1062972122370768988) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 3408255) (lf 7231970447087142141994) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1044916484390510612) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 6936777487219280986120) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 116557896908816) (lf 990902974870536240) (lf 963870385950048390)) (node (lf 532543) (lf 9298086850338686091310) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 111057050353712) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8117333081340843999244) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 100066027552796) (lf 9002902921859335503928) (lf 1826959)) (node (lf 6107521035) (lf 8855446074954330406990) (lf 6107521035) (lf 6107521035)) (node (lf 15906726091) (lf 990895278490615868) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 8707610881700160389140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 7453250308979743342630) (lf 4764803079)) (node (lf 35737416622121) (lf 136355548954736) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852499029) (lf 882810539720867852) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 6789032397843495747592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035172900632860393480) (lf 14362894422) (lf 8560199070791429079082) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 1135002771930857512) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 882810541465698342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 8707691939896383438856) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 837748699420753936) (lf 8117396152626348228658) (lf 15944730714125)) (node (lf 141300197695649) (lf 7822284278442500816950) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 1004403883919212594) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 7748434228663000907788) (lf 17248952513) (lf 17248952513))) (node (node (lf 319523) (lf 14227767336) (lf 7748515319844572790844) (lf 319523)) (node (lf 7315628101) (lf 8855446081551400173658) (lf 7315628101) (lf 7315628101)) (node (lf 16980517101) (lf 945863680263340100) (lf 16980517101) (lf 16980517101)) (node (lf 3359031) (lf 846758097833033748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292462395396) (lf 3309929) (lf 7453313359374526644262) (lf 1188972292462395396)) (node (lf 12550856883) (lf 7600842270470639566876) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1062954524816015372) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 7748299118475156291592) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 1044932977064558640) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 1116998268757737512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321693) (lf 93464864096298) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 8560181037701221892104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 8264925050528321617936) (lf 9002893911361545863218) (lf 88521223348365)) (node (lf 14228693186) (lf 9298140900131284402234) (lf 14228693186) (lf 14228693186)) (node (lf 6912794663) (lf 1098983324385181746) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 8117414146134136815628) (lf 3260681) (lf 3260681))) (node (node (lf 1035927981531652230) (lf 102266795671606) (lf 8707854098070271393852) (lf 1035927981531652230)) (node (lf 8781650092016033906830) (lf 1004384089891045384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 990900776048754758) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 8560090972305744085012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624500363) (lf 3309941) (lf 846770192460939306) (lf 13624500363)) (node (lf 1548473) (lf 9298023790048298139676) (lf 1548473) (lf 1548473)) (node (lf 135804116066455) (lf 828743701672427540) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 7453250292487068925960) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243039678521843730) (lf 1135023667417153620) (lf 990895278289027120) (lf 1243039678521843730)) (node (lf 1548475) (lf 1117024657037197352) (lf 1548475) (lf 1548475)) (node (lf 139103053717661) (lf 1098971775352168490) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105567) (lf 666609713886167052) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 8855364976076177129488) (lf 9003056040948131495986) (lf 188431)) (node (lf 1630405) (lf 8855446067257749012544) (lf 1630405) (lf 1630405)) (node (lf 108807751488355205487820840) (lf 1044940129259290680) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326229) (lf 8560199054298754662412) (lf 3326229) (lf 3326229))) (node (node (lf 10994736881380117200906) (lf 138550948364346) (lf 8560280149878373056580) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 891787499385962504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 1062960569982378058) (lf 17248952557) (lf 17248952557)) (node (lf 3195211) (lf 8117414150532183326740) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 7453367392674450538516) (lf 90117)) (node (lf 15772115115) (lf 123158187999296) (lf 9003074065242245660740) (lf 15772115115)) (node (lf 120410953392339) (lf 1004418174752014344) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 1004423677276291154) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946296333) (lf 3187075) (lf 1044928579018031146) (lf 1946296333)) (node (lf 16443187349) (lf 8855364982673246896156) (lf 16443187349) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 882786897200971796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 801715503818473480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117108525670547) (lf 1080987068958376032) (lf 909834881834975280) (lf 117108525670547)) (node (lf 1581245) (lf 9297978763947629002798) (lf 1581245) (lf 1581245)) (node (lf 1135028616763703452) (lf 105015977410608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056383) (lf 7305577262904345001996) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 9298113855443775946768) (lf 8560136028093227171896) (lf 1319055)) (node (lf 15637995657) (lf 8043735292514105196622) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803303) (lf 1062972119954849848) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408159) (lf 9002956940865608237068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106662426919046) (lf 3293529) (lf 8117513229723985657876) (lf 106662426919046)) (node (lf 61026184060971) (lf 119861129461846) (lf 8560280157574954451026) (lf 61026184060971)) (node (lf 6241820755) (lf 76972189679628) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867093) (lf 1062977070374420584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 8560136020396645777450) (lf 11745239183)) (node (lf 100617327796375) (lf 9150593952646429409308) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1098983322371915796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 8117369107938839773192) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 136349106503696) (lf 1044950569250865200) (lf 10537361555)) (node (lf 1564859) (lf 8855401021365870575662) (lf 1564859) (lf 1564859)) (node (lf 15101304993) (lf 122610311200816) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 882782497342357516) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 117658213859356) (lf 8117513249515194957880) (lf 6509830173)) (node (lf 1053962173398212802) (lf 9150566961834990714964) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 1062954528037240892) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 6936741465019331723284) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 882796790993518630) (lf 13355786375)) (node (lf 62125695688721) (lf 864776894657396764) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045637) (lf 909832137485139980) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114389) (lf 7748263089678137262088) (lf 16712114389) (lf 16712114389))) (node (node (lf 79724190736521) (lf 16913031292) (lf 8707854088174666743850) (lf 79724190736521)) (node (lf 12953526455) (lf 954865381221548072) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 1004413778718703654) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 7748479262460251439112) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 981863889644093456) (lf 7748479285549995622450) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 7600923351756606799930) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 133056612319426) (lf 882803389875388466) (lf 133056612319426) (lf 133056612319426)) (node (lf 3195139) (lf 6936804511016068513804) (lf 3195139) (lf 3195139))) (node (node (lf 30239321546759) (lf 16643981352) (lf 7453376421863937851452) (lf 30239321546759)) (node (lf 1495245658788495372) (lf 9150666047623862812768) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7449960527) (lf 1044957722250641476) (lf 7449960527) (lf 7449960527)) (node (lf 3506491) (lf 990873288056373268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3285391) (lf 7305757421183091310630) (lf 1138699)) (node (lf 16308920467) (lf 7084387479601361141788) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 1099000914021089292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 747672308155727880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 963877535526600768) (lf 891813885987192880) (lf 12013707411)) (node (lf 1548349) (lf 1135020364117164072) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 882798991828877354) (lf 8389369885) (lf 8389369885)) (node (lf 9445872510601273245884) (lf 9002920909869565952008) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730837) (lf 7822257235954015617040) (lf 9002902918560800620594) (lf 121508719730837)) (node (lf 12027736546106338197510) (lf 8043708263219759530048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1004410481391730744) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 7748515293456293724172) (lf 3260685) (lf 3260685))) (node (node (lf 57728185999399) (lf 123157516910646) (lf 7453376426261984362564) (lf 57728185999399)) (node (lf 15101190289) (lf 122604673695752) (lf 15101190289) (lf 15101190289)) (node (lf 62129722695729) (lf 1062972120894373958) (lf 62129722695729) (lf 62129722695729)) (node (lf 3227973) (lf 7305739396888977145876) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3408207) (lf 8707745989688981749780) (lf 90119)) (node (lf 1548459) (lf 116562057658446) (lf 8560280150977884684358) (lf 1548459)) (node (lf 120410819158163) (lf 1062924286098661384) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 1062972121699680338) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 3416479) (lf 7231925411090868355114) (lf 9731940491)) (node (lf 2007189) (lf 8265096193911231774748) (lf 2007189) (lf 2007189)) (node (lf 8120967253) (lf 909808494965243924) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 909801896485978120) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 85771570872336) (lf 1062957271447273520) (lf 1237015)) (node (lf 16980123837) (lf 7600923345159537033262) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 107764957872176) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 8559955859918876213260) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 7748515317645549535288) (lf 1269903)) (node (lf 1908873) (lf 8043744299713359953998) (lf 1908873) (lf 1908873)) (node (lf 136355549880550) (lf 882810542942093372) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162407) (lf 8707908114877520871436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 8560280123490093989908) (lf 1409392645)) (node (lf 131403384971431) (lf 138552827412566) (lf 9003074072938827055186) (lf 131403384971431)) (node (lf 51132995625029) (lf 1004400582834143244) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681428) (lf 1099008059235991647) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222791) (lf 13087653934) (lf 9002893906963499352106) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 105014500917286) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 6936804508817045258248) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 6862891436130552741904) (lf 1062970465587003440) (lf 12550627475)) (node (lf 35738222010417) (lf 9150593962542034059310) (lf 35738222010417) (lf 35738222010417)) (node (lf 827427) (lf 129749620351024) (lf 827427) (lf 827427)) (node (lf 17249050865) (lf 990868890009862156) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813393) (lf 136349911810076) (lf 8707854095871248138296) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 9150666041026793046100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 1099000917242314812) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211569) (lf 7748398204264028389396) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 1044926379994775590) (lf 13355901063)) (node (lf 62126769446929) (lf 981870486713860124) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785989) (lf 945832893937762316) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 9002641686692668473352) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 107214061027368) (lf 9003074050948594499626) (lf 9731940489)) (node (lf 136352328261814) (lf 1135009369000722472) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369947) (lf 1004423674323501094) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 9002857859474782650376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 1134986279256391696) (lf 9002857882564526833714) (lf 85837127663781805736280084)) (node (lf 680003) (lf 9150449853951027707962) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 945853783786119218) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8117396131735627300876) (lf 3293443) (lf 3293443))) (node (node (lf 127005875364007) (lf 105564793733166) (lf 7748542341442337062972) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 105014501302310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347)) (node (lf 3277117) (lf 6789203541226405904404) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 8707745999584586399782) (lf 9597722763)) (node (lf 12416606357) (lf 9150422815860589019164) (lf 12416606357) (lf 12416606357)) (node (lf 5839151175) (lf 1004396185324437524) (lf 5839151175) (lf 5839151175)) (node (lf 8658034805) (lf 8117315064743311228936) (lf 8658034805) (lf 8658034805))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 1044936275599491120) (lf 12013756563)) (node (lf 68723839311901) (lf 1135023662652096552) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 945860936517435434) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 8560280116893024223240) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 7896071233846752313360) (lf 8560235103986494619698) (lf 8117414157133615939732)) (node (lf 15503843527) (lf 8855392024062220468288) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 909828286174543928) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 9002893890470824935436) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128457) (lf 105565599039546) (lf 8560199085085080240196) (lf 57727649128457)) (node (lf 16175079569) (lf 828737104602660872) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323209264) (lf 1004418179181199434) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3162439) (lf 8560117993903508357140) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 8560181044298291658772) (lf 286739)) (node (lf 15906201741) (lf 136353267253326) (lf 8560235117180634153034) (lf 15906201741)) (node (lf 133605092909203) (lf 860268902083624972) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 1044957723861254236) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3539325) (lf 8707664936990316838954) (lf 1171471)) (node (lf 31339772796951) (lf 8043744272225569259548) (lf 31339772796951) (lf 31339772796951)) (node (lf 189124053745748) (lf 990873288258060308) (lf 189124053745748) (lf 189124053745748)) (node (lf 8389615675) (lf 1062924286098276360) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 102264245534736) (lf 1062958370958917680) (lf 12282159239)) (node (lf 16980091037) (lf 9150449847353957941294) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 122608834625584) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 8117315066942334484492) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 9298239956233342550032) (lf 9002893914660080746552) (lf 1564823)) (node (lf 7181295691) (lf 8855419053356566134862) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 1004413780195098684) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 6789149498030877360148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 9003056024455457079316) (lf 1006706695)) (node (lf 1071961176664260750) (lf 131956428636256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 860290892316508172) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 6272523563778688778248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 13826023502) (lf 9002902914162754109482) (lf 1187857)) (node (lf 9076653868811560468630) (lf 954858784151683112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 860288695038050342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7748461248061741924360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 9150287701274697891856) (lf 1099008059235991600) (lf 14698373275)) (node (lf 96718788228421268019740704) (lf 9298276001523035996206) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942115) (lf 134148203995184) (lf 942115) (lf 942115)) (node (lf 17249018081) (lf 6936777489418304241676) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813457) (lf 12482723880) (lf 9003074058645175894072) (lf 15100813457)) (node (lf 7315628107) (lf 8855446079352376918102) (lf 7315628107) (lf 7315628107)) (node (lf 13429788193594314408036) (lf 909834889686761540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277107) (lf 9002776801278559600660) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 8117369124431514189862) (lf 9740061023700435124228)) (node (lf 11289668611578869858322) (lf 1134992876326158364) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 117112149942421) (lf 1044940126306500620) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 6936642379230459625480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 909824986230177840) (lf 1204243)) (node (lf 67623924949035) (lf 981890277923356712) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 1098969576328912934) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 8560172030501967134728) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186381) (lf 7822203192758487072784) (lf 8117450195821876772914) (lf 103914386186381)) (node (lf 1728707) (lf 9298113878533520130106) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1044940128856637490) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 7231970430594467725324) (lf 3178761) (lf 3178761))) (node (node (lf 126456052433063) (lf 131953073193006) (lf 8117513251714218213436) (lf 126456052433063)) (node (lf 13893197967) (lf 630578720997998600) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 1004413780866187334) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 7453286327881157722132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3195253) (lf 9003001991155533185062) (lf 11476787339)) (node (lf 1466517) (lf 8265006121918684200988) (lf 1466517) (lf 1466517)) (node (lf 65426780905495) (lf 801722103908155412) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121131065) (lf 6789167505832317108232) (lf 8121131065) (lf 8121131065))) (node (node (lf 1220629) (lf 1008922877850550356) (lf 891816085010481200) (lf 1220629)) (node (lf 12953559227) (lf 1080987063388209192) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218709) (lf 1062954526829281322) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105595) (lf 9003056017858387312648) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 9298023783451228373008) (lf 8707854092572713254962) (lf 270359)) (node (lf 15503777927) (lf 8855401031261475225664) (lf 15503777927) (lf 15503777927)) (node (lf 62129454243881) (lf 1004418177973239864) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227925) (lf 9002902897670079692812) (lf 3227925) (lf 3227925))) (node (node (lf 32438747488267) (lf 123157785346106) (lf 8560235113882099269700) (lf 32438747488267)) (node (lf 63227757764691) (lf 882810539452432392) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194345) (lf 1044946171204460618) (lf 16175194345) (lf 16175194345)) (node (lf 3293511) (lf 7305757411287486660628) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 8117477200926966628372) (lf 1597575)) (node (lf 129754989936780) (lf 123159530176596) (lf 8707854105766852788298) (lf 129754989936780)) (node (lf 8929188018558074372242) (lf 1004393985764278284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 1098999263142862940) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 3473791) (lf 7305757423382114566186) (lf 5301723143)) (node (lf 93696104730988573316399126) (lf 8855419025868775440412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278219) (lf 1044957719029415956) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7231925392399170682888) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 117657408552976) (lf 1044946171204288560) (lf 1269787)) (node (lf 516155) (lf 8265096203806836424750) (lf 516155) (lf 516155)) (node (lf 8657838173) (lf 122609103093808) (lf 8657838173) (lf 8657838173)) (node (lf 8658067521) (lf 8560054939110678544396) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 102265050841116) (lf 8117477220718175928376) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 9150593980134220103758) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1004423675799896124) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 9002758786880050085908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8117333095634495160358) (lf 4765048839)) (node (lf 26941189333009) (lf 138554572243056) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820693) (lf 882782499154460684) (lf 6241820693) (lf 6241820693)) (node (lf 16980549875) (lf 6936606350433440595976) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035244958226898321416) (lf 14631329882) (lf 8707773023381373927466) (lf 10035244958226898321416)) (node (lf 66524279136297) (lf 837769590141796392) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 882796792805621798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 9002839845076273135624) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025429) (lf 864770297587630096) (lf 8707691962986127622194) (lf 33537051025429)) (node (lf 869299194305118368) (lf 9298023804341949300790) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892547) (lf 846774590708875314) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 8117369110137863028748) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 14362001448) (lf 8117450201319434911804) (lf 352291)) (node (lf 6241689613) (lf 9150593986731289870426) (lf 6241689613) (lf 6241689613)) (node (lf 138554573168874) (lf 1004418178778546244) (lf 138554573168874) (lf 138554573168874)) (node (lf 3424567) (lf 882786895388868628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292932182022) (lf 3342697) (lf 8117396146029278461990) (lf 1188972292932182022)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 1062926485121916940) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 8117233999950018412552) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 1062947375842476080) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 1135012667535654952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 860285396771553322) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 8707754990291166740488) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 8855220860888101011472) (lf 7453376416366379712562) (lf 121506840682645)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1099000916571226162) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8560136003903971360780) (lf 3293449) (lf 3293449))) (node (node (lf 31339370061863) (lf 105565330604086) (lf 9003002003250161090620) (lf 31339370061863)) (node (lf 1843407) (lf 860278797419986952) (lf 1843407) (lf 1843407)) (node (lf 16040714415) (lf 1004423676470984774) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 8707664924895688933396) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7453250302387237781643) (lf 3342709) (lf 882798990016774186) (lf 7453250302387237781643)) (node (lf 12685090965) (lf 7822347314543632957468) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951430) (lf 1004403881905946644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 8117333079141820743688) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243039678052057092) (lf 1080981571400237142) (lf 1044938474622779440) (lf 1243039678052057092)) (node (lf 12685107357) (lf 1135039055815114792) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520916) (lf 105015306240048) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105535) (lf 6567707499954620760076) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 9298086833846011674640) (lf 9003074055346641010738) (lf 778255)) (node (lf 15637995717) (lf 9298167925027583557696) (lf 15637995717) (lf 15637995717)) (node (lf 13282160193960349040680) (lf 1044936275599810616) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391773) (lf 8707773006888699510796) (lf 3391773) (lf 3391773))) (node (node (lf 12550791339) (lf 113262583201856) (lf 8707854102468317904964) (lf 12550791339)) (node (lf 102157552558725185994768402) (lf 1004411577682149384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 1062972121162809418) (lf 17248952553) (lf 17248952553)) (node (lf 3244363) (lf 8560136008302017871892) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 7748515297854340235284) (lf 155653)) (node (lf 15771984011) (lf 131954281152576) (lf 8560199086184591867974) (lf 15771984011)) (node (lf 133605092925651) (lf 990866691188293640) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263557) (lf 3219847) (lf 1062942977795948586) (lf 1946263557)) (node (lf 1548437) (lf 9150512887853136592924) (lf 1548437) (lf 1548437)) (node (lf 6510272597) (lf 1004410478975811604) (lf 6510272597) (lf 6510272597)) (node (lf 9445854497302812360888) (lf 828737101985349640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295408787) (lf 1117015860944044067) (lf 945863679390810160) (lf 14295408787)) (node (lf 12953559197) (lf 7084387489496965791790) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232471708) (lf 103360468844592) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023663) (lf 7453151215494289850380) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 8265105194513416765456) (lf 8707709980683172020280) (lf 1564833)) (node (lf 1908933) (lf 8265096221399022469198) (lf 1908933) (lf 1908933)) (node (lf 16175145191) (lf 1098983324787834936) (lf 16175145191) (lf 16175145191)) (node (lf 3473695) (lf 8560280119092047478796) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3342681) (lf 8560235087493820203028) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 9003002015344788996178) (lf 91277957943850287122169894)) (node (lf 5704933445) (lf 122604942131212) (lf 5704933445) (lf 5704933445)) (node (lf 68727329300565) (lf 1099005860212703327) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 7453367404769078444074) (lf 13892722831)) (node (lf 135801968418983) (lf 9298167905236374257692) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1099000914557960212) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 8560090965708674318344) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 138548129792016) (lf 1062964968028782640) (lf 10537361547)) (node (lf 1564855) (lf 9298122879135705120814) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 127556167467056) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 891789696731316236) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 119857237147676) (lf 8560235107285029503032) (lf 4362346513)) (node (lf 981897982089117834) (lf 8855446078252865290324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1062972120223285308) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 7231889370199221420052) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 891803990382477350) (lf 11208351879)) (node (lf 35737416572945) (lf 927827290380107804) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 909804096918732812) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 8117197971152999383048) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956877) (lf 1008892084880695324) (lf 9003001993354556440618) (lf 9731956877)) (node (lf 16711622839) (lf 1008908577555300392) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 945847187588923430) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 8117414143935113560072) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 1008885487810969616) (lf 8117414167024857743410) (lf 51131384569877)) (node (lf 565315) (lf 7822284280641524072506) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1004410480989077554) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 16912449576) (lf 8117459208518689669180) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1062957277017636932) (lf 7449927759) (lf 7449927759)) (node (lf 3522875) (lf 1044916484390125588) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3375473) (lf 8117414160427787976742) (lf 2885787659)) (node (lf 133602945163411) (lf 7822257242551085383708) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 860278798225293332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 6789149491433807593480) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 981891934036115520) (lf 909828284765110320) (lf 14161191059)) (node (lf 35738222026781) (lf 1008922871206674472) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983196) (lf 1004410480452206634) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056879) (lf 8560235080896750436360) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 9150422809263519252496) (lf 8707773027779420438578) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 8265069192104676802624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 891817741928415288) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 8117450174931155845132) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241161) (lf 131953610063926) (lf 8707755023276515573828) (lf 57727112241161)) (node (lf 1974497) (lf 860285394489851912) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323242088) (lf 1098987168514957382) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 7453313349478921994260) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 9002893894868871446548) (lf 155655)) (node (lf 1400973) (lf 117661569302606) (lf 9003056051943247773766) (lf 1400973)) (node (lf 133604958691475) (lf 1062972116733624328) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 1098993765584724050) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 3441021) (lf 7453286339975785627690) (lf 10537246859)) (node (lf 1098981675520901268) (lf 8855392004271011168284) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1549304248956272724) (lf 1004413777510744084) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410180968632) (lf 945830694041813000) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 9664004112) (lf 1098986069003108400) (lf 5838921751)) (node (lf 139101174472861) (lf 7822284274044454305838) (lf 139101174472861) (lf 139101174472861)) (node (lf 778327) (lf 107758515421232) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 8707529812508821061644) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 8855446040869469945872) (lf 8117450199120411656248) (lf 1564827)) (node (lf 127556637982856) (lf 8265105228598277226574) (lf 127556637982856) (lf 127556637982856)) (node (lf 1925227) (lf 882808887433527356) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 9003056020057410568204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 8707854076080038838292) (lf 4630618117)) (node (lf 131403384938639) (lf 123159932829786) (lf 8707908158857985982556) (lf 131403384938639)) (node (lf 64327672045651) (lf 860288693293219852) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 1099008066416705644) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706439) (lf 13087719478) (lf 7453376411968333201450) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 819750793317302312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139035) (lf 122606686961702) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 7231952413996934955016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 1098999263142838320) (lf 14698111123)) (node (lf 96718788228421268288241712) (lf 9298167915131978907694) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 129755190755376) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 1044912086343614476) (lf 17249050849) (lf 17249050849))) (node (node (lf 12953329821) (lf 138548935098396) (lf 9003002001051137835064) (lf 12953329821)) (node (lf 6241738821) (lf 9298276022413756923988) (lf 6241738821) (lf 6241738821)) (node (lf 7584194667) (lf 891820491177246788) (lf 7584194667) (lf 7584194667)) (node (lf 3244337) (lf 8117333085738890510356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 1062940778772693030) (lf 13356032135)) (node (lf 11216124835161333678120) (lf 1008892084880736284) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134705007206611) (lf 1004418175020449804) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 6124985639985762959368) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 117660831105064) (lf 828760191729549360) (lf 10805715085)) (node (lf 1531963) (lf 927847081589604392) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1062954526560845862) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 7453367386077380771848) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 6862972500923845558288) (lf 7305793456577180106802) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9298023806540972556346) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 945853784658690098) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427527) (lf 116559910174766) (lf 8117477222917199183932) (lf 127005338427527)) (node (lf 100949364644899552838074382) (lf 122608834625599) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 1098986069003329604) (lf 16175194343) (lf 16175194343)) (node (lf 3309885) (lf 6936777493816350752788) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10403029131) (lf 3506545) (lf 9002893904764476096550) (lf 10403029131)) (node (lf 16443187379) (lf 9297996768450533867548) (lf 16443187379) (lf 16443187379)) (node (lf 5839151127) (lf 105013292957716) (lf 5839151127) (lf 5839151127)) (node (lf 70926621122617) (lf 8560036922513145774088) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161240211) (lf 1080977173353726030) (lf 1062950674377408560) (lf 14161240211)) (node (lf 1423205656265465914) (lf 1008923970718318632) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053766869) (lf 1004418177033715754) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 8707854069482969071624) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 8043645186436697161744) (lf 8707809056576439468082) (lf 8117414157133615939724)) (node (lf 13893165191) (lf 9150539929242110165056) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1004413779926663224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 7453376395475658784780) (lf 3522833) (lf 3522833))) (node (node (lf 57728185999369) (lf 116560715481146) (lf 8707773037675025088580) (lf 57728185999369)) (node (lf 131956429406352) (lf 1004403881100640264) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132188991536) (lf 990902975072010314) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3211591) (lf 8707691946493453205524) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 8707754996888236507156) (lf 77978150488493595035746308)) (node (lf 1548429) (lf 138552290541646) (lf 8707809069770579001418) (lf 1548429)) (node (lf 133605361344659) (lf 666609717040283660) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1062970465587003455) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3359103) (lf 9002812842170206535722) (lf 3154255887)) (node (lf 65424767508531) (lf 8265105201110486532124) (lf 65424767508531) (lf 65424767508531)) (node (lf 189124053827670) (lf 1004423673115541524) (lf 189124053827670) (lf 189124053827670)) (node (lf 8255135803) (lf 1098953083654111240) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 105562780467216) (lf 1098987168514752560) (lf 14429642887)) (node (lf 16980091037) (lf 9298023799943902789678) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 111055640977456) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 8560036924712169029644) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 10469310492) (lf 8117459206319666413624) (lf 1826967)) (node (lf 5302214667) (lf 9150566958536455831630) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 945860937725395004) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 6936723450620822208532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543577607) (lf 3293533) (lf 9003074038853966594068) (lf 1543577607)) (node (lf 1071961176664227982) (lf 136354475212896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 846753702135431180) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 630578717843881992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175837705) (lf 14227767331) (lf 7748542331546732412970) (lf 26939175837705)) (node (lf 1515577) (lf 1008901980485435432) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1004403883113906214) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 8117396129536604045320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 9297861653864642740240) (lf 6936804531906789441586) (lf 8043618171440365453450)) (node (lf 106115557171361) (lf 7084387493895012302902) (lf 106115557171361) (lf 106115557171361)) (node (lf 106994141370981130044981282) (lf 134155384815664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 7231925394598193938444) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075617) (lf 12885426216) (lf 7305793462074738245692) (lf 15101075617)) (node (lf 6241738765) (lf 9150593984532266614870) (lf 6241738765) (lf 6241738765)) (node (lf 16175177963) (lf 909834883244310596) (lf 16175177963) (lf 16175177963)) (node (lf 3309875) (lf 801722100888240148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188959098322862084) (lf 3228009) (lf 9002812839971183280166) (lf 1188959098322862084)) (node (lf 11289920813158002606098) (lf 6862972507520915324956) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 1044912086343999500) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 7231790284410349322248) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 1135014320159031342) (lf 945853783786012720) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 1008911876090232872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 1099000915765919782) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 8707745983091911983112) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 7895990169053459496976) (lf 8560172053591711318066) (lf 121506572230797)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1062954527366152242) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 7305757406889440149516) (lf 3211529) (lf 3211529))) (node (node (lf 126455515504774) (lf 136351119769646) (lf 8560235109484052758588) (lf 126455515504774)) (node (lf 16040714439) (lf 1004379691844468744) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 945864779774967878) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 7748434233061047418900) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3228021) (lf 801734195516145706) (lf 13624270987)) (node (lf 2007219) (lf 8855301932278463594524) (lf 2007219) (lf 2007219)) (node (lf 135804116164807) (lf 1004400583371014164) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 6936741458422261956616) (lf 8121032761) (lf 8121032761))) (node (node (lf 1243008891726479364) (lf 1080980471888609364) (lf 909830483788398640) (lf 1243008891726479364)) (node (lf 106115557187741) (lf 1117015860944044072) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 1062972119015325738) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105591) (lf 9003074032256896827400) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 7896134284241535614992) (lf 9003001997752602951730) (lf 270351)) (node (lf 127008023109831) (lf 9150548936441364922432) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 990896933730746424) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 7748542315054057996300) (lf 3277077) (lf 3277077))) (node (node (lf 10994736881380318601250) (lf 131953878499386) (lf 8707809066472044118084) (lf 10994736881380318601250)) (node (lf 47834460741651) (lf 882780300131205128) (lf 47834460741651) (lf 47834460741651)) (node (lf 141303419347177) (lf 1044957722653294666) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342663) (lf 7453331363877431509012) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 8560199058696801173524) (lf 1204363)) (node (lf 1433647) (lf 131955623329876) (lf 8707908148962381332554) (lf 1433647)) (node (lf 8929206032956583854226) (lf 860280996711710732) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 1099000919389798492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 3506559) (lf 7453331375972059414570) (lf 5301985295)) (node (lf 101717107957927) (lf 9150566931048665137180) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 1062954525352886292) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 7305712368694143107080) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 119856431841296) (lf 1062960569982206000) (lf 3959660571)) (node (lf 516151) (lf 8855392014166615818286) (lf 516151) (lf 516151)) (node (lf 6510321697) (lf 115461539381296) (lf 6510321697) (lf 6510321697)) (node (lf 8658034801) (lf 801717702841729036) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 105563585773596) (lf 8560199078488010473528) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 9298167932724164952142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1044940129527726140) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 765693303735009300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 801731996492890150) (lf 9597689991)) (node (lf 62125695688745) (lf 138555109113976) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433477) (lf 1004410478438940684) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 7231754255613330292744) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035244966473436872716) (lf 15033983072) (lf 9002920928561263624234) (lf 10035244966473436872716)) (node (lf 66524816023593) (lf 864791188308672552) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888187405) (lf 927820693310341136) (lf 9002839868166017318962) (lf 18143888187405)) (node (lf 1153027620231151800) (lf 8265096208204882935862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 860290894866645042) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 8560090967907697573900) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 417827) (lf 14630469672) (lf 8560172059089269456956) (lf 417827)) (node (lf 7315431437) (lf 9298167939321234718810) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999)) (node (lf 3211577) (lf 891794094777827348) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188972292932182020) (lf 3178861) (lf 8560118003799113007142) (lf 1188972292932182020)) (node (lf 16308953267) (lf 8264925057125391384604) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 1062972117002059788) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 8559955857719852957704) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 1116999922454822970) (lf 1098976173398310960) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 954876376337989672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369941) (lf 860288695306485802) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 9002902895471056437256) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 9150368766067990708240) (lf 7748524321546269409330) (lf 121506840682637)) (node (lf 56630687948871) (lf 9298167921729048674362) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 860290895269298232) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 8707709956493916209164) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663433) (lf 116560447045686) (lf 8707908141265799938108) (lf 26940786663433)) (node (lf 1974479) (lf 1004393985495842824) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 1044943972181205062) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 9002812830075578630164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3252619) (lf 909820588183650346) (lf 1155085)) (node (lf 16443220153) (lf 7896134290838605381660) (lf 16443220153) (lf 16443220153)) (node (lf 999917328870719638) (lf 860290892853379092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 8560054936911655288840) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046450943836164) (lf 1008926176385433690) (lf 1062952873400696880) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 1135043453861691432) (lf 16980091067) (lf 16980091067)) (node (lf 1008927827197329564) (lf 105015708942384) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 8265096187314162008080) (lf 7231970454783723536440) (lf 86441664369572614215221262)) (node (lf 13356277897) (lf 9150666030031676768320) (lf 13356277897) (lf 13356277897)) (node (lf 13282196222757368004648) (lf 1044957721445335096) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490077) (lf 9002920912068589207564) (lf 3490077) (lf 3490077))) (node (node (lf 11745452171) (lf 116561118134336) (lf 9003002007648207601732) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 909801897895477256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 1098989367538212938) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3260747) (lf 8707709960891962720276) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 8117450179329202356244) (lf 286725)) (node (lf 129204361715851) (lf 136352327729216) (lf 8707773038774536716358) (lf 129204361715851)) (node (lf 118211795902611) (lf 1004423672310235144) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 1044957723190165586) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 1098971775351783466) (lf 9887580933094851559428)) (node (lf 2007229) (lf 9298086840443081441308) (lf 2007229) (lf 2007229)) (node (lf 8120885333) (lf 891794096455729172) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284664) (lf 846751500763267080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295474325) (lf 1117015865977405536) (lf 990899676335603760) (lf 14295474325)) (node (lf 16980123837) (lf 8855274920576303972398) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 122608163455024) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 7748299120674179547148) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 8855401004873196158992) (lf 9002857885863061717048) (lf 1826977)) (node (lf 1613961) (lf 9150539936938691559502) (lf 1613961) (lf 1613961)) (node (lf 16712016103) (lf 1098979471933562936) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 8707854071681992327180) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 8707809040083765051412) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 131955757547606) (lf 8707908153360427843666) (lf 91277957943850287122169870)) (node (lf 7852433491) (lf 860285394758287372) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389332) (lf 1099005867393450088) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 13087506460) (lf 8560172049193664806954) (lf 11745222795)) (node (lf 135801968418967) (lf 9150666010240467468316) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439131) (lf 860280998456541222) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 8707664918298619166728) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 702640709391581200) (lf 1098993765584617520) (lf 12550643867)) (node (lf 1564847) (lf 9298140893534214635566) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 127550328922160) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 909804095509233676) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830161) (lf 123155772080156) (lf 9002956965054864048184) (lf 6509830161)) (node (lf 1053955576127045770) (lf 9150593983432754987092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 1098983325056270396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 7305676346494193844244) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 945847186716229670) (lf 13355835527)) (node (lf 62126769446953) (lf 954848888546983964) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 1004413776973873164) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 8559919828922833928200) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956873) (lf 1008913529384468508) (lf 8707908131370195288106) (lf 9731956873)) (node (lf 136902151184567) (lf 1080966172666970152) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 1004418176765280294) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 8560136001704948105224) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 1080943082922639376) (lf 8560136024794692288562) (lf 51131384569869)) (node (lf 581699) (lf 8265006138411358617658) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1004411580500721714) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 7305739392490930634764) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 100067235512366) (lf 8560181066288524214332) (lf 88859811120682653817520134)) (node (lf 12322920488879339946054) (lf 9298276029010826690656) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927727) (lf 1062957271447494724) (lf 7449927727) (lf 7449927727)) (node (lf 3178813) (lf 1062930883168043028) (lf 3178813) (lf 3178813)))) (node (node (node (lf 5033271307) (lf 3408241) (lf 8117450189224807006246) (lf 5033271307)) (node (lf 1089973376620322962) (lf 8264979100320919928860) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1098999269653250196) (lf 1004393986301149204) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147509) (lf 6936723444023752441864) (lf 8121147509) (lf 8121147509))) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 945857082320945200) (lf 12013723795)) (node (lf 68723839311931) (lf 1080980466318344232) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890978005) (lf 1004411579963850794) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 8707809033486695284744) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 9297996761853464100880) (lf 9002920932959310135346) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 9150512907644345892928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 891813887665029176) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 8560172032700990390284) (lf 3375377) (lf 3375377))) (node (node (lf 31339370061833) (lf 136351656640566) (lf 7748542345840383574084) (lf 31339370061833)) (node (lf 1843345) (lf 1004400582565707784) (lf 1843345) (lf 1843345)) (node (lf 13577312605488510992432) (lf 1099000917913403462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3293509) (lf 7748461254658811691028) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286727) (lf 3490127) (lf 7453376399873705295892) (lf 286727)) (node (lf 1941675) (lf 119860592590926) (lf 9003074066341757288518) (lf 1941675)) (node (lf 133605361377491) (lf 1098953083654496264) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1099000918718709842) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 3473789) (lf 8117369126630537445418) (lf 10537279629)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 189122443133012) (lf 945837291984273428) (lf 189122443133012) (lf 189122443133012)) (node (lf 2056315) (lf 990866690986606600) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 95667175669776) (lf 909835981346619440) (lf 12282159251)) (node (lf 1548445) (lf 7896071250339426730030) (lf 1548445) (lf 1548445)) (node (lf 778319) (lf 122608700391472) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 9002677717688710758412) (lf 1827007) (lf 1827007))) (node (node (lf 1826971) (lf 9298167898639304491024) (lf 8560172056890246201400) (lf 1826971)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1004410481660166204) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 9003074034455920082956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9003001981259928535060) (lf 4630683653)) (node (lf 855780147877691534) (lf 136354072559706) (lf 9003056064037875679324) (lf 855780147877691534)) (node (lf 51132995624981) (lf 828739303625916428) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 5460866824533992112136) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 13087752250) (lf 8117459198623085019178) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 837765192095219752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 860285396503117862) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 7305739390291907379208) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 8264843985735028801552) (lf 1062977062656868400) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 9150666020136072118318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 129757338239024) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 1062926485121531916) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813469) (lf 11677319208) (lf 8707908139066776682552) (lf 15100813469)) (node (lf 7315480645) (lf 8265123247394833252438) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 891820484734795844) (lf 8389501035) (lf 8389501035)) (node (lf 3162419) (lf 8560054943508725055508) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 1098969576328527910) (lf 7305658333200028598407)) (node (lf 11216124826914795094032) (lf 1080949679992406044) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785941) (lf 990868890211549196) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 666607514862911496) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 123158389325864) (lf 846774590507466800) (lf 10805715081)) (node (lf 33539064487979) (lf 954868679756480552) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1062972118746890278) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 7748515291257270468616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 7084333429808762830864) (lf 7453367409167124955186) (lf 86322065875085)) (node (lf 1630403) (lf 8265069188806141919290) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1004418177570586674) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8707691942095406694412) (lf 3326211) (lf 3326211))) (node (node (lf 127005875298439) (lf 117659421818926) (lf 8560199080687033729084) (lf 127005875298439)) (node (lf 13893198023) (lf 122609640030271) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1099000917779185732) (lf 16175194319) (lf 16175194319)) (node (lf 3326269) (lf 7231925398996240449556) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11476770955) (lf 3539313) (lf 8560199068592405823526) (lf 11476770955)) (node (lf 1548467) (lf 7600923335263932383260) (lf 1548467) (lf 1548467)) (node (lf 7986667591) (lf 81370236190740) (lf 7986667591) (lf 7986667591)) (node (lf 8121131113) (lf 765686706665242632) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161436819) (lf 1135020368882270286) (lf 1098979471933243440) (lf 14161436819)) (node (lf 1423205656064114716) (lf 1008926169741606952) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 121510733455517) (lf 990896932791222314) (lf 121510733455517) (lf 121510733455517)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 8265006115321614434320) (lf 9002956961756329164850) (lf 8117414155484147122316)) (node (lf 15503909063) (lf 9298113881832055013440) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 945860937456959544) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 8560181039900245147660) (lf 3178773) (lf 3178773))) (node (node (lf 10920940896786848227366) (lf 117660227125306) (lf 9002920942854914785348) (lf 10920940896786848227366)) (node (lf 1728595) (lf 860290892048072712) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1004423676739420234) (lf 132507192107241) (lf 132507192107241)) (node (lf 3227975) (lf 9002839851673342902292) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 9002902902068126203924) (lf 1138823)) (node (lf 1941693) (lf 117661971955796) (lf 9002956974950468698186) (lf 1941693)) (node (lf 8929206034056162730178) (lf 1004384090159480844) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 1062970465587028060) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3383707) (lf 7453313361573549899818) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9298122869240100470812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189124053827668) (lf 1044940126843371540) (lf 189124053827668) (lf 189124053827668)) (node (lf 16980599027) (lf 6789203534629336137736) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 113259361976336) (lf 945866977925742640) (lf 14429905047)) (node (lf 1564735) (lf 9150512897748741242926) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 111063492804656) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 7453250294686092181516) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 95667980976156) (lf 8560181064089500958776) (lf 1564815)) (node (lf 7181393995) (lf 9298140911126400680014) (lf 7181393995) (lf 7181393995)) (node (lf 16846266603) (lf 990896933999181884) (lf 16846266603) (lf 16846266603)) (node (lf 3506473) (lf 8117315071340380995604) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 765703199339659302) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 138553498501216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820741) (lf 1004406080392364044) (lf 6241820741) (lf 6241820741)) (node (lf 16712114419) (lf 6567671468958578475016) (lf 16712114419) (lf 16712114419))) (node (node (lf 26940249612297) (lf 14228676692) (lf 8117477213021594533930) (lf 26940249612297)) (node (lf 35737953558569) (lf 1116988373152940072) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 860290894061338662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 8560117987306438590472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 819734300642836496) (lf 7231952437086679138354) (lf 1286173)) (node (lf 141300197728441) (lf 9297996782744185028662) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 860288695843356722) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 7305712370893166362636) (lf 17248952545) (lf 17248952545))) (node (node (lf 1008911880453062800) (lf 13825065000) (lf 7453367414664683094076) (lf 1008911880453062800)) (node (lf 7315480589) (lf 9298167937122211463254) (lf 7315480589) (lf 7315480589)) (node (lf 16980484331) (lf 1004413780731969604) (lf 16980484331) (lf 16980484331)) (node (lf 3326259) (lf 828743699055116308) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061023700435124228) (lf 3260777) (lf 7231952430489609371686) (lf 9740061023700435124228)) (node (lf 11289920815357025861650) (lf 7084333436405832597532) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 1044957718492545036) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 7305577260705321746440) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 878304194132918326) (lf 990889780730806320) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 1080969471201902632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 105014769352746) (lf 8389402717) (lf 8389402717)) (node (lf 139104127525053) (lf 9002893888271801679880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 8043564121643404345360) (lf 8707746006181656166450) (lf 121508719730843)) (node (lf 11953940565910645915652) (lf 8265123232001670463546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 1062972119552196658) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 7748479264659274694668) (lf 3227913) (lf 3227913))) (node (node (lf 126456052375686) (lf 138550143057966) (lf 8560280145480326545468) (lf 126456052375686)) (node (lf 13893165199) (lf 666607518017028104) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 8117369114535909539860) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624369291) (lf 3277173) (lf 828755793683021866) (lf 13624369291)) (node (lf 16443138197) (lf 9150449837458353291292) (lf 16443138197) (lf 16443138197)) (node (lf 118211661586583) (lf 860288693830090772) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 7231889363602151653384) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981046450943836164) (lf 1117009268907638868) (lf 945859281344233520) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 1135030259721961512) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 1098983323848310826) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 6272559594774731063308) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 8265069165716397735952) (lf 8707908135768241799218) (lf 221199)) (node (lf 8486466157489704943750) (lf 9298140903429819285568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 990893079467360312) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 8117477196528920117260) (lf 3293461) (lf 3293461))) (node (node (lf 10994736874783047434250) (lf 136351925076026) (lf 9002956971651933814852) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 1004410478170505224) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177961) (lf 1062960575552520266) (lf 16175177961) (lf 16175177961)) (node (lf 3162443) (lf 7748479269057321205780) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597579) (lf 3211609) (lf 8707773011286746021908) (lf 1597579)) (node (lf 26941189349415) (lf 136353669906516) (lf 9003056054142271029322) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 765688908842614796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1062977068226936936) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 13087408144) (lf 7748479281151949111338) (lf 9731956875)) (node (lf 101717107859607) (lf 9298140883638609985564) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1062930883168428052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 7453286321284087955464) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 123154966773776) (lf 1098989367538040880) (lf 6107144219)) (node (lf 516143) (lf 9150539919346505515054) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 122609640030256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 828739301008605196) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 113260167282716) (lf 8707773031077955321912) (lf 2214830097)) (node (lf 129207314800843) (lf 9298276019115222040654) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1044938474623066172) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 6567806583544469602324) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 828753594659766310) (lf 10134560903)) (node (lf 35737416622097) (lf 783712100156768284) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 891789698409218060) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 7305541231908302716936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035244966473436872712) (lf 16107724912) (lf 8560235099588448108586) (lf 10035244966473436872712)) (node (lf 11511308769138242404392) (lf 954863182198259752) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555817045) (lf 1004411579695415334) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537319477269) (lf 954842291477217296) (lf 7231970451485188653106) (lf 33537319477269)) (node (lf 9445602264933595545760) (lf 9150539923744552026166) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925315) (lf 846774592856358962) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8707664920497642422284) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 15033172008) (lf 8707746011679214305340) (lf 1368103)) (node (lf 7315628045) (lf 9298239996915272777818) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 1004423676336767044) (lf 7584211023) (lf 7584211023)) (node (lf 3326265) (lf 909808493555744788) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9731907719) (lf 3244397) (lf 8707691956389057855526) (lf 9731907719)) (node (lf 12550824083) (lf 8855220867485170778140) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 1098983321835044876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 846777889042399280) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1008919572671741992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820701) (lf 860290894329774122) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 8560199052099731406856) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 9297942718657935556624) (lf 8117459203021131530290) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 9298239979323086733370) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 882810542673657912) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 7305793435686459179020) (lf 3178765) (lf 3178765))) (node (node (lf 57727649128487) (lf 117659958689846) (lf 9003056046445689634876) (lf 57727649128487)) (node (lf 1695889) (lf 1004396184519131144) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 1044957722384859206) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 6936804515414115024916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 15944059559947) (lf 3449251) (lf 945849385739485226) (lf 15944059559947)) (node (lf 1515669) (lf 8043708243428550230044) (lf 1515669) (lf 1515669)) (node (lf 1108007568553951382) (lf 1004406080929234964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 8707628889501600137224) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678521843716) (lf 1080983770423492698) (lf 1098981670956531760) (lf 1243039678521843716)) (node (lf 12685107357) (lf 6863008546213539004462) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 122607894986800) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 8855391997673941401616) (lf 7453331383668640809016) (lf 1319067)) (node (lf 1908935) (lf 9298239982621621616704) (lf 1908935) (lf 1908935)) (node (lf 13282196226605860044840) (lf 1062954527768805432) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522845) (lf 8560235083095773691916) (lf 3522845) (lf 3522845))) (node (node (lf 15772016811) (lf 117660629778496) (lf 8707908145663846449220) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 1004413776705437704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 1099000918181838922) (lf 1990771) (lf 1990771)) (node (lf 3293515) (lf 9002857866071852417044) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p40870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eee43f87baa7674a0412a53b1a1da1ad487753af8ba217f29d6c1fb05b14eae31693a986ae4e9e3f38878a74b03649b853a3835a0d029d0d31b10f14e7e022939703a94e760989290a7370104026838c845b1c44116819aa73301342b58376a72f02ac053802286af0d141ab539589e614929c9cfc321f20504795523b825e48ea9c8c427088210f4802538f8d3613c436e441b86a6106a9c6c32701464a4a9c5c1a105ca4e2608e814aa70f10d48f8477f8fba1dfa9c2c69d05b54e0e245848714494e062e685cb0a85276e4ed89b5057226c24edc2bb057a276a9bfc8a9057a22c29bec08f02dd4de69bc937d028a051c717537d9cb60504722537b8ac2162a9bcce531c76050c7624f7d875e0ef47be5377a01a10a48fb5375a05e47f42199224a6e71bd437e86d8a6e30d1401780fb26320d5a9b7cad914a20b94564441b8c36106a9b6c353069a11929b5c125011a059a9b4c72b0b721b6a9b3c5150cba0dbc2405365a21a3f242199126883703bc20d5363871a0f3c1bb53618106248a9afca0726bb0b944fb535b86a216942a14f139f2e3c4c0a09064a6b314ec00d81d685bb0c8c16e5357808201829aac59100ca14d40fb884f0f471f443d14e4d9cce39340a08e30a6a7279c4e182b7140d4d46072841ca69f4d1c9a5534d803201829a5c04103ad4d262898515082d4d1e2b485650e214d160fd82da84ab06f412a4b5184862c4a547ca8f16a20b945b6534386a6039420d53418d3a0b72958c72b25614cfe397833ea67b0d4c20d533b8b6e150a99cc55300724cde2be933580b24cce42c875b906e1d6a91fc7090e0e48fa3fbc56103a51e963fb87a4a663025411442df86460b7a997c3230d3a0b7a11ac32704694cb619081ad06754cae2a4857ca65308c4993c5d90baa150a992c46b09253dde0dd806503f13d961c683d506ed0d0e39d83429ec33d847bb8f65075e3e1a7bbcf611eee0eb47b453238a920d5a7bbc3b31ec33dec7bb83b91ec14c8637e86f30d154c7e38b86bca3f70ed41d891faa63b06ec03481f88fcf20dc3f3531b906e1dda98cc7e90ef31f443bc53178a6e14e4354524f8ad6493a98ac7030dfe1bf40e582b3032208da989c3210e7606d419f53118e764c3e0da8340a61b170418f8243012a089a985c7170d2216c426586bf0bd24c26444888b10cd4c1e18693058e5e0d02981c71b065d4c0628487230a3d4bfe0d883408dc7023c04686e3008a008a97ec6070882036407d825525f71ebc3b752f9a5aa1ca438852f7869e145c28a83768d0319ec3408710a5eb110407d52f380d207da978c60708820364317928104ad1ebe44187aea5df150c31985baa5db03bc20f4297863a0a5a975c7550fc14ad618c92b4a5d30d3c02380af06ed4b9e14e924ea5cb121451052e38046495413282aea5c301c41d252df825204941d252dd8fa64b6e44b87a48293142428f814925b320ec3bdc88b0ef54b5e3fb8808a5ab1a6434b8542a5a701c41d352d18b420e8c34f8542a59f0c841a152cd8cfe162a965c17701794b2634d84f10dbd4b1e08f84a0a58b170411e85eaa58717040e08228a58301c41d452bf8d3e102425b52bd89e24aee18a86e0a57314240d492b50a3e4ade3ec88419086210295ac1a9066505e618e81c10b8208a40bc8298a5670c8c35292b18b961c42957c51109ea1492956c51306461a9c38852ab814605c60d880d082df05bc0bf8170a5531124953c0d901f94a962ac803b06c91d564428754a5470fbc22f468d8d3a1c42344c68d0dea1a22950c7410fbd4a7e35984470c5d1f8e3f1885f90fa217a94ec6b50c5d1d263a488770c5d4a6e3308117055d4a6621a80db01f94a5e330811708fd1dd64318774a52b19e433e8710a527174411a52918d3612da3a6c3510e994a3e2b0928d853e4a2e02481d68e9b169403c83a68e8b151c3aa875b0e8a1d3443988590c5a14bc2be5289a5123ffc1408fdea5130a1c13c8feea50f0a1c1378fdca50b1a9416d4793800e00143c9528381c2037c0cd52818f5e220c438527f864e176c11a527d864e08ca91bc5170bb60f62371c14f02b202340cd80df246d1b8637086f30dc548de0488023029e056491b527b8096008a93cc8510af91e4e30382548ea31d443c947f3906e1fca93bc6f10bd622543fbc89710c91fae44187f68e831d043f55267800e001493352758fd6220c428480790d6201a92fc34d24bd1e664418798a4e71fcc2be874d10b149c61d991068f7f1d443df526f8b22163c85248178e92205a936c55306c549ae2be88538e8a214a934c57d0a5e189a933c2cf0c0e095a3d9c7490f6549961c2926386f23dba3f6c7450fd91e36442878ca4c33c8410b8f2ea4bf11741ac422f864e08ba3ffc74d0ffd1e2e441878aa4bb1ec43cec87d0f39496e2aa857ca4b320fc3b4c86b0ed1495e088811500454956089810f0045494e28980a50142008c20584b7096a16841d3434186420d02928c095047e02fa927c04d03ad49363e08897110d0cc618c8330a497122c2428a28a49306040c4816ca48f491c8c683b12335491e1da83bb2311491609281290751490e921919f077a4622921c3b707624642920c3bd236d48fe0a8815b033548f60c1818b02d948ee37d86f304020b7a91cc6fb0de6049c16e52378092066a91ac24104962572919c1a9065d) (q (ReplayFast.packedGroup 6 0x509aa2dc5c1250e1e942f4545982460494011542785d2509a982c1b12609515e094816c8f0b1da43c25455837e0ac2a29c8291015514637a86fd0dbd513e7958f23075a3c9aa26c3b12215512e32c8710a8930e44a23c5c90791511635082dd0c2b18543885443835a510639c8340a87f1bdc11a543da87a0eec1da9102a87b441c1d89118a8771a9416f54398d3613a436f5355812a17049aa5437823a0b940a6543585d61c6c198540f833e50bc174940ea867025411f80bca86307241588705046d50be26d87190a3d50b60fd86f30dee0b7c0c59406a85720fc434876910724b6c12480950b824b1444b81e5017d50a6a0386ff05bd509e34982d6a84b1c6c19894238d7e21dc3ea54058e4a5012a10c17727d9507e96d8766a83b13a4292541b8d2a0e44250541983fe169aa0bd2550561505604e83caa8271a9c25d54118116008aa07c11d09b6068c41d877b010605329f2c5bf27c9503611f809527db0cc49f680bca81717041209404a813028ca03c1fb24f950169f8940390de17a2449c5b10e2e138c08f869107221afc44884a08eff1afc3bf8892a803048434a82d6a7ff048425053fd808207529e5d3cb0a3d4b2e965814ca7f715840ea53f9825212e29fbc5bf079122463e88890a7eb1de441253f38e0a12022f6c2d703e249f22f3c5ed0dca179a9f8c1a127df1c9419853ed8ed61f629f5c0a324f94fa627b93dea7cf1c9c19892b7a56e147a9f2c09707914f8e43485eaa7c31a6c25c486f8fb621ba9efc1af0a494f761c89102a7b716fc2f553d98a3e4f5e420886ca7ab174493e53d38bb649f29e8c5c904514d969c89364a79f205c3f253cd8b7e17929e5c6bf279321dc41d53ada78a496405f434386420d0a9cac7a30f114dfe87690e1077a3c7a9bbc1ad259d4d8e01e803f033505f60be884ca6ab02f42f493538eda21ba9a2c01700c14cc62a793aaa6530da424048838d22220a991c02f27554c0e43485e8a5fb174411852f58f8a2112979c6bd0a961afa929c09f24a508b6193822ca5e30d449b152e383764d52968c32525c549a62a39268a58f0c9c99452c3837a4bc295cc1bd25f905260d1814882f308f40bc52b1a7224dda954c02725e94a7e2a5929ea50f08f4961526d86324ae2928c323275948ce2889394a3f70edc8fd489d80524c8a44dc699256122669bf88c0912f0c7c9984895864e4d12445c9db26a5222618c9302910b164c97948838a164b1a43ec34724d921ae1a892d0908700bc9544837850a4a1a129c1bd04a50cce18c8332844f0c7c11341f5837607d20fcc1bb03f107de0dd81f6873b0d241ce482f834a494228fc5090a3d0d7e1a3835e86cb0d1c1b24299863a0a620e3c1b9038d07160dc81c484530c7c114429b863a0a6a112c31f0449095e0de82568fbb0c64919432f86320cba196c31906590ff61a583fc86c30d1c1b04363868e0d8a1b3c34706cd0fe61a583f888030d2c20043fb86960fea24ec50b0939128628584a08793143c1e447818fba1e023edc7dd0fb51f163ee87c48f531f743d4476d8fba1db20bec84302f91df6421877c901f210c40747d1908620ba3b5c8430ed500563e880148f9f1f443e7475d8fa21d723dbc7d10f6d1d2e41b874a906b20dc41a4823906e208a3b2c8370ec9206641b881890d321ac434480d90d6203243bc88b111120a64458828900b222c402484b912e212a3a7c8970e9d209e44b88269013225c40447c1912e1f023dcc8970f71218e43188769043218c41047cb90c61f2a419c87d10651fee43e87fa8f9321f43e447ad90fa1eb23b0c87d0ec1207e442881e8f7b22143de47ab910a1eaa423c883108d1cfe441873e9027220c40946f191361bc2427c8990de1213644e86f0909722543784535909614d2424c8490a69211e42385348f13213c29a4787909a14d20bec78702f91e163c2817c8f031e240be474f8f0205f200ac74f00291d2e3a580148e8f1d1c00a47438e86005239fc73f00294f1e22c93c285ab0c6c16a42d786360b5a24fc50b093d0f3628783cc878f143c1e343cb8a1e0f2a1ffc34b07fd4e76289939ca70b0c8c9c252918a264a4299fc321267d0d0e0da8342a6830c8c9a0535186a64d42973c56b25cd4f160d39300a56b1c9c95a531d8b264c7296fc35125bd4b861a892e0a5db186c97652c186a24b02957c1af255d4b4e1a892d2a54b0d1c95252bf8a264afa949c32725254a16191928484630c9c1184237864e08da1ecc51707b10d661a883588967144c25953c3869a0d621d5c35107550e961a883a487470d441d142ad864a0ab2158c32505610ace19282b2882f0d4c20b42e186460b8216dc32305b50b6619182d8883f0d4c20f441986a61062241c5150905120628a848088ff145423f42ab864a0aaa157c325055d0dde1a78376874f0d441d343a986a20ea220ec353083911ee28a847a88fb145423e433d86420cf219fc321067d0cee190833a8a4b144429244bb8a2612ea25bc513096d12d628984b48973144c25c524586a249129ccc34f27314d261a99348a60f06b498352978a2a4a5a94dc32525354f0606c825525f603f29dfc8710c5908ce0e881d70aca08ca9ded24f03ae15841c653bb845e02ac0518060a773129c0cd47838f0605f29dbc02f06ad4ed607e887fa6320d5a3bbc8370eee03ea3cac87f0f29) (ReplayFast.packedGroup 6 0x53fc0188017003214dc29c85510d160824133888b19ba34dc6b28d7917d254646b7950d0c1207caa8cc45308a231dc6c2951781b23344a77d3a1255107ce1a3842106ca1fd43f8881703e631dc22994ef1add07ce0dd8323064e009c06c801513de07cc4e74cd18a8e3342a8ac3650a5e0ff2a89c36507fa544640b87f0aa1f28bc2608a34aa1b35942358d6ea4e700e42a9846b0a8e19bc9398364aa170c9419387f6a9ff1bec1928709064253faa84c5470cde4ce2a83c46b145154163ac95038eea03eaa7fc2cb0c861a0a668c60717953336192832703b315ac02681d8997316243414cb787460e9429b801703b132ce2cc92c0995f10849e14cab802e0242653c3cf0e9931962a9835e9833128c9604bdb8bc62b5a5e5c66f088218b259ac60f0c8d298e22b93c2862f0c8c19282d381de186c13342958b3216ea149c6730c59088e42f85b282731c0c19186fb064e0c8409c820d043208546558ca7199a32dc1118cb3050209a466886db195e1ad41678acb161208e45a642238272085465b820d194e32ac10c8323064e0c84195829304ea32bc1678b05158208ec0f3822312c10a4e65b8cab0656333438186fb064e0c8466886db0d6a2c5456d823b03ce25cc111c0cb17b504e660c8b3518ca00ac6558a63196653fc65b831104de0a1c10b820b195e33446668ca70a9604e422082218c0e0364a82817d8572540209ed3a101f504e62a580d9183200ac5e58323062e0c941938321197204e409e84412a062b0455e8ab115b60b4c149829504460884357817caa07181c06c95032a0b09543bb87b4aa070aeca80c0fb274218b265cc02b19721d8c3ba80f4a9ff32cc6558c65183206140c6832105c6050419581671339298e6558b3518ca30643818323030a0634193832104f20a041348cb702ce334465781412a02290c5318a57059e08f46538a75041e4da4a7f8cccaa0332dc19183272a02083c65382cf148208e452a550199a232dc38186fb064e333436d86b514c208e452954ff8d6a29e259accab050a32dc1398caf04fe32cc14583230df60c943848321065653fca80820f194e0b3c59a82bb0d0e2d2aa80ccb71966334438186fb064a1c241908ccd0db61ad459d82bb0d0e2e02a7fc285196e09cc657828b19a21c0c19186fb06422b041678ca7041e333436d86b515b532e60328087016a0ef45ed8387197153f616794fb8b223ddaa7cc55329ef00e41b254f58df61c2434554f38aa64caaa78c60929df03741fe54ed8df61c2434354eb8c0e18b2a74c60f26a14fb637d87090d054846192832711cb01040e847c38b821f0a471c31b0d26212a470c725034a092c9f648df8826120a30cc35311be238c47288e107e20e4426392108c2b186430a46bf8d261afaa3dc023272e51eaa73c639264d539639f876f01f5511e04e9446a9c7205c29a54e18dea1c142fe527b8336530c93d54df8e661a1aa6ec09f0142008aa6dc4f529b31ccc9ef42d5823a1a4c16a54d786024cbaa6ac65f0565534e18483408c9f069ca3042998c9e043414c54b18362028c19b94b124f952be271877e866f083419b53c9836252ba360d3c90d8153461648735259d1dfe174877ea8bf0c0ca2f54cfa4aa008c12d82aea9631bdca5854cd84be0b72a65d257090152ce3268298866f06c419b94af86060ceaa56c44d0975486e90d91af0ce648c290dc66f0cea46ca19bd21b255652cc39a873901461bdc11a80410e761be437986f5036252b4a55833705860e1c9ac924f07be1d34190942903fa008c13f8281298611ec23294c10a0a12cca579383143552be5ad8bc715460ba4a5753db8aea4f6aa64c1170905531e26189aca98b1a449e5521ba55652cc39c80a30dee08d4020873b036252b4a55830303fe07f419d82c3070e4d642dd827f0502008c1ef874d243653060918166a437530428294b523d33d848fd91e9077a486aa61c0ed01d2066aa60c46508ce52fe2058500a97b12244d14a9f89ae13642608a9ea977100c23d54b989ae13644d654b7820e059aa5ac4d709b2134454854b3836252c61818340a95f2e6c5e18bc71776224c55154ada4fa08bc37b85d9259e0b0c9a554ab860e4c12a54c12705f6059aa53c323024e066aa52c12705bd528e51e84c3145d52869d38626a7ff1a549ff530d834a4c3439292db0fa60cca981c4e30b621c5c0d1942f26064f2aa4fc19f0e2e020ca1652cb833e1dac3be92caa93b020c0cf942f2937496405e545d824e5172a4cc0ab039208d23c2c7850179525e201847ea903176ca40549583220acaa49c73b0a4952460d1942e8f87090c2f4414b8f86052aa47c4d709c62a8aa46c80d107d522e091810302d1522608b8480a90f025c04a8b16a7971c649e55485a72e08d2a41c35306a212d2a40c0af046951fe3c08810a8fb04b40cd47c38efa1f0a3bfc11d0d261dfc0a65303907e1ba4981547b83fa49f2a3bc2d728ee1282a3cc31b0f821d3c16a810b04a20abaa3bc7d10f8551d698d87a0a8e7100c94b542985e650a2a38c1fb27a702bc9e9544586465112a37d363004551b69b18060a8d71dec0a65469825213ac0b653e783524f9aa33c13305b95196414883aa8c70cc40a6877d0fb1518604b80bca85b16c49aa5429a85a07ec1a0817f030650a2a2fc73925fd4fa639693e8a8bb07ec9975427823a))) (q (ReplayFast.packedGroup 6 0x144c51683370df21c1c34195ce89a7144c28b89a50722267a13ec24b2b8509ee13d8e130a22144c4f88d7d09a6061c0c7827d050605aa13ec27b04fa134a13dd5d51936389c70985110a2627c46be84d3020e09ecade8da11c0e1adc2168a20abab384c288851313e235f42698187031e03cc13c816aaba7145428995b8aba328b4ae7c489145d57364d384c1134927c62698e130e021be40c3818f04f21b74141816b13e1531e07d94a3a74218ba269ce130df2134ca5187010dba0c4ca638513098213644d254c78a22144c4d384cd1459528e7098511294613042658a36a947384c2888513145a135c51844d39c26144428984d313e235f6a638d7d145a136c5184d7d898a133c51b49f18a22144c322863b2692381c21189e19432286c26289a089a735f47098701032a1be40c3818f0e0e144c2698da1067e05b40b5810704ee56f415782dd1c0e278436f8cb31bea108c24d8a1893c3144ca518a0113e20b9c51844d3832a14443838513062609c418282af294628b44f08a0114620ae42698a2f0c862862a51c5110a26528c51b8a0313c6132415c8a1b0c8628d2a51c4c3097e28244f48a210572190ca5155cb8ce628a2694cd290a3d572624795c7903e1f8262bc5130a2e4b84ad88c57077a388aae1c7250b7e0694addd3e3066556de39193c51a534f5c2f543378a2a1c2c37c83372b6e289a19bc51513761c2c0cc8d29049208f4123891b139e27fc19b927ca7c74f8c3eb55b78bfa145c28a8a0d0a26288cad883911be956ce10f81c49857570c14595c318ae1524631843d0cde56dc9d595b3185630daadbc5150a2617fc3028c4d28c7039420f4c2b8a9256ec1398c31185656dc30394630c5a57164318856ab87315c2a48c17005e10fc1ab87e50fc2218c42995c318c619bca3195b7186233441348c2aab87315c60b802f0a9210fc1ab87e110a65714a3195b72b85571633a95c3850230c2ae0c5150a26034c06d80d9189a30ac30d841eab7b145428995bcab7f183c9a455bd81ca1062addc27f050209a460b8c63185600bc22495638c0e03641ab87df0fd21f943d787792ac556e61a992ecab6f07a46124e298af638a402b55b598824e6460d55b3805e0a1460b55b18a26145cad7c599074556b628885130dae13eaa31c5490a2a145ca798c412732496c60d542189c6020c0cf871705d6092ca109462ab571a9c09982deab530bac17489ea8f27153c43888790f5e1f9c3c98356a89f50f4a2755a79df23efc1d88fbaab4b0bf49a054c7934a531c4d355a38e621a2a346c72b0d19568606c860701f64bee97d8256ab3f152433a81e30af935e60f58d78ab3b151c5e5559b80760712accc25724ba53eaacbc0fd07fe5656409876eab2720643da5591801a0d92ac7d51107f15636337848cab17050494c55898d3612caac3c599074d561631385b10aed560e3378576ab0314dc0ea557f8b4a0ea2abec5e31f7d55ee27d81290a0955e609484baaaef154cabac03906c555c6ab887b4aae7553c0a0887926364a62ab8d31b255155be14e81d6aadb1de4954556b8aa615f2ab4c78d0e85559e40d94c98ef203ea3d6c66129911e3e100812f05b1093e0e2824f0f5a1e3aab2c4a326a1558e431825710860ba4317556190c6334262cc3af18b1557e0d09462aabb0a446bf555b81ba18241ff55598022095a714c243038922063ed888096b32d645ae84c514d9369e43188609b2b14a41ab478984ae1edc3c44d6f8f5e1f1a679c721066533ae1e78c7780e2317e25183a4989314f4323429390e20a4a60ec02f026e4ed2609c73f0edd05f660e82731c520c5c137826918be05f46af8c771ade33cc6ae417d98be09bc60e827504e638a418b817d1872362c1068ce12a92342a0bec17d182631f41068c692a9231b20bec6fb0b521c0c36d8c4902fa036c224802f19d630ca0bec139064208340be8cdf19ae1ad40ed832b15b505f606d8605089200bc09c8327064233cc68181db043e36540be8ab09b2b0c941938aac99e7036c224802f19d704f4aa74c49989236541068d1d2a9233aa62fc26904de09d462f8da71b0a083467b95491a61307660e8c5904d235fc1378da3041a33cc6969549865604e40ed83270642552260ec219183a09a46164c1d84de083c60e8139064e0c846198c212aaf076c10f832b156138a6714854f0a9630e410c8dc49c53555c2a6827518be0864714555784ea372aaaac42901f5554e00e8090aaa312ec2804053806e014aaa7c435253b181494e554d8ce218b2aa5c43f06ad552610f8ab0aa8f4ccc2bd55458cea15f25e8cbd10052009461c4bd197e600b45e855438aa615eaaa0c2430496272a0f9c60f267904e609c8325064e1fdc0f952eba5d60d5aa9fc161012154e6014835725d6015a0f9c1f32a7204e2a9ec7f30f0d54ee3a487f0a72b164c9ca931caa734844666838caa6f07b401487e90eba0162a9ac5370b7554ce18885baaa63191ca97c53d0b751f0e12187c30f4a225aa96c24b04862c3259fc2b7167d54ae2cc92d2aa531b44323552790c618b2a92c4492749548e01c8058aa4302d402b475f8ebe021aa8fc5370aa24b4ca8ec3c506c5546e1e2887caa330c8c193950d8b4a01e41044d798bc615ea6b2c591108d07ce09c8ccd03260c8c37d83250e120c9c19093c324220e1424081d103a6) (q (ReplayFast.packedGroup 6 0x2d664d28007182e30ac9e38c3c964f06ec2a28d64934b1c0437c8b59186226946188b59164e0a2c5bb8e2d1c3a1ae46d54b7796ee1acc35b95f096ef386435a82851b352c9e6188b59000e09ec38587010df2061c0c785fd192a2c9c6338c511c32085410685e30682366c67882df16fe2d7c19582cf2bc52c9e38581990df2061c2898bbf0bc6317410a820d068249f45938b7698cf325428a851318ce178c62e8ddf042a0834ae78da519ea37ec61b81bb06920d4c9768dc3266e355c6e485ff059e15249ca4c678a22319a64ac5130a2e30946978d2307664b8468d4c6789822f1261bcdfb0936382a618cc9516b232840038c170a26145c97083b319192d660038b590432305a5accb59043231425acc28b050a1c0437c86dd16b20eb413d87070a2609fc3428219187a30dc6318c311b861adc3388c4d09362f025acd5b1050a09ec38086f90a221c1c2898def1b260a2c13f86dd1bfe1a146b686b70ce22f1c2608bc093e303743048788800f001cad889f116b2001c13d8df518ce329433784ff18d616440dd8bb50a8a57ac21092e3089632441a58605277d37d64f88b591bea57a4af5d3c325c557a622b92e2abb71134adf52e3877a32126facb5913e2319e1df8c9493e309ec5ac8545000e13fc289851718ce37d464489f12bb63394aee8dbb037616441a5884925c61fb410e83a50746005c29b92f71b6211ac95281d5197916ae2d58576abb70ef45ac49f1877a32244f88dbaabaf1acc3134df598ce0ef41df8dbe98cf01f437c870b0bfa066428881870a2e0e1caed4b59800e01f413d8ca118ce15245ac8dc898cf09ec0038ca11936382c27f8cf51bbe01f42898517074616345ac8dc9005a319c3ef8357086257a2633c1bb18cd2d6627f93c716b1093e10f824e96b3386467a87010df214440c3818f0a260a2c71686d9050a09cc16f8da502da355c16786b716b1377e28a85170aaa154c6ef4c678696211c30486051aae09dc71649f18c1218146a282771b9d002630284310c5d001e4f88c67191209ecaeb8007001200b4af593c71b6e36ecaee8df50842116c6e785470c0a19bc1078ce50b264efa6facc89278e36ec13d86f90e0e37d43418dcf0cde109c50f55eb805a57d49e3802d076e36daaebc9f118ce322413d95d72bd657bc7058605084e57ccafad3c71b9157ce3378547275557c61428da4abdf27c463393c704f657ac2a38c892bde36dc6dd95dd069218141428d8f041e33940dd9395059e09cc6a255ef8c3e065437c81870e0e0ec4142834104fe1a0c13982af111635b2af6c0dd04ad57ae4f88c672bae57a4af58df51bfd36ae1428daaabd70ec49e38df51b9d57a61458e2cabaf57a41db93c32bad5746ae887e0abd327c46338459076e575e1de8db6abab155401b81e5038956f614286daa547145428b8039006e377e6f19399199d0cde0b185110a26116c19b4c89889e56f2633c9f1191a3224633807d04f61be43838a63194a0edc6508ddf0d0619bc22595e108d63242644cc8925460de464252a387623232633c3b1190927c64f895d4976b145428b85550aa6319c9cc8c8893e34a8caeb89f1076a2ed2af3c66f0cea36225dac27b1bfe579c3378bb4abcf1be43838682976b370c6f585110a2a144c1bc8dd308d62ec42608bb4abcb145428b85550aa6330c9cc8dd2a8ff51fc1e455e384e609fc69c55dd8a2a145c2aa855328c732f49cc8db093e34a8caeb827b0df21c1c34194631b6e373c33795e3197a57742aa81b90cde10e42a38349093636ec99b89f10bfe4efaaf1cdcf0cde10e42a383490a2a144c28b93991b62154caee849b1b760d4c97693371a8a27c42ff81bd277f211c9df55dd8a2628baa89d3990719518e1dd92a2971f145428b8cd52732379a4f8c5150a2e0e6c4f88b8ea66f14542899462a547575c13d85150a2637bc70e85472bba1084a8993371b7e4a8c701835325da3544303866f27554a8e6f795d72bba09ec70e951325464cde13d8e1d0a8e1be43838dc31c061a0c33795df0a2a145caf0846b1bb64e641be8ccb180e00dc0f29336abc31454289851717620e445c755138842577c0008005005a00946df8c071b860df47018ddb0c0a11aca8955dd9bde4f0caee55df8a2a145c2aa85532bb3332c9cc8ddaabaf575492f95d72bb257761d88dbeabb703441f655d9876a575e6f783bb1b6d575664683b5192957464298576ab9f144c28b92e0ab871d0440983fd07f614bc1c8835eab5b00ec2ac8362a5331814a519298a693205c3a34e2788324d2400c853925ed388e02192f69c271144adf47498e921f92703c54f26e137d636885110a26116c27d4ddf8a22061c0c7851309fa56b40b34dc388a656f264dc5150a26145c1d283a3003a315e29e841e964f090459349a5850a1b7a27fc5130a2e0eae03c85a507550cde36a84fe84f7144c13d851119361aac27d833718ae56c46fa89a50c863686288851313e20e44ae849f18a22145c4f84c578a2209ec2898c9b0d5613ec19b8c571c45326e13d83371936388c6d08c5798ae370c2258e0708d60de46ef4da19936388c62b93c31b85315e62b83af1be9026e372851e8133026404d873e9937144c28b95b11bea326c51883911429326ead88df504f61b444d2c3370df2144438385170d0626941c889f19422122450949a58a22) (ReplayFast.packedGroup 6 0x2f6e2b783f70132384c5318c6717b6306cae78deb0df21c1c2e18da098cf384c5318bdb08d6306e28885150a26288c2608a2497b7573c28a85130a2e380c6f7846b14460e445064bcb90260ff250cc46b29e10fde2b789a504ea0fdc50c854926e2034c5e580db01b2353a5e5c5150a262efe307841e971f0fa49ab45c385021a2a1fbc09906b615bc1c68cf101e60fdc6dd95db2b7e170c6df43f799e203cc1fb85150a2615bc5ed8cc3179632f42a48b8f08422efc1a992ed1962306c1ab87e510c626946688cd52bb6319a615c00106ad2efe663809908d62e3c2108bcb197a15242b78bdb198631ac5df87df06ae306e01789a4971f2f2c65e8bdb198630ac60d8b8f18cf0eb46654c2b979632f45ed83b119852e3e5e58cbd0a9202641ad856f071a31ac28885130a2e032c1f684fd0bbe04dc4d28a19005e0d5c3f487e10ef2214c2bb8b8f2bb603dc06d8cc697972f6c66180990df21c1c2b78c2b1996298c3418b8f17964f0a615d3c317b6330c04c85150a2630ac2288cc708d6126c5114c2b8df2144438385130ade1a0c5c7950e9797112c5e595e097b702641a38c6b0ade13fc65481bb2b9e306c0038a1917b656c466785450b2230ac9e184570896335466380db08d61814a7183fc985756c466795cf18360ef465e4bdb8ade573c60d800701e6332c2888187031e144cae78c1b02d2050cae64bcb88d6331a5e4c0d90c0e4ecc6684b8f8cde335250cccaf116b22d421f84411b9d22d62148caf084256fc21f8dba87ef0fbc3858195031e1c1c020828104ea0abc078935928f6074209ec2af067e222a04cc0990a9231d49e180990a8e2e3c2a48c750ade269428a851708ae576422b80f30b8502661fb834d116a2e3c6488099084215bc4d28c2b17962f74013813c916b0fdc04c856f134a03cc28a851708ae22d49cc8ddb0b8714440c3818f0a26170a45ac56f134a02641fb80f3030e115c288818f0a26332c2e1c2870c8a05ac6be43f798ea0264210856f134a30ac9b84099a78602642b78bcb071902662b789a517b632b4633834b17962f7463593c318ea22743ef87e90ef20d2c6158bdd004e2f2428885150a0e144c28b8a171436282c50c88b501ee0fdc2368099108e047c0d1839b0b8651fa656c5150a26389a63fc5150a2e344c9cc8cac98eb145428b94629857036c06c8c2b18ce186c63a4bdb884211042148c7e97970e0465f80411796065437c81870e0e0a0413a828718620cfc1578d911a26074438781990df215bc0f4832b0466083c6f193af17b530ae28a851301a6036c20f8c6697972f2c29d85150a2e15bc5c7854718564e641be8cbd0cde32d267ac0f3134932d65c7843d19224c8c4d24c918a2a144c302860718ce4bb463a4c2b997e01045c78cb5186215bc4d2826918ea03643038c9119a221c43d7825718560b3c6734cb58ade26940798cbf171e151c37c8707056a19c43428cf5051a574c633834b0c0a10d43168cb510e133d63878199032a1c1c137820b055e08ca65ac6710ade26940798c6b030e063c6158ce7196a2c9c0b382191bc530ae27f820f041a374c6f183b7185532d66c88187056a1be419f8701031e0b7c9b781e91a252f2e2b78e23197e01045e58c752ba632d46338c31134a4d2c9fe821d04ea2e3c338860504b6097467a8547086a18b46d88871069a1e64011854300c607f42c681f719cd33d63028549005e10cc9d54bcd81b655525e5ce23197e01040ca870704a22f2c15781d69797388c65f934b19e20a045c78547197e181c5e687af10e22f2a65ace2319e931d628a851718e9324613c8d9098ff2e3cadf8c66979b0a3c14e8d4701b209525e4c5150a2e2f349cc8bc898d7154c2aa856f18fe32445c78c6b2bba32d44d24c6b8ade26942a9855519222e3c33787070ade1be43418c7f18d635942258a1e9acb144c5178511146a1304aef4c6b98d60d342a9855519222e3c3378c7f0a4e14bc31688792636154438587010e0e319c30e80db01f600ac6158543041a0864ae785a698d709a46354cf5997e0104ab74cf18ade269265ac66f0a4e14bc9914c958eaa1dc2648c28118d531fe2a98555084232445c795bf18fe319c21295dc992315bc22089a498ff10842a985552b7e319c2118a632bbd31ae2b789a50aaa154c61886750e0e15bc37c868b0a2a144c28b88c118d6036c06c8c6725da31d66a39399196131ae2a9855518621c1c2b786f90d1619d42888a350a2a28a42428513145e149c297851726e257746d084c12bca577c9708a6318562e3c015813d827a2f2a633c5150a2e331c9cc8dd697bb145428b8bfb27322f72618c5150a2e35a49cc8cb49857145428b95b4982f1e2c3a94bc18376087c4424bbfab862ed63a0959097631d743fa4b9f88d62ec25accc2b187926965df827b134a2d645cf82191942298c64285492bb632445da85130a2e4b84646858f06960a1c13a8c7f18ea06f430480dd0f120b3c1068c6a973f2efc5ac8b9f043232825cfc5a9177e145c5ac8513194a4b846468bc104f61be438386830cde09e45cf4bc184f62efc5ac86f90e0e1a146528c7b0ce2144c28b92e1191a086410a8b9f9942329438086f90a26145c63f86db0d6a2e7c1c88bc08af318b4ae28578977f2d6410c89a516b2058438086f90a22144c27e850108b656f25bbc6db0a01)))) (q (q (ReplayFast.packedGroup 6 0x5ace91a8970ad63039422f56af86da013ab56c25d0c3957b630395ecad570c3c0808166ad5322c415c88acad4f0be412c878eab9b049cae682dc96f713b45004b4794e62d1c1748b7aad4b039408456a38dfe1bdc27696a18c8a1b72b4fc70d0e161c1404580c5019a495ca65819b08fe0dc40769410ad3b28e4b4f8a32ad0b5a74b4296832d3f1224513569dad0a5a0c24489ff0482273ab4dc56306ed5a661d8900a898716c42615695ad2a12eab4bc5b127952de638f872116f15a5625c840b0a095a4e2a98d78953713642608a9aad2306a40d1899cad1f167c104568d8356023c06855e583025792b45c0a10226013ab42d68514715a265b68241163d5a1e5bf8a7505d22d22b42ca0704822752b41ca33140609044e85681862218ec9b454cbac76532a427c64b109d59d630896749ecb3d942b1838cacff086c16e8208acfb1bfc38285410c3a103401156538a76594a5aac59d074d2d065b88baf171a2d045aa87210c9a213ab3dc06d00d6066ab3cc489142d569612c95a52cef06241575675ac6e1192afdc3532bf559ce00e8108ace30c1c988566fa962281a0a4c4d9029159b624489fe95a31224568566b8c761872b34c6450db5599eb3287ad069e4c9ab32c353264d598e1648342acc3103c30e565f8a7214f42ee565d860a4c42427c50f28361a54427561b8c8a586a6b7cd6f05dd519e1309466acb70abc156811303a95966202847eacaf05fc1a056558c821a1ab29c53f0bb927c60de89f0aca31d6c3da42fb824e0becb27c25905b959361aa838c909f20a4427564b84de1b6ab24c55b0b15331e386870b02a253740cd414b85aa0ba408e814a8baf175c663564784c20b72b22d027084a402ab21c70d0e164a0c0845641824e5692b1fc2810db558f637f8705080a18f430e563b86a60d3c23d5639822e0acc94b963786a6186c2a1563584ba0abab19c6f70e0a18dc1628686ac630ddc1c6562f89b2147ab16c40f09f958ae202847aac53150cb13c405252d1af631186bc816302c40cd52b789024adc23d5453a836514ca1a5625803a00640585623822e0acab10c3052885587e38f8af8976300e4a7c8bb100ad57aeaf5959aac3b05fc25b561b89f21b72b0cc4f308cd4ade088841c8e87015c3aa8742896712e4259812d26791f7639392b70fb9585eaf19542ac2b4a0c08c561381d6066ab08c74d2c1f490c7a78f45075e3d22b06c6b90d6a46b2b05c6ad109558267788edf076e391ab03c55906cd5816099812b0839580e428878b2b35496608b82b08173496405c559b8ab2566ab00d21d1f160ec48ff488983420bac44455ff897a06d2974d39925d208ba82ed05d1d6e077c732505d83d6077482e55fd89ce06d2afdc407004557deafb8a38abf301340ea55f79466122c50e4f7b87223deaafac6f70e0a1a2aaf9c381090157c6020803f056557be3ad87a0abd71e443f992a4abd30edc1e455e583220342af1d33300ad578627a83ecabbf530c20f55dd8dee1c1434155d787a21d32ae6c26b02cd56fe051822eab7b20fc43485e4ab6b08ac2ee559f982603f2ac8c765010d562e0bf818b01a13e3e901922107623e3a60bc029006e575460b8056aae706ac0b3556f87a24b4aaaac02f089255363039330a9d31ebc12b54e38c0e036412b54d383560342a62c0d917b538a601b87df0fd21f843c5875d10a638a2a49c2430af5494e0c5925293e30d2c4f85299886a4a629cac34927294d561219354a5a31504968526d8cb249b2a46c5472a9952262a595d680a70784029547d8a9655ca6bcc5451af1130e26194c48f8717043e1540b8e4a502aa06c1a528194d3e908934ea8d310f497654638ab636aa667d383199d330e0d38cc298eb131463a545d8a924eda346c3230d1951262aa959ea86f00acac5530d84964c32a1ac09d2891506e090941aa8670694a195287863e4a1a46fc65911bd0b5617482d4a77f0c04a2e53b3834250d29d5c1af28d148ce3969232913b0d1444e4885837622120bcc2bb0c9a05e23eec7270fb94dbe22a94e8a66f0194991c59103ed4bb62a78356a5c7128c1d4526d8a82495c01183710901492e3309488a39b156c2ae8710a36f06b4a694e1d89de387214bc64d052d389e0fd95aa9c4701bc035927c8797147ca4683ca9c3b100c6f546c18e4616c436094909beb0074066815d012137ae09484b69bbf1c1437f861d2701370e0c4818102d136ae2ca8542808f011c0cd4da5858a074a6d0c555038936461a7856b25a922e645c85429acb06840d2890a9a9f12244d184c5144533c60d48a3499ab33541dc83af239933568dd83b3236d333e9258a349997169403c84f10751331e2e985429987090c04a949b278932fe393926c997b025c2df83ca836b06d4a494cb580ee12ac1d44cb18dee1bfc36c4cad8e521a0a654c51328f9324632186888bdb16fcadb411b8236062c2f64c75823e319e0d1814c98370684a1b4bdb8c0e09521fbc3f71c26306c5ed8a631c052f6e60d809917b60fdc635856f08d614540c3818f14c6497c4d2816913463144015808318ce0e1c6034c6780720d945d88054983702645ed83f70a2214540c3818f0a2612f460d846b24be05a454984d9099a2eba549c5110a2a144c54984c11529306e25e8bdb07ee384c0c3818f0ade313400380f302d2050c28885132b99) (q (ReplayFast.packedGroup 6 0x177405180d1033a21bc5195627943a331e2428a2691e7165418c94ab27721c14b2495e507be589cb9b96ed2e6a5a8c47983d52e5123cea558319277257941ef96272e6e5924b7697352d460c44ac58cc72d221bfc10796f70b521c3437b8705014656fcb6c8233249e1b7400b939b09024f1cac3969d048e5b744798a06adbb091c0f585751c723944755814114ed5a8eb2485950b520c4437f86f70e0a3a1487581e5207e159492785dd09025b64b4e86dd097a58f2663c1ab198e05b2b13d3b92b160f7caf28595062252ac13f8d4f2ae6589ab1ec5bd2e460c4cb48886f14064f6639193d90bd145fe1728b4e86330c449dc86ff0dee0c64576c6db0c8a1904b2496ed2dba4f0c8bf859f04350c6657685952dfa5924b7683190c8a5b64b1e431995da4ee4af296fd2c9252acb9b86ff041e562cb7b83df0b2a0c4437b85bd0e0a1b7425e973907aa45fc24093c32d465a14b958318ae731bfc37b83110dba12f457693b92bca5bf4b2496ed2e6a52ac107958b2dee0f7c2de87052b7e493c1c6848127865a8cb9757358e0a5cd2b9bc70511162264b9ad6350562159499d4cc7aae65aac6634aed862252ac9dc87052c7e0a0413f8d4f0b52165425e958b2bca0f7cab99627195a15bcb488aecac4f09a414086ff0e0a592416596ed056615942ee854303921874b13838d2e67112c9e15731938226d412089aeae5f0c64b96c9c3091226ea437c86f134556f612c938495db16f44e089bf109f1c8cade851e86332b545798af515be2b145768aef06321c74427572b997e26d2b82d70515ad5ca62409684ab6b1594ada57279d0a43ac0f2903e9c63391c0f18e30ac971bfc37b82752c9558fe37f86f704f258fa1eac56307aa1772b92c86f27dd5c8eb788ccf197e286ab90c66f2a9921be437961a9827304c954571fa73a561ab56c2911361594e2a79652ad3f06c4183933eaca7050494c53b987d25ab4a5596c70c824ee410695bf2ca60f9cb4f9684982f087c60b571d95662b3c1208ae6abdf57bc02b56ad87d25ab2b7dcfe11fde10c47f356ad8e0a52ac188808b2d8e191432093c32d5a4ee4106828104ea56fc15696532df62d54445971ba1c243b41d790e4ae33036c2199370a7731bdc18886ff2d5a1b7cb6386412c9219149e1808f27715ab6b6386412c9219149e1859504265ab4adf917ead5b1904b24863b0aca5bb46d5569b80525532b1ed3c322ff0e341ef917eac5b1bfc382856503ae5c5cb569326ac4f1bfc38285db264e5a6c30e963d2c594ee62b283e72dda4e6c7b280c5019a075cb8b93b92cce589c27e57178aca0752b8ac0292661305e0f28c16ae275c4c2248433234d5c4e8c9843523155c4630286071d413966b888e551cb210c47305711ae2211242198ee8ae233b5c21a8ecead6b13b4b5a570f801a4dc2b86d10d08823eeab85c44f2d495c26302862eae0f08f44e55705958e0b9452757038dfe1bdc36d863b2701557e172955eae031c8c69456ff8c8232b2b7ec6f70e0a5952915d22b2406109c8fa522b884a10f491556bd805e11249985045807200dc82248dd8c365af246bc8dd11b6235c15c8cbeadd70b9446d5691add65a42b7dc6ff0dee1b6c31d85d6aca70f7cb2953e38e4a4f8c9f8555f823a557ab7cc64509f95bde17e82deade35bc45035691ad22280a9dcc70d0e164a5c08b93b8adeb1c3438596f3a9861062b54d6a91181408e8118431200d59ae322845e9a9f1bfc37b827905021b725a0c6ff0e0a59aa4d1c725066523ce2e885bd11e65a7438e85e510da21045018489134523ce18885db0ba21bfc37b85bd06321c84b4e8ccf0bca21b44328841168212f436e84b90c8a5b646a788f2968316f428f8a1b2d462d04286864b109627cc34a8a2cade35bc4501561b8e4a17a2189c3130dfe1bdcb0d53d7a7ae179ab78c48b13f95bbe43793eea7074e0cb3cd67914355bb61a7834d07195baeb4881a1134d299eb7582e705d6299ab75cb5d05ca2a92b74c0ef08c95b9e0fd82ff824e0bfc16f489189962242b72c31103f609849c256e3834226aab70c0e50c395b7e402883aadbb0c4437f86f72db71b6cb6cc63b264d4bd6a4892f5284d5b5ea4b8500ad2b04b4b4a4b6196c20b9c1758a6a96c32aac1728b60adab102428256d3862a4b22b67c92b12e55ace2ce83d1074547eeb67824b2d6547a627686d89ec33d848f491fb077e0eec8f6547989d64f7a448c71b05ce506c44886be801f003c1b24961a8f220e2496c10702dd24ae495892d05d22582b68c5b10d7d5b3627986dca2ff158c2ee48e7a2fa46141d7917e914b2294469823f11cd24ae17382eb125554b6a9696cd16d55a8637f86f709e65a82b67d6b3047e2cc2b66c23f16395b2e4b4897f0482254ab64c5950b7558be17c82de934758bc4d14b7396e625cab63c6ff0dee086410a86daad8b21dc35d40b98172147ab61c23f17015b0637f968127015afe1b4924a9f43087c7d056bd81de1072b5dc4e90db15ae61218a56ad6f1bfc38282f92cef0964b3b82dcad672dfc1218b14ac0f00ecb0352358e320f2a5b9c95f0482264a591cb23246a2552591cb23048608fc5b94b23961e092c591523592d609044c34b51ad662d445be823f165d2d4691a8b50ad675acc4c85541ad6e550448a8241121d5ade5028921047e274ab5ac41f08c9) (ReplayFast.packedGroup 6 0x204c40e579baa225e52bccc8210fe13196287850d18c95e5e410848eaf2b142c28680db07f55e4e22993c2af230394011578f80720d82bc6c60904a95e2e397833caa6f00dca9b57898d6a152c2d947a7813a1e9a3eec1a90fb95e1e19286570e215e162da8542aaff01e4abf57838cba1202bc0c1d705421c42bbfc0ab03ad5df63a69775074d5dee8959119076e3caabbcc6170c261c42bbbc6590e22185c2415775814e49f2bb9c56103ad5dc6306860b0e212f6e30380dd17b6564c1fe42e18d3a0b82264c69109921aeabb7c101272d4f4604e93d0aedb194c3288542aed71cd41649376aed30b8c98857678496268abb2c58725a95d8e31f8cac8db31ca436c57618aea1c7404a92c50f4a4a1abafc63319595d7622893c2882b1954240405d882a12ea02dc05d0002016abadc54f1086181ca5156cba25a10dc886552daa5a5b2a07fc5bf01fd5d662b38710aeaf1ccc292575580464e5c0208234aea72b644a4824b15f15d460d29724977f119c5df846086630694198574f8b8217a43d282288f4f1724a2387a704515d363078416ad475a8c883912d08923f0aba5d123221210cc7e25121a20e44842198fc2ae93060c0c5808f2d565372ba2c5a107455cfe27c86e0ae6f1bfc37985fcae6b161496a572380fa086ab85c6f30dfa1a0ab7ec64128070c4437047a7901e1e9a196c3f704f503fe3929403065903e607f800501f15bd629b85970d02162ab0bc0390bc615140f596169a531c8c0d18d28addb0e442df87170b62132c34885e510da1f4440784a102ee0f22b40ca3f149e0904521566781b603648a8565985ce2902b25d57b2ae61412b21c143028e3ee2b1ac3032621533603c950d299a008a5a1c2b713c529be5378b4305d22da25a3ca4315b60ba45604aa985ce2aa2533ca67168d58b6391871916fd58ae8848f2d0762446aaa5c0272a95014e0138052aa9f152caa7547d805651f2a4fc243293d08061009722abf30584b8555b58cb259625bcc71d16f155be34b9680a8ff196cb1a54678d4e519aa34c6592c5550562e49414a8b700a4a3452598cc249629d4c56b2bf14d3e2ce956e91bf044446f527b869e49ea7b2c50f28fd1e260de8788919f036c3bb48cd863e516a189d6ed1ec90a8e18986ff0dee0a8c18886db113319149e14319857a287a189c2a30632233cb7e969f0e0a0fa406583df2c960c4410d859f2b6a1d34156888b2c1d0a8e1f38319054619149e186d10b72233cb7e969f0e0a0c4c0658275041e0ab49dd888b09661866afb96f1048e5cc2259d0e921c20eec78f43138dee0f9c18c82a30c8a1b4431d85b9119e5bf4188805f2d3e1bfc385934f0aca5c5c6d585db2cce0d4444c84b30c32032c145816f2d2222a418982472d390c4e1f385b90b5216f4437969c85471bfc37b83110dba12f42dc8319119e5bf4b2485a92d3e16f43828219041e0f9c063838105464eec466831311165cdc156818904e655ccb4896852e865d1451a431386321bfc37b83110dba086410780c7070223342dc82a327760e1c1f388cf2dfa5924b4f86ab2d0a0c4a466c70508f61204ba494ca862743bc87590e11e3e151c337843d005a4ea2151c31900be0e0406780c70dee0f9c10786ff06221b742dc88cf2dfa5a7c385934f24965d2cb9f973505460a34b168313271e5bd4466562dac86113c466c8cd2c595cd6b9a88cd919a5a7412388b0ae97086438288992e6e58b4a679749831201ecba3c4a32d655cfe37f86f706221b742dc88cf2dfa59242d4969f2e7d5d169ec969cae8719cc33a9130ae8311dc20f48cf919e16e4b1f48cf919e58fab86d70d087a10fc7e4572f9f8e44bc86d8bc9226523ee47d88ff07e223d2b44c59d074558f6b448baa9a9f19bcb6e48d1859e5682467d4ab07be0c6410785950dfe1c2c37b88cf0ab659242ee82c5269e56fa467d63d06320f9c38296ff05960e04925968506321c14b7f82cb1a9e0a041c0924b2c7a09e437f8269041e0b6c13f821900be0f9c2d4870d0e16176405195bf251a033c0cd969d119e0c4c09294c12de2008c12388cc919f5a7425e85bd2d22233c1238a03109e15d450348cf897a16f4454962d094e5cba466c8d1119a1224467563d87be0c6410782810b2a1bfc38586f70e0a58f49a782cb2b7e32b42ad85dcac7b353c2d482b5058a58f2b9fc7052dfe58f625e83e706320e04925963d2d394ac69589391087e10948145627ac4e2e92b9ed129225a435c5e48fc2ae770104b8b5739831212dab95c077096204d2b94c4351ec55c8e097962eadbb153c017844927534ea431856a3ad463f242218fbaad47111c222910c963b08e41238b1ca73b0c449b4431987d20c6255fc2bd14690ae615c8abe896712ccac3801d267a4e7218cc3e706314ee613482b295db028c068431986224ee437f86f706322bb2479c56503a50c6618c831129564ee437f86f70b7a1c142d4859511e6190436e84bd2d46562c1ef96fd056a5bfc2b7855b0bba028c068968d033a5ca4b6e86ff0dee1b7425e824714665c8c3ee572983f658bab91c9a92def0b944fa56a38dfe1bdc18888f30c821b7425e85950b5252ac9dc85bd0e0a5bfc2b7855b2d460f7c2ee80a301a20674b6eca03109e2812b51c70511e65bfc2ad96fd056a1bfc37b83110c821b7425e85950b524ee42de8cbf07be))) (q (ReplayFast.packedGroup 6 0x1bdc46084bd0dba539c9938a1f0c1a12fc51757fbac7e26acb37851905c60c3426a8a06ac7f068cb3785d114721c8c37f86f70b7a230426c93d90a3e16a442287db2c7e281c9f782e326be225436d8611264d58fe2e88a3903461364b3785bd27b216a4185963f2f1559be2e88a391962174451c89c3048e59babdfc1f103f64bd44fb4cb1af7e248a26aca350ba228e42de8cf127ce5c9451a85a90ba228e42d88a3d0dfe1bdc25e88c119621b7ca738315143e13544d557f9835a0c24a208a392f7f09244e1578d88ce4b8c23255018c0a036ca805761947a138c4d5447988f20ddaacbd077219a0b3c86f4e2785f2389a060c5292b2d02ee05d8175018159e60c482dc91c3025c470564389820e4493f545f8cb60974159527f8a3e51942505271875e49c23cac3030f2a287c91ac735197b0b2419e4795a46a2684181976114421cbc3ca8a1d2622286c26c871f2882061c0c189b928be24640cf8321116e147c41f876924fe27342448cbd142d49fe91a89a128be24640cf823b012a020c05e4cbd8b7217449d7927d03fe5cd4bdf4795aec228843978303137248d44d0945f1232067c38e857504924c4450d8cbd067a0d0415a818309b217b428f8a0b107a49fc3ca81bf03dd32f6a2f8919137215d438e89cd258a59e4b21886d0cc2045c925880f26520d6c65e8a0aaec30c0cbb0931114355d864dc945f123248d44d0978d139a08ecbb0578da8be246491a89a12852503c4f6576f8e720cf2bb0c0952939591e3509646adf70c2cbc5545fadf6517c50e56fb937252c44e6973b143e15d411e96fb2c6a286ab7dd4b1139a1704a558a212df648d469489a0ae7706c4a6856d18e2e5b42b89c2c306755bee91a84e3134157362a49538a46b48d4bb58a1ea7af4f5c9e2523586124c440d683092882287491a8919296227342e0833b25fe1bcc0478a1b0a124c1c5108715137215d416195cd13ba27b432688e310ca4b1291aca1b035a0c24a208a1d260e28848db833b0dea1bdcb7d92350586277291ac1a70912285c14788b72e26024c0c581912ede02bc240816b14160d6c25e85bf24695c4e93e823503fa493ca6556fb835a0c24a208a1d139a090c2e08a1b260e28844dc857509ae56dab22d2d72869590e48c89dd13725d844e656158c821a22163c2c72c27195c345559bae265beaab4c0dd2f195486382973b056153962cc83a89c3358540cd4def8a9a15242a792309b97109421e8f829b8b36b42dd4db3857a28126d6c5370b15362e29f85ba9abf0c3c10d4d41a52e493a685d24b27524962670c3270e6e17443884c81864a043cb098c398cae0aba5f9c25b05552f46a2c816695ff4e042fe41c5aad2071252ac1b9006e53923c6ca550f1a05f46a08c391a162bfc6f78ce106460c9c10a8d8b059e2aba52ac78d02fa350461c8d0b15fe37bc6708a551b8a04e438183230df60c9c0ed8d5f042a362c14082cf1b961b6c35a8b088f1b2bfc52a8d0b027201f410d878d03b609e46af478d95fe338452a8dc51a1637bc99b87a10eb601f409c878d17e62f4401b95208f1b2bfc6708a551b8a342c6f793370f361e3409c959b070236b257fc327064654346d98a551b8a08341db8c3894ab38641718d0b030a06341938321041e08646708def187229546a082731902059c0a08a57065609a46af4a5598720b8c09c8323030a06341928327059e2bfc1488d5f04fe32040b3814114a957662aa857a9c33085c6c54def8272087c6704ddbac8a10fc21491f49b7f069448f4d9ba6761b6a6a8c1c1207d348eb218ef9028a3c820e3c5550522078c2be88510f161ebc0e3800d04a931460dd80650e7d301e6038dbf1a4637bcae78c512b620ef470c4d23980e36fc69183b118a1348e6038dbf04320ebc70c4c07830e063c1c289a519ea35446288169180e3864ad88def09a6050410b8d9a980f0e146a88c51070e301c4d2802704f60de46ed8d232a0b02d4b0b4d51870a26941c38c072786108438586f90a22145c6a883ed043217f26a8c0271aa25764059950500a95fde288851701960fb2aecc5150a2e00dc01c95d89c0711aca7c4d5181b603646a895d31c055fd606d84352fe718141ff57f18e7217f2bf7c129035e13ac0b557ed8caa11eabf5c6350a855fa619385d90e215f9e0d5808f02d95f9630784510c8d5f8e2749290afc309d416e57df8d465ec425c57dd8e820d7abedd29b11ba4a5abecc1b106755f5eaca80fcafab1a8c2a1839f09715f4e16193128c1b18343078deaafa304cc35382dcaf9f38242198dc6910319549944677910219dabd8c3512f615f36bb8860f0c16064c23f57cb88823262be4c43d0872109c6de84a31b715f1e098812d00450e862019469297611f437e865d0312495c2a183a10975508ea11832ea82704cca0957c5abf237a2351c69f0d46150abe1d51106c14f3e2a793ceaf8301dc1d457bfaf761c42bdec5b11b8d5eee2ae86590a855ee63118b9caf6f01c404857b584d23582bd9c4391b795e6663297992b195e76bce97a2af6316642a157af8a1e142c034859307395eb6287850b0a1a14245d7836917215eae6a1826b1ac15ea600c8108af4f3824afc8c9eab1b1434284958caf4b113c9a85565889e55929e7c43106ae4f3cbd1c50b0a1a18141fc57a1884e0fe2bcfc50d0a1210a424797952f3b) (q (ReplayFast.packedGroup 6 0x1cfc3b090d5266e53ec0698087043a0b3409b81d5009201140cd84ab0269176605a80250bb10cd61de807f077e454c1db914f21a24efc1c5837f1d36453401280b500720cd4845894120a217660ee95ef0bb125061de807f076e453c1df915321a24efc1c58e9b016a0cd40c181810ac2250400b93bd03aa49f49ea87052c920b141574941877a01fc1db914f077e454c86893bf07163a6c05a83350b5201f44a0896b850a086a4a0c07f077a0edc8a783bf22a643449df838b1d3602d419a908b00ca06ec1bf914d068e00e401285231f9e01543a987570f321cfc3b0933701a6599c043821d094633c497181370fee140427e853d24965ad219ac37f229a0e2c74d81810b52169403c874d1fa24b8c1ee83df22a211f42358987128216c412381dd03ce26244b59051226e1cbc19a8561259a1b6a9dfc07f077a43440c183b7229e455462f9051277e0fa41ee874d27aa4e6c9d4806107194efe03f83bd21a2455462f90510bc60efc8a983b7277e453a62fc07f077a178c2a283bf22a60edc8a781df0aaa15ec42887990e8217648458079194e317c8a653bfa7364efc0678060a77f4e6c8aa90d11d360e349de80b503d6329c1e793992752251c94b974727d5317e95295ad08d60f1462f9150a6bf078402c530b850244da678c44d19e149368a6916fa27243428b4c3a91b56560289cc0252a0943561db83bd00fe453c00b807903aa422c10e93369fa3168425483a89b5755fc9e983a490935e5c3f8462780ea0f4c1d245ab89525d12299c1d70fee011493e407f870a14cc03f83bf0b563f647eb85450c4e3f540098a631fb9189e03f83bf2e663f5a2d5c3850a660efc92f93c722ea45c42a580132f2645a2009c46b0aa60d1c33784270c0a45bc009800d06ca1fc43a087ed10c6214442485ab0c4d14ce03f83bf06f23f449e3915e80ff01fc299838506f24582299c3bf278601fc2998421005615141bc930b277d14ce299844b1b5514ce1bc915c80ff4f0c210802b00fe112c86a9139249a0e1c2998ea0a49b036c8b7c6050aa6152c235866f07fa2054409885310e2561289cd139002a0e141c38ea4a2730e148b550d5a78601fc2258457084245bc00a83871d5101fe9e183bf21aa45d4228935f00fe45a286ac3bf26be187c1df802b01e616a403e838522e254240f6913904f21b848a2816f02821ad44d64533aa0a435200ac0db069600ac00a407f81b60d2c210802b06f24efc00ac03908d64934299852f06ca1fd43bc875d002a03dc03f8054a77f457c22b9162a49b036c015803908d60ff4926881aa71b0d2c01c846b002a206c1fe535f870e3a8a964c03908d64b229aad5672fe54c2e3379500a5935f0c1fd524d8ef21d7407b808300a936ae1bc915e99e3183c658c4a30839319e323828c9123067c04193548d7f0b949f8414d823a0ba40a6449f834613149809465093d193e327894b04962b6a327c247049225ca2ecc21f266d13562fb85ba87d7128c9b7417588b259ca08dc3eb09aa05d451c811b260a176226ac175196228e21f5c31102350b5e28a944a82eb046c39585b9275e0b5c2b0817485af046c18889c3271a4a4c1f5892282eb046c18882d7138605d4460854307d207fc491927d07d709140c19441140d0b5e4e1811b0e5605d4193869707d2248c1228a07061651049b481872ee1046e26a8a070236248c12289c28237193c4d58a3d07d628d426b84d5140e1afc67887190a3e20e43e081ab02ea028c93e81f1064e2304a0481fd011e5a344fb869305ae046c0908a2f0a265aaca3746bf82ea0b9ca0489f68c9f28f41f58a3502ea028cbdf927c89ab1354a58892289ab28f41f58a350e3250a44fb84d5107220ec3e0877b10ee5fe44d584db05d20474a1386bf18ce07c42d4807d0606086a26ac3eb146a1354bfc89aa89ab524451e44bf8c2a099a1f5c3eb124612fc1f28a38897f092c26a43eb87d628e425f93110bb3224450344bf85c605d4051927d03e250244fb830f147a26acbb09427249a5b420bac175146a12fc26ad635140d12fe25f82e30ba228e42ed8a130b7a1c9426a89230496069404b88e1066220b43ec880f2bd1135626a82a31479135625f82e30ba228e42de85b11386091cb92830f2dc512fe2e88a390b7a12fc50384d5147a17644d582eb0c9e5014448c247138520b612597248c9f174451c84d50c1b16c451e45d98bb6284c2e88a3902ea28d425f8a0709aa28f437f85bd2dce27dc2d882e70bb2092c491808f2756224451745d9a6165c9451781a509d604a4bf3892289ab05d451a86ff0dee230426a84f72db21b7226ac6ff0dee2304b6d85d1147212fc50389ab0bb223046d584d52dca4d7a26ac5a9135616f4a02824b0546248a25fc175262228d20bac175147a135426b84be89ab59bc28c82e309aa0c0c50344bfacde174451c87230dee16f425f93d90a3e16a441f88450ed21f6c327860d140d193e0ba8a3d2cde174451c86ff27de4ecc17389ab2dce27da306c175147a59bc2ed8a130dee46dc97f89ab12465efcb91864e897f068c0d489ab2746281a0bad66f0ba228e42de97fb097e05d42d493d9034e06a44919305140d05d6b1f89ab097e5fec2e88a390bb6284c39186f70b7a4b245178175277e27da0bac3910d2a0484a0d927f105a05d440683c8897f5fecb1f89ab0dfe) (ReplayFast.packedGroup 6 0x12f405788a72ed60c1445988bf118216fc98888bd115209242ba95b69197069c9ec410d9162241c465889f015e043404b88b2821b02bc3e29429113e067c25e810d118622b4457869305d204741819635301e0b0c19e88bd117e1bd44b093c4821b02bc3e29429021a047445747c58a1e22ca086c10d108a230cb1a94911179043618e828f2852067c2a0801b0a7e14ec1a783530f8a1e04085810d03ae230c45788b9284e120c0f893598e0a08c2465c8b10e5e0c2cb7d83410306232c94982c326b1232e4589671119524260d683052e25241e45898212cad240e48189070e462422481c71d0e3e240a99fc34d06a6041c230430d835a0c3499f582186124c44b1088caacaf22c400f80912cad60661a683530c86117abc0c6f30681595ec0c80af2cae16e4185931107d956261a883532b11595e6c583030e721744a1483270a82006c29f853b28825dbc0bf8183030e520c94986a92f010bde39782f72cae4d027c4cf891dde02d4896480783f6086a04dc803100e202441f809b0791132631184c8b03713acc0d48cb87da02be2ed834f06a202bc1ec48a3831206040b548a19142091411c88a29143228411f88cab03f1954b1d581d82fe1492c0dc129290560661a683511ec14e8e32a92b6a46f02bc91b5239a4724e8ac0bc25918716056091810102d5604e0d6830502d560462d893d8b01f0c0c161976eb01b0af4504580b8d9e1b2438856d7adae1412c04d7790839387e70f83bd18a5601e26084d909a22a226fbc3bd076237dac02c4db03464f2ac01c4a50d51600626b84d115d55ffe5589415159932f639a830319795ff62ca85970e210f2e04e85c9079502c6b3d80b0aff726bc121890cac730dbc3309638adcb5b94124824712295fe631d9530afe7264c1228b7eaf872b4c560941b159925a61238968af7f4c9c2a1859b24f95e86187816eaf2f122c4dc56e7adce2702ba9c6c30d92119aba3c6cb0d9e119aba0c7290d155a1e2ca859b27d52d7eb438aa914d20bac5af4aa985ca2aa2b91d48116aa5c8a103c2070baa4faab96c1830dee49f2b91c74d04615b9e490824514095b9648689b504962702a66d50d05f25332b71c60f083901ce03980750b4d18ce3198542858f1cd41634b7daea62df4124824712e12df64c8824516f92dae4bf8b6b15cd5b6eb6d8ff1087a3ffab6dc43f08824702b5ad4810e992dae1228b6aacdf09241258aceaccf09e410d563fae5a26fab14cab704862522b11c11108fd464e8c58427232557be8068439200d56b621f843d2069563e2b3865506ed56161438688ab03087c2c88da1001607da58ec4a30a012c3658e8b0d047a2daa4a9c953047608e44b44953961a09144a955678a0a1404aacc4a308c952fea5f8504aa4b5a5428055058a9e549219ac53d066953ee10793eaa91b0d3c1b79628a8df493ca32c25b2535512e182932c814b029404f83a6a80b56bc03d53bf869e0dbc088847f0826150a9afc08d2ce54c2e181976ea4f308749d4524d8276035c07e49fd8f2a27f2467c429119d45be167955903f145469d4924f27a64a6c9cc514f8da216ea86ac0a30469127e08f849e9a83068c262851e838f181c0e3487f90fe03e24a0c6612c451fce25188dc866b07fc96342cd806e4d7a03fc07f077a250474d8381229a0b348aa833522a20edc8a787f300f2151400991590b5201f462fc28704351fce03f83bd12823a6c1c0914d059a45542a9833522a211ac1db914f0fe60e9c1e2835f21a21d04428807f077a250474d82cd22aa15141c0914d066a454400991590bc6550c0f4930a8fe701fc1de89411d360b348aa85450702453419a9151002645642358553076e453c29b85a52116435424c8c5f20a24ff410e93370f421fcc40c8365001a0fec2148d40a1ab0edc1de807f229e16942ce853712823a6c31390d518be414286ad27d27f9317e1de807f059a317c8aa4335877a01fc166915512823a6c1c0914d0aa60cd43c68d45077e454c1db914f0946189ca618cf122b219bc86a8077196a0e9429e83c5083a107c210846906be1fc44108492a1ab01fc1de83b7229e0efc8a98d450f1a0cd425189411d364d8c86a83a307be018289bc871291943561de807f0f1a0cd44a08e9b1a8a0edc8a783bf22a6128c31394c307020b348aa85370a7a107c925934b20a2317e62f90d092830b3419a83bd00fe1e346a283bf22a60edc8a7805112824544251862729860e341e783a5074601dc29e9741033525061de807f059a4554926807f077a25048ac834b07de00941669155076e453c65383cf2116261c0dd806520a2079401b90d50e7e599c6a050d58ea601626a0c28b1f9d25061a583ef077a01fc16691550a8a0edc8a786051282453465383cf211619bc4c390510aaa07945939278930f35049cc4941877a01fc166916f22a91766ac794f8859b0ef403f83bf22a60edc8a7838b06fe3a6c8a68039059a169403c874d2afe4b8c1e2849922a211ac1b087f1102e176403f83bd07163a6c1bf914d076e453c1df9153059a169403c92e322a200547e7828b22b100562148014859b01fc1de908b059a43422ecc6052f410b3603f83bd06fe45341c58e9b0072009405a805500fe0ef41c58e9b06fe453401c85d920a2158405a806503760d1c01283350f1a35141df9153076e453c3a987570f32))))) (q (q (q (ReplayFast.packedGroup 6 0x6c01080af021a606490a81090e660f6c292817f290622ec45b829b11650436057801b069a0d4c45e810d1182121cb3588b6821b006c0da88b11186229c1f283e7117e508444f40af803602bc99f88b7090e2302057c01b29b223e200fc01b0de260bcc0c83f08037007c197801b305e0a5c3be83f1117e02bc1ef88b306a2043445888ab115208f404798212956229c171930311850d4600d88bf097a06a4980883b0ef60a5c03e835106a6023c4538c1b115e504c45d811f078d02be45f807d097a227c66183ed015e22aa3bec32f1179007e197801b305e007c45e83f18912230200fc01b305e0cbc90a8297003e0d341a78589071a032c9038090865f0f9414b801f065e13d43e2432f803660bc14b801f07ce02440b0981b27d20f6c45b8d8b069a0d4c6ed88ed053624042d888fe85370d441a983f107223db421f901880370a5c2a0834d06a6607c197813702c2006c27a93e907ca191c95888e91191006e1a7835308fa06043d6963b0dea607c14b832f0e0a0d440c886fd031212ec0b2829b069e0d441ec808f07da5104458808f069e0d441ec801b069a14ec3be81d7059608d4450971a8efb22c4047816102ca12f42d482130b7252949ea84fb26da187c3be88a503521c9c28f88391076202443b88d9115a23523beccbf11ae234c47e945311d50cbe406963b0dfa0d441a9834f08fa062425d86f5052e202c28084fd065e4cbc1099668865f607c405801f052e02441f48903101a58ec37a92ff2d2222c41a7835308fa06043d6829b00fa12f43be87d9065e20f428f883b114e22bc3bd8c1a907b5bac463477d90821df428f88c71836236a406c297003e02441f3963b0dfa0d441a9834f08fa062425d83110a01202e14b801f0f8b0f9c0484649a32610f421291a688db1824c13430585d61f7214bc5410a7e14ec182829708da122445c446d91821f143248305097a0d341a992070c86119413f82730d1215bc453883d0b1222a445f880d1186202c175846c90170434455880b0b9208f4694480d8f8a1924394880d115e11b419e9712907b0a5cc174829848e32fa406c7290c7e4e1434e820f0db50a5e1a7963b0e0a0d441a9847d03220f64c0f864903021bf40c484bb0f8a0c1428c88c1117622cc38f94b7114e068c14b811f04a2590c16e8695115d1f1618287c511ee22da3e2c305303e1bc628c85410a7e14ec90a88b88c930d341a98287050a4db495888b6860b0c1445e86f10a8214fc29d8649303e22e2324c4f30de20d4c1a6880d08ca09fc3e293130a7e0d3c1a88648901b190c14087c526261bc4279853f069a0d3c1a883530c9360bc3d696a90c92583a3e2c34d06a60a1c14284648de313cc29f88290c930f942dd4305917a0c14324981f305d192646085410a7e14ec1a7835106a622e4b1d847d107a0f9432486fd0e0a06240c8831d117e0f9c25d83d90e3a227c45d88b30f8a0e4404b85bf27ee20343788691305a230a47cd2072429236635d86930d22236247ac725048217aa477c7230b7e23d2414c34d069e0d4c41488f91eda0edc4778f6290530d3c1a988fb10520ec47c0846b1ee123be2358f5e91db23bc2d888ec9edb0d341a7835106a6472a47cc3bd075e23e247dc34d069e0d4c8fa846b23c90c161f2830491f30d3c1a883531eda11ac7ba430587ce0f6c1a88353113e22cc47c88b711f64fa418288a71176020c1f883911ee923ee45b8021117e11a41a683531186362c47d85b10212376a47cc8bf06a213d427984e7114e230c6c588bb010616c47bd48f5909a21046a048f18b7e213a474cd8b069e58ec382835106a611f40c883d903121bf425d981f0a8223c447488f511f2191c1c896ed0b6219bc91048f789162302464c8f709ea2322c17c5410a7e14ec45c5215916e121445e5207820e190c9b64f658b824f6247dd81b07ca0f6c6c588fb11760d341a9839111d223b41f885b11f020ec48fa48fb869a0d441a988290b6223ec7ba83bd23cd20a61a7835106a64854235920688db11b47b28828b047372c7b184271ed557ae214843f2371472e8f3846b23c53d961d8834d069e0d4c8dc846b236920a61a783531eaa11ac7ab480b915622cc1ef889f07ba22fc24ec083198511b61a7835106a6470c23591ca878f150429f853b11720e4423688ab021a1c9c28f927f10721ba44048827078e11ac24e446d87220c7ca1a85c9013a202c7b2882908da127214bc4bd026e0a5a456c8ef286a2402441c391110520f61a783530f5a22b214dc2b530450a5e1a7835308fa06441a8963b0e0a0f640c486fd0976042c324981f0f5a11a445d88ad118222cc45388bd0346047c38f83910a3e590c41e88390dd21eec4048297053650d41e382bb2bd560b61a7835308fa06441a8963b0e0a0f640c486fd0976042cc0f87ad116e22ec45688c111660c7424588bd07ca4fa41f388bf114e227c2df811f0722067c04b8f64b057063c38858298cae0ab2c13c0dd24bb0b3c12b925d2639609609382d8880314342858400b0470cfcb5458218e6a4bfab89c2e5116159e615193eaacaf1cd419e565584b20ab415586fd2cf156de9508356ab131bf43798686a84f1ca4b2a53c58dfa1b6a91cc4c128a5241e32286e0860b13a4ac4410d821a52c4458410d9162241c086830492c30bd491c4305860a58844534305913e) (q (ReplayFast.packedGroup 6 0x31760cc818704320342498c931070e2ffa498c27b0e1e269467a94cf126231741bc8dd29263014425e8199030e063c10c8d1b188e03440b480b5028624c262ec27b1bf6151462e54cf83d6346a387c70b0df2533c38785fc98bb00e413d8c6b2e911c3ea67870f0a2e144c62e83a3097a061c0c78d1b2eaa36dc1f4838717fe08646238007016a03cc0a1816912155d5638785170a2631741d197138776086462354cf8e1e145c2898c5d07460e1464d85f71bf51c3e38783ad07661c2c37c8dc9070a17f2387c3ad076a177c2fb97130e1e0e1c612c21918791c3e10c827b18d61c3c38587010df21c1c6128b5917aa0de40f5856d1882533c01c8c630a8e5d262bd973590b21d6ca0889a4ae2717dc13d83b518ba12f42888187031e144c10c8c2516b20e1c1bc854317aa31040f589a519ea4f0c01381692a1235f431c8c6298bb14dc29e92dd18b9545601c9514a5ef18143038dbb2ba6351262ec6f90942317464d8dfb075a372264dc3b9076636da62ec53d070a2bfa549ca9318ba0ed46fd4a93877e0ecc62344a18a6e144c28b8c9b25c20e94b89801727864bdc2508a93077e31046318c4d0a960e14009827a95275c4c25e8c5d070a001c079846289435c4c25e8187031e11740b484a11942382c62e8de308d6050c54944a1897a063c0c381690a2214541df8c41189a11ac2508a24ae275c4c6e483bf18795c4e1dc83bb18b9128626c8a928793107430786970db9047e08f83910786200c404882707921ba4250571189ae32fab81d6e70d0d56a6ad4899b05ce2672b76c2872fc15bae26b87dcadcf18dc2a156e5937e5e5c4e156d9847e091455a56c5a752492ab60ca110b12283650984891419545623580db091e20743a088132a295abe303854b0d6a164431788710f321ebc8b756aba9f207b429d56a981b610cc1fe56758fca1f84431885324d159be38d940cacd71704a0b5669877e442ab27c4d727cd591632a8686ac87069c05e563b8e4617aa24ec4d9093958b6201847cac37170445655bd8816040c23055bba706333c50f40478096011aa9dc5870a854b2e04192caa9cf04cc35382f92c9d53768e783b323ad533e0df93470ac20cb2a66c0ad0045526e1888906a90b080c2a15483811a3e029d6c1a7275951ee000800d01f5518ea9e836287ff036c1ff54598ac2157c0278022a8af1a6c36d54398e0a1bdc342542d89ce14940c09496a82f135cc085413862a05ba2c0c5610cfa4a54bb885a30a8515fe2c085270afd50460138058816f02dc02d45638ac65d6200dc01b2999501e00d97be8c67006c31953f7803652129cfc01b2db10cd600d8334a72f006cbc8539580365faa9c9c01b2fbd366e00d8d9aa713006cbea46a380361a8a1d0c01b07414e0600d97ba95ff006c57f537780365f1a5e8c01b17a14db600d9754a67f006ca2c533b80365d22993c01b2ec94be600d976ca5df006ca0b52e980365cd296ec01b2f094b5600d9702a5a3006cb6045d78036175a6efc01b1bbd4b1e00d9462a4af006ca735255803651ea929c01b29b9494600d94cea443006c993521580365042903c01b273d47d600d9380a3e3006c96351e980364cea371c01b0dc5474600d92f8a397006c977519380364b528c5c01b24a93e3e00d92529f03006c92b40238036008a2a1c01b0a853df63a68dab2d125dd27bdc617094a107a3d2c7a525891e2606c86070f113dd60c6982a99ab1c5c66a48b9887222e2441c4cb110523d62e088f49edb1454be64f638d3647a26dfc2c5302d11e62b38478835306a46df4ce1834a5d9a5f9c51119c104b60878bf280bb04b402e4f5f8ca25d7a79ac7272c590bf617e95bc9bb7006c9cb4d8b8a7259d2466c23d11993356121942c8d83135c3604cb983764e5260dc65b25a12dae09196aa92d302b4b574903a7a64ba2480c43f10fd23fe03f8f348ed313c4bf346e5834a1d9c3b492db0fae225c372823f066523f6396943891c74b74114474f8e6e4aba239d49b0a3d0f36287880911c61d3c23983cc91f70f9428048f9835a515a47bc1a927b123b615e8575115900860d2802091d71a6c36e48e989b24f9a46dc2d902fe5e0416d48d991b210942148fe091b33f9c21f918a91af0c549be48d58ac24d2a469c01b0c7e1bf4bb28cac919306a42df88ac918f0584bdb48c38be217e4bb848c1805e4ed245fc6530ad922f601780db276922eeb888ea90c123ba245cc43d084e47c2211c439086e108c8fb48b79a464e4a05cc1a309b2020c05c48b3897612d434d850491633c9c88183bd223922be5b5966f12d224fa456c7252b7522aeb7296e69153190427d48a78e624eba452d40703164942450c7311971227e2e096452c3520f6b5b9408905f20bca0f8896905b1bfc36e480d8cae0ac2405d2471e951eb6895927122311df637e86dc8de34cb4bec80908a833e3c7be91ef076e3daa29fccd523a246fc1d691d88a7749d4ab543f1854643521e3c19107b10d4e409835190e25c221a7c5472a7621f21a6c1ab011e2bb2197c73926ed0a6e1749388852f151c94c410d979621c2057c2d905b605fc379833e803f5b1441d401b869a0d4c00d801f015e22da00fc10d003e607c47b410d869e0d4c00f847d0302006cb1d86f50a4a22f2010c5bf1059007e2a0853f0a76007c01088b8815f117c14584608043) (ReplayFast.packedGroup 6 0x11ac19b8d8f0df2061c1cb8c07066e19fc19f87010a2a063c4ff82770c820b7451582e713dd170e5ef8397180e576c6dd813d0a2a22d42e183831b6211ac50b45c38a221454add86f90e0e170a27fc06700ca13fa295c9fd14420b9c4f643f7abb6375a1ccc46b17b506661cb8c07116a06646e78ca5084a32247074199916a0e5c603843d084e32146448dba827b14ac0cc813d07320fdc6c48397180e3224ae9844b18f634e4a828d628a5706641fb8bed027a1be428885150e0e1a1cb1f8a930a561c1c0cc86f9027a0fdc6b986870a2a541a549c70703321be409e83f70d0e1454288963f07322fb4af3827b152635a41c28d731b1210846b1846500524bb413987df172a34e2549c35b0a5730c40ee8cfe87ef0fdc0cc813d0a561c1c37c86870a221454339963f03ce34d21fbc70703321be409e86870a56065428a81870a2628a44e181e703c24b3c63f888b08d60fdc157452b8e0e066437c813d0d0e304433985150a2258fc0ca8187259e2f8c44581db055e2f74128826f17ce2fc4235832b16e90ffe9358872873304f40cc86f90a22145438386872b7504f609e8397180e144428a8513115256ea09ec199073204f45f64399872e301c22b845b173e1084aed81990a26145c5498d731ac631ec1a580db01f64dc43b7852b0a52153440996a907fe360c23595af186235b401b83990e7d2a4e0cc813d830e065437c87070c860a1c13a813c8e1f09d46a2470b8eba5042269c605164d066638789a504fe061c0c785130a2e066438595af04f208645ac81671526363c6db814109a52a4e38582190e1e06645ac82790a2e144cad7827f173e269413d8549116a0ec46c9814110fd1c2e38786f90e0e0a0413c868305021c0437c86db072e301c288851309f614040cc827f0a2a144c38595b904ea1192385c199032a1c3c37c85150e0e145c1c69399056646dc16541998e1e0e5c603870b0e02066437c85110e0e144c28b828104f21a0c54986db278614042fe968d2bc12a4e1348279050209fc1cb8c070e0206640ca86f90a22061c0c787070a26145cad782192786083c1a08167089601ec16585010c3a03c415991e9039e008a387c385152609a413c828104fe1be40c38bd504320d0437c87010db62e7c1cb8c070a22144c28b8b77059604dc14792e109f610845ff8c0d17f61c3a606cc85191a0ebc6504bfb97f64a9a5ffcd451aae0ebc6a44bfb8ede1dd43d787e5298a4bb46a24bd584f2061c13f818f02ce2a4c13482810df20d045bbc397180e1c040ca86f90a221c1c28982cb05664dec2fb8b76952709e4380818f04d20b74140856f04fe0ad40cc818705922ffc5cf8a9302ce03445fd8c0d1a0e5c345ea4c0d872e301c385870103321444289820f24fa55049ce850097f70a0413c82c904fe09a45ff8b9f15260e5c6038513030e063c0b385110df21c045bb4a93872e301c38086f90a22144c10c86db1526108427d4a938e1606641068219072e301c38085110a26145c97085010b4e5a343328707114254ec54985ff17f52ffe1cb8c070e161c043838bff043208349e195cf0896169c601c61d2a752ffe1cb8c070e0214440c3818f0e0e144c0b38bff2786112c280861d0b6e54ea5ffc397180e1c0437c85110a262dda5eacb9f0cca2ffc2948c0306ae1f944318c0d1ab64e945ea4c0d8a5256a43184c039b9e181c6a24bff973e199428887070a2e2ffc6428c3d028226744d3899f114223244d44bff872e14449988bd518c605044ce8cbf134d2fee68793311a692fde0ef8bf697cf14542898be72b72300a5fbce2911392f565ea8ca497bf0e5c5318c0697b3247c48d848912452f5613f8d88973f2e7c017802917b12e7e642802717ed2e564098a18967f11ac3c8951129e12c86635958295271c2c0cc9541041a49f2498c02f10fd1e4623592a489ff36dc27f8ce48e1f373c71683af1bfd128615e8b3e8937001c62643f7ab72347a1cbc4a107ee0e5c64d8db72e2637ea1fbc3ad07660ed41cb8c251b910e5e1c284a10e1e0fdc1da83ad12620e5c5ac97f717ee09ec68781eb071a0d6c04c80370426126c6724397926212841fb83b5072e09ec04c8379070e2fec620803703ca344c1098ce70937087caea89a517fe1e421cbc93109420fdc1da870b033214542898a93070e2f545f18397065a384c0df8c03046a126c23582131642087c5ef4397869209ec63586f90e0e144c28b8c110d06151c3378b9f1806574c4d28be7037a181c6688871108e0e4c1cb8b94973f14542898b9e952724c425083f7076a09ec3878a93065a2694709802703ca06e401c83490a22145c1f680b300ae1d4c3a0878b2aee36841ca873f2b82036c1098d1f043e33b2549ca9313492e7e24d8b9e952712841fb870f004e03cc13d8039069212f437c85110a2a1c1c28986832b765a74a8784630cde15d4ae994111ab61d4c0de80d90e821cfc1ca9576926312841fb83ad076609ec3878a931b925fdc1bc8c0d1bc64a8c69781eb126238b42a3866f2e6a55aa5ffc75b282124c628a85131c26382c61b846b1445128628985172b6212841d143f78e1e144428b8931193636dc6fd83bb188e0fb4bfb80b317fe346c1fb821319d10fde13d81eb0a92305c04c83f7007237fc4d284472a7124c613d870f0a22145c49883ed070e31746fd85e31a35))) (q (ReplayFast.packedGroup 6 0x120e24195baa98711949588794a94f2744a238a10a9474b842d3546d9b2640baa24c07107b1511634686bd08c950fe38286f70d0d384e2af978287070c8c19f83831c255076384819309014ede2d39380a75b04140115363ab2653c298cc6fd26314d1e97c8682a633169c6c752f791361aa296ac72b0bf94ace97c88a0a55b1af499e52a7830a065c06845158a2a0e32951cb5903a14a5693d86e302694a0e0d58168a4f70334062819aa4b7363c19f51d1abba4736193823124fa01147a751c3808a075a64dc0171935408e95783ec920300bc480415782ae3d82802d6e72bb93e0e927838c9ea354940114f4f88de075a782c445085538b6215844926e9047e266811e9c5303c40114e198b2e384e35085429c1f0b5c32e85429c1709ec4fe4dff86de15b26fdc38d07ba4e626f3c6712d55378e05a805a9baf0fb41c683692b75374e7a78f4907663d2a6e7c6a32cc1372621984491f0536ee288933c9b6f3c0478784311e0d36c6b4c901e9b433c0478683af1e09364e21f8441087647f26c7c65f0cb6150a6c4d3770971360e2d0833e9ab7356c1c64d7385ae4d6a6b6c59b0a8535a62a981869ac73d343378f509ab70da41f64d498e0a1bdc6a44d57a32632926a4c5d52e05347e68f86750ce6477a6a3c6fb0e1a17f26a2ccdf182e367269cd4a301f934d697c86849a5f0cec19e8183287d347e8c3866f2305071e33881c69a37562cab94d13994a1bf4ba04d0f868e0d248e14d078e564ba436d4cff8e564b542fe4cf599224f0a676c2d3166a0a32674c1bf0272145c152889b0a85339e925968499cb22cc27e4ca58c82328639486da993700649b64c8d831632260c1816a990b1bf43798684990307340114ad195a22b6263fc15d02aa066a2e1c5c3255a13ea385c43f2a9623043f4800d0e1531ee9e983ec98d714642464c638232066a5dad45b0cde2ed43f0439ba5f20e6a62ec7290d0d31361ec83ec988f19bc21e967528b5076614e81d89883597c9634c3da5f2568a61bc6b30d7243fa618c18b032203c225bd377096d3096151839a982301ec0114bcb81b62f342358bcb0edd30364ac823912dd301e6038fe708963fa2603c45908a6468a5ffcf8108f92feeb3e922097e320842464beda72a06525f3c26904f259fa5f1c247047a2c5259dc32b16752f7e35184b897bb04bc5eac12b00452f3e4398bb590a615fa5d3c10f01e11b9615b81c10dc92e8ead588dc973f4e04a654b958912288a270c72d28390cb6270832c96ef376c11b4b75879e4e625acc049008a066a590c44d2e992a4e30296a8942f151c92d41c78a8e071a4ddd4d5021e107a4d2c54f276d24160f585551c51210e224884326324bb2216c14f033510ae482842b2052110c802442b885610b48064905a04640ba477c63d280d230e1d383a50b4212da023c22b2d1d001e0038046916b001ca364581800e16022b1c0070ac522a600388c28163001c058489b800e5ff243fc00730111d96003980a8e23001c70c44bf800e12fa387c0072fd11c1e0038c808e03001cb7946f9800e5dda371c0072cf51af600397788d1b001cbb84681800e5bd2316c0072f0d185600391cc8b87001c3464517800e185228ac00724f5144e00394a68a23001ca614507800e511227fc00726c508b6003822c8937001c44d446f800e4d1a1ffc0070dc50fde00386808737001c8e84397800e4a521c1c00725650d760039282867f001c388419b800e066a196c7150d790b7600397792bbd09ee501848513fd06664dc89bb090a26fa0cad2f90d0d061e2a383ff0c5904f63399330800f04f41c58006813316e42fe400784f6001c19f846f08d6061c1aa8397180e269445a945d0fd21f843bc88530132576c1968281289235ca04cc18706aa269445a802f19ea09ec37c87070d06026470795d31ab6036407d4099830e0d5445a802f0a92144428385130a2e19bcb5e8b210c0617fc04c8465179e2e1c5d38ba311de21fa04cc18706aa22d428a8513083e034c9b84007830e04f40ca827b0a92026400382dd03323104bfb89a50bbe00bc1ab87e110a651245908d690502379a16ec3810279001e0ca813d070209ec04c81870a9200b403e82dd06ae1f8442994491ad21f9443180070502379c66882691a8d06660c38355072e301c0cc842507ed0cfe0ca827b134a061c2a48c6b06aa22d4a2e9371176a1f7a19bc1c10f4d0b760c38355072e301c0cc8425116a576c24d418785ba061a009c54700250b761c3813c830f0b74288851714220b740c381991b9e4bdc09e86f90a221c1c289851707160e0413d86831b62151c3378905066e2eec2c6839b074636da19bc3470c5a21c443c884710460d7424642dd830e04f437c870705ba0e2c34142dd827a0e2c0c381991b9e4bdc28b827b18d6151c337862d10e6214c590857d1426061c6e792f7033209ec33785470c5a21e43b2813d05ba248c0658d0f187a07a44d284ff0056021c6b1814104f2363a16ec13d00a20e5c04b82492759063e2ac8846830f0a045ef8d63030e30f4ae78db70a26145c0c7819504f619d45098391145d06561c5813c831f0e5c60385110a26190c4544187830e190c09e838b17be0654383827b065a06fc1408d63056219d44f382910e1d061e5ef85110a2a170c64280072b762f7c1cb8c072bb636ec09e83831b62) (q (ReplayFast.packedGroup 6 0x72c2a158399b1e4bbabc3d18b05555d7e233846509ce107aae8c57514d5558639e8f1d913616ea5f3d3a90ad6240a098c421026102e65f3930b07d20f7405c874d070e0e2c78e97e117ce583ca70934511164d5c8c593b897cf0fa41c38f1d07ba02e43a6838b1ec25cdc1f293452ac21ce4bf89621275e167c5f392d1307155861f48f1d07165f84a709808a203569cb158bc92b6140165e48f309e3b083c05c4f05ab861dba5c7d10d223e0ec4798471f8a5e1554baf40b9871602e4398900501721cc41c585b5187a0a049a3449b8a9257441ab40b987d20e1c1c59345171e4bf4030801901723c1410d830307d20e2c9a2838700c200647828d4729c21c7c44583e9268a0e04a6583dd070e0f94add8f1d074e126c1878285050e5e1a782c71f07ba0f941f495870be2085cbb7888b1e0a3c765ec963f307a612a782cdff24da4b7238fd2ef0cb6197c96e94e081730fa4030803f171e4bf41ee838707160f941c0934500a20a04782984d0596510c10d83210e7209fc13495870b6a17c437c821b0b720fa46678bd92b7658fca2292dd0aa21e2411d89d1141a025c4cb871f01711e26b1595a70f1215240178357309e1f9478e95611e611e26880910320f643c4868910d068e164c3c4584f8762447cb9090d29e0b0fa4030803f0716613ca708f04b09f0fa42da82c33089613618182cab097439478f83b121c15d6e7bd95baaeab096416d54638b26518aadec18102cd22f621988bc8dcb08fc3724c418bde3102421c02f1085362e27795bc97d31124bad46a18a7a362a23cd75517d109863508260814b1664052404b809611e202ec69f00b911be0df846e94ab15a419f41c5804e29520dcc1b90389227e120889eaa0310d4a8048f78b7e23da9edc71d27b55d461259750905f08fc4175639ac72492a340c4d91a5116562ca8680b09305740aa88b4b08f4b748fa856c8f13151c1678788b08b0b2c6c7980985964d149ab973527712a2ea5a98091515610eb6a888aabdf4a6c0e59636a8db10dca36401b8b4a5d9400d4d939b2657bac20c08d00451c7e38f871916652ce6232828d05a656acadc44a189422ce415d8b6ca8db10f4a36583fac7e2f64c1ec245156708ec4e5495392a62acabcbc46508ce13bc20f4ab3959e24fc11f8ab28c231844bcb583b858a30e2c1cc28104fe609aac9d55b2b2655a2587cb0f09122c4ac1bd18b055d2afe55f89beadbf12ec25c844b0a0947de1e096df0a3d369e6d385b29e0b598410d442f885e3c148fb583587460e9429b9833802e0752c18d24b2c7d60be15e89d4b05b0af4509582b9d8a43e40f591d6b04f141428084a708c92e76b45921496bb1c7c5c04b2d977a2e74596945316b9607e25d844b17bd280650089eb1406272c91c89fa8fc71f8c2d9581b8d7a11fac0cd809154a137454542b995d20ae456758178622329254fca9f231a46ac8cdc3af233557eeb1f96e5299611fc1b895fa81d703ac0cd57dfab525f7abaac13903c2076c5f04be9827233f40ee8be8a0b73ad487481dd20b55c0e69683bd1841277615b89dc8b07160c2fa85b525f25c0a54fca9f2ea9604675a90e903d646a2342c7310d09602e2da8c3ca307460c86f81eb1d55093e01b8555049d5c9e75683bd1d7159661db919aa0bb4174b934b47968e5962befd7df13f12d1e5a382eb05ca2b2ab2cca532cb2290ac04c4df09c62ea2a11c25f05b1098613082da8e371c6ca1154578dc2515c27e57fd8a02113cbfbc6a30c39574eae9950caa233e0423f5387a3ea5442770cee11c820ebc7244ee1877a0ec4770537585d22c12716d3751c5a4e1c21557eb8a224852bf4c63d25b93dee7bd8466894b14142528464afc31cc480257df85ca577abeac4d709b229e2be6d33b2d19401680285fc803f1c6400f851eaf8f1cc480286830bfa194432992dcaf7f033c063819a9c1f383c19f5763a5f25d8abddc72b0dbd5e5e30780f0995b4be46565791a5f24d1c361833e80ef01dc1d240898112008abc3d56708cd4bde09492f6af0b1a6c19f57818dfe1b7abbcc10100454bde0c68f75024e4bda9dbc6fd276d40162e585cd20095dde0df81d308df04e42374157a5be055ab62d6c512815dc699f816c895b4ddc25a412f8a7204bc256802302564c5abb6c18900f6462a388d33f0e21292e26084d9149504c620d92b0825f04c409786a8aecf008cac3805caecb4ddcbe0575f9f22410cb5e904e98c713fc63157598e42557abaacaef099a293237cc6f92f06150a940d28129d5543e088950e9bff19746ff574da37a477c8a395551ff55d267658ebd1ca6555474c53b9a7720ac2ba0c35d0a221192b9ad18b05955c4e29c8646adeb01c425583a4ade70dc40115063807200dc83156d5864a150c6c785172cb54e36213938c957f2afc50156a98cc2045c158826912815a66b4c91e0a4830edc9205699a37e3ff4a829148acfb46147a183bd22f959ee26c8cbeaceb43ec74381e5208159861378279055d3dee7bd8464abcf157433155dfab5226b2aedc72b0db5575687f8bc91f71574eb23935aab9f195408c4b5ba9c2568a595cbbb17362d6ca298b2aaa8f551c02d55c18a92151488555b19e3a01fc86d55839b1e0abaa4ac46707421402949d495252554462d38542aa1f101c23e48dfa4da4efc46f54cfadaa1402966c6152599) (ReplayFast.packedGroup 6 0x56bc34d859924b5033e06780c707ce0e2cc34805f0702083c6318ce70d124c8464886412745339eb418a5f09b2031c1c08f5119ce222a7a8c80b1ea216dc36786c924b75a14a0e8e0ea4230c9492d4f518b7614042cb8f5098c72dac99f8c10965f083c10b801b01720e2c1c08b2f00be0f9c1ef8c630d1232441458641052a592ca274c63817261a406785a918c6166414a95af2b561a6c908888b1b660c949258d8f22020cfcbb886cb16625a4455f8a0d0b7e4f6426c89aaa423438478f90df077643a425186d109e213b43248b31151d318e06380b93096513c4458db3157e12f4192924b2eda2834bdf85bf267e5a449ec4b2f87020e2c00d934d26ae018401f8b2f0d123244afa880d117e105413a828b0c6e4cf4bd895a730e261144ee4b2f80c200fc9ab934d268a0e041c5801b01722cbc2cc82952b0e5394c1c926d07b6222c8708f1f077656ec27690e8965f018401e803f24224d5c9a693450172612cb15888b0cea492ca3f82ab3072548413982750b6e5c34c45975f143d0bde15b89e884f7007499e41958e520652104c94928422b6200dc27b06420b0c1c08279050209fc988820905ee017ca5881b129560d045e886f32cce006c7b080c72c965494c3142f784f24c44134838101724d149ab80612cce00f43c48f6107da0bdc91b968e8f135c8c53a420984f60b2413c931104fe0a0410483810172083c3c4805f036252ac97f8bd1052a16ec37a86f30a7a031c7a8850108ce258695b95ba8f134c441c080b9268a0184908803d07da1e242cc94e5052a1a6c39786dd25c6530a3c4c3d90e0a532cb14420984f2258438f88b104120f7c3c4420984d24d149ab97232cce169410497d12afd258613d82c9050209fc161827904d20e0405c838b2e1a083c59794ab04660a544b04b2f841e0e0405c838b2e1a4d149a6935700c200fc4b08599052a49b4c434961b11a2cba38fd883289a3cba17bd7d105ee2584280427ba77609fc13c828101721c7c1c0827b058a0e2cb8595dd194a61bc02f83e7019e031c1ef8bd12cce1d347b0964b304e5494a7f8c62a77709fc13c80b90e3e09ec162986d30d202e4c3683e700be083c11993bb05020e041c580cf018e22fcb858bd130ca519c14a93a38b763d4429e93a330cd519e7af91e89ea34ddc25c807b1ea11c7e13d86650172519c140827904fe09a4aaa871f30f20f7cc4188b10f131d34b33471f84d209fc13c8281058a083c119820f0cca5c341c58381165e1c7cc298788a8cf09ec332828104f209fc134935700c25554021988f30f20e2caee8c9b117e599cc4188b12afe4d6ca33950cb1070ebcc41588f84d209fc13c828104f6018401e804326ae4d1405c838b2bba623c1ec98538b3232b414a5845887e57c621491048ae71ccc1f6427b81720b2c2b9838104d257c41f3924b2d0a0b2c2b9828104fe02e413495f107ce017c06798090702492c06383252cce07f4011851108ca09eac04c381249602e410796872d095a062db8d8f2201297e52f9853048e5a02880c2a30ec915ce165828104f209fc134828f01725c34c04838b07020f7c597924b22020f9cb4e963f2b7615cc2338465041e1e2425195aeb01309e4140826904fe0b2c14780b9268a4d349ab980900c261148c596a929aa517c37a86fd0e0a010c01e8dad1b36622c1ed988f22034404b33588f965e5c341079587311b1e245c7866f0e3d622eadd83ed08ce5e5cab383d8b10f621c1d351018e9a4402c44c4672b75224638e8890b10f0f6cbc695baa20344045c758858a0656e42325883876e3c8ac40c4f102dd613e0ff984e9a270c44689587f8cae4942823d36d208e6172c2bcd8f24a15c76c2b821b04de5984155865f27f9277e4ef89dc9b6727046d98a3884f709ecb8e587d84ea60dac38d0e3207e439cc388b3f2199382e31b828726b6086a1d5c28504e60eac10d49df9c1606645a182b7090a277a13dc42104f606641238cc7998e28cab8ed62713fa091c0cc4b0d961a5c72c3cd87922655a3eb4783d8b0f33cbc8858fc730f2436a1d5c3ab2a1929d6abf97d12a19297e52f8a74abe357c4aa0587b890211ec0888cf0b0f3050442143abafa20eaac3bc3032a8157c69a6934500c24db438295f0b0eb14e42c55439a8722b6ac39c9b305ce2712a1cc241157127764dc89dd13f9411e31b94389f233e448218433208d61c68708fb70866439ab65d23707d92a4654896caa423083c908586fa68a4d349b69540b0db083cc35d2112a8161a615196c8b0cf5a0c0cc8b0d090a09ec11c89ceb0cb57741f394ff08ce1194c30851130c7609c631d49518c5555687890ff1f72555486758618b6e5e463949790952310f421c910694cb299454882e714e1617e0c28166a9e749d4a794b2f965e43eab14d85f2c7d26464c89628ae870b4c1464b31ae8643ac33790ee9327264c11e824912bd2cbe7968fc502822cba4c9c99304762cc2597d10921b244c44218fc49323264411e824912b92646597823b1321617ec2f823d0492243ac2fc9210476274ab14d62915f161769108234b0b73c8c0158fbaa4db4d9c93691e8b0b316fc5375857ab7e4fac119947f24415a1eb4393eb054616eac2ad49924a9297eb40823914bd614eb40823d14ad614698b846ea4234d5c9dd48e589b628ea119d211008223940518232b09f)))) (q (q (ReplayFast.packedGroup 6 0x2d84341528b80324a2a8d0d19d0cde468217bca0905ee2712a36c3ad22390b76232975f2c4a0b72a2fc67313854fe62df9416a7bf1bf43289386a72b0dfc62653938cae59da9a2c6150a854bde6c782b080970ab402582aa9c6350ec2a14d479a8e38c40f681e11e294b96232846708ea5b5a299c5610a650c4ebad939b06260cfa945c017026a2d62923cd8f055945f69728a2aa26b44347dd95a121a13d26b2d87f69e8f00a402a4f118a9215348d74e2d805200bc7284d939e224a947a345a3aa76167e2cf85a3072d351e7a68e3903ca3c42673cca50dfa509a66ad17d230e3aac68f969b22692fc63f2866f17e118c61ae81088c5718c4294862a8d0317043404c9b96b24fea5e1d297249e11ec23e856925152e5668581d12752074c08a978294b32d1c5af8a590aea1a0a5a5c9a306662de45e146838d062d2c1748b8096df5a9c5ea82d8968b1ae411149dfaff2277a59ec6412e16605a58dd46d1b2529960a28f0a930326045328b6f05d22d1252ccb4716be15d45b049dfa442191c2db86349303299417582e516a5258e97483112bb522fe5728b3d16360cdc5c2479193fe281c24389fc8e6b17042df8a588e0f4bdc0b3468396c229da31ac6cb0d864842119c9ff0912281a064cb95145d030e0c495bc80370e2c00d40bb84fe33f2021cbff2b7501069bb84ba80370104065801a8083006c03080410f221cd48db8caa8083006c9a68791017653d4020898119220422020c38700364d140488791017653d4c2494d900c200fc02080432bea22fc40693210d1210549a680c30432083413a863716b661ac99e89df30e1030ea6c8bbf272a18d409493f9073e4e4cbf083ec81774d143c8801b012202ec4c087090df60a0c34140bb80364d140488387056a01840218791007e1054332807d00a209e41408219041a5774b8594a52f8e09a4c0b986f2aaa5c3406180bb0e6653643418709309102ee4fe8cc70352268c3ec876b0176260c1738962818753fcc2484668083006c02080610192030c90a879119361c1c1194c9b803601040308233058a1e42119c20d04651e461c38790975b1c1498c4b39a89602423c8c01b01961e42593d73101d7339c4e982391409039e07380ea8f23006c030879106422c9c59c4bab9bfe464a59cc7910036018459c944b19552ce63c8827905024c44190801b00c200fc9a280912c4246dcc2483ed0dea119c99495ba8f23006c9a2879116720864106986b1a8e26040484b398f22006c0308b39164e2db6192888b19f92ce63c8801b00c20b2c1928b27995626060a7815911691e4600d8061007a010401f879104320834c35822f07ca5384af9983e8f2338b400d80610082010c9a689811116472c81f8fb721d6438c8708555068e51743ef87410f224a948738469043243b410a820d20ee2c9c2ff933d1672113458fc3b921d12606716801b00c2010401f934d268a01f415582b124b21bd437e870519360864137820d04ea5384b868b310db64c6462b898116da2c7c5d58bad034a3352716c01b00c2010c165924b007e0104a2f8325007a4d349a2827905024ee410c86f50dfa1c14a7086db0122622cc2493de885f3ee487890ff1086433a215ce2d0856111c2174db18e66584a673c2472e0d202e923880b19ce0eb47a44da19b4236c41db83bd2005331e6639626a89b360c1d154258b622ea262bc46508ce5e342518c56a843360c1d44f23a8423c8cb349106a84350841dc83bb1e5d508689583bd1e554fce3a688b18e3e22c22b2c5652f214eee21f84251f8116762ce85a107ee36b29d1d43f2c914db6bfd89c0a397438421f8fb698bb4be48e58c5ca51b1cbcbc2526daab2119a92dd65f0d19360e2ce8d8284cb09941594419894610628fbd85b005e00b477c422d8e1e4a3411646c78d8e5c2a7afcf5f24425e42823d4ab0b753d4607196e89e8b533c2324e0bb09e4ea26bfd5f11f75006e1c3801a8df34fcc37c4c2d985a0ef46bf4d358bc62702673d2471e89318e27a892c97d32b041208aae965f1ba4a1240cf8e5234d2063c14117d102e6165984d25fd017e39486dc8037006c02f80c7165e4f2405c838b07020d0c9a2934d07da318c1e880ce98c748dcc3b833d06761bdc0c183d8965f031c00d805f0e3e22c49e480b907160e041a183ed07a24d349a280cfa6ae4db4181833d0676086c37a817f0ada574a063c05f003602e4b7d83030676060cbec833d0dee0d0c14a83811899017e00d80b9019e2cbc631805f07160f9c1ef874d04360a1c1428311061e1a24ab384672bee5bc412396e480bf318c02f8b2f019e006c7b0960f07160f9c0638ce71a261a2464882870516592a673c3810172222c925968519ce07f40ff985699cf5db4b8e4c63965e033c00d80b9268a4d349ab9541066a376cb9198390716583c823888a965f033c00d871f26fe0e2c1c088b1165e0f9c1ef874d04360a1c1428311061e1a24ab3888b08ce492cadd4b2f87020e2c9a2935700c200fc597888b2bea1a2445f8e0a965f60e415585a504de086a067c01b0172083c597986d2d0e0e2c06782952c2a02e41078b2f30da5a1c1f39683042e006c067829507be56bc02f85992eca1da452f84d92d220e3c1c59869070216a463187130d961b3c8fb929119ce60244454ce7a35a46a4337843d2d0a100cb1e4c63852a) (q (ReplayFast.packedGroup 6 0x10f48fc5555886e10e48e054958dea52529c7c2cb252e56ea1e4d38f07914896ad588dd2aa922e645c91fd084a4892ad4d1db087a46eaaaac2db05b2185cb0255218b8221baa8cc5750bcd530e8fc8f8507624862a51c5752589131e26384df153112d609484b4992b325402a5465a8ca0e32a4ac6fd0e0a383aa32c36b07d903b6076972a95d7252c174893895872bac1748ac29c333bfc1d88ff48b2b16542dd412f85b60b640978e18a8931bf438287091c1d50d62cc97c097472e8c169541f87620ef490e496592ca0b944995415857a26aa99ac6a52ea902c60df813902ba05545ac815d02aa02c26e4c6a3097536de99a828c894336dc6e497291ed50ae625082b88af700dc2aa857aa7bf19cc33a8f8c9e87437c75580b51e85071606c81c4a76f0e7c27e5381805e00a4729519ba336079c0ed8e669c631e3c16c818b28b1141e2838e3081930f9406453358836566a734ce6912194c663a6821aa5fb543410d52e5ac1a46cc35b91aa93b327ac15b89d88ca7194c9ef5259a1fe43f435990f8a33741040f08e86a32310ac4ee518d80d651228c4c32116d91e2603c87889edb5c9c71c401f89ae007a6f5c645273a37ac82f4e1d83225db228bc5170d1a0a326fdd32f2b5601da6b9cd7323120ee48cd4deb8dfa15b26b9d19123560eb48cf476d881637aa32cd5191ae5160e0cf891e8707069c0d1890a819303241c1858330150e0e06483830cb20e341ee835b1c3a16d43b682171b1e5dbc44546598bde17d42c285b5042e083cbb792fd30850e0e0648dfb071a41742fc85f12c7e5b942da85b91bfe496496e86591eda1014ada93bf0706119422f8193097e041cbfe4dfb8bee03224b1ca2b146e122451e420184020b6c12f82df004606240c5804e8193258c064838d1bf64e6c9d4924f0ba2519492a457ba66a15ea4b1c3e501925384ad1838d07ba0d6c3b689631c3b58fc92c930b1115335631c854292c703241c694e12b460f741ad876d2c7e0dbcb72973712c6041c1878e1d255a47d42a192e5041a528a4b1c0c9071a5384ad183dd06b61db4b1f83712dca1084985973712c60a2c1428273020a4e7466a802304022d1a4b1c36f2e6e0fa49568aff23ea150c395918d050e258c972d60f194e086a8c6c46508ee4b92408c26705a6588a3b6d5a307d24174985888b025a49646c5983f0ed91ea604692ee8edb2afc4458e691a16069c50695a9012e1724a0a88110f521db444b81e1017d46268c683b323111b8e3718090a0bf464c9ce505bb0e626d282cc8e7121903261f280c8a0af384c2a193813035410e04197589d1326e418c89fc9cd3245415e89229b2760b44fd4d8b8ba26152676c5051ec12a7e101962e92c7040c048495392a6076c0f38e6892a73a240f090428193162406448e7936a08fc4d7476782020ffa38fcad9047e2ada081c071040a169a064c8e72616032444589532b750326473930b111603244a9963e81930e14473930b111616141f4895307ba17cc2fd96c1019206fc081871f29324954aed8105064a51142a181ff04364c64143926d1ef91c7ec1f871e82074c2c44583e900fa083410a876727aa526471192550316060c0c881030122096c07898151b162c841464767957e2f6404b983f2b52590ca0f93d081934c2c55f83e917b2222c09695d3307e5b5438f80c92b511c7e38f95bd1d2638d41de8e888193025c03e820d2c861d9c4049447286a0e3c06486a30b4d254e685866111f71744a4c95da91cf239c9e188fb11ce5b9423c95bb0b0a0f741bf85f30bf657cca90905f066a0a2c4b189530a0a05849db4953a0ae0ee482d48fb91ce4f0c473930b2dca11e4add858507d20f741bf85f30bf65484af9905f20ae0cd41de83af20b223ec9bf8efd087e254a47dc74d2496085497080712b5602445ff96d319d9239e2c2837f11f658fca3485430be6364c19a838507ba239c08383a1153e4ede1d5960e953f16141f494690a865edc04882052aaa169c22792e9153d239e47d963f06fe0e141ee88e72c1e1d3410d828706220c3ca4a48e7a61616141bf88fb2c7e51a42a185f30bf60e141ee8215041a0e8497088e729864edc2d3848125d2520c5a341039c46024408192548fc715343f1835691f711e42fd85f306fe0e141ee858507d24c2c47d95f1020e041490395f32c2649549ea8cab2c21584e0ea983f19564dfaaf9cd932a4157c647d930b08f217ec2f9837f070a0f74210858507d251142a18d932be207fc29993d52932062c90395db04b62e9c98c840b1ef94e962a693a4abe30754c1f90ed1f6e4dfc8708cab0a9a04dc4984d93a4962e540ff853291f74c2c2fd85f306fe0e141ee858507d2417c82b8d93020e041414595d312c623ecc1f83af26fe5edc87248fb87d20e8447d83af07720ef482c97b71e95364e82f90570a9a4c2c23c842107d251147168543075e0d5c19a87df0e820ee41de90591b2660fc7db937f21d25c6497084a321cd364e23483a125c2364a82cd0e520b2077475855df9f0257eaaedd251003a4952ae9c5d127ed4ab631e840508c9417e75c905f03ba43b282bd0e11d5a077482b48b389fa4ab445955bd83c21e9cad4d82f1395556635a9298aaab4edc23d55218a864e0435e847aa9eb5d0c23254c386460e0c37e93870a2e0b6a5b0d5a92bbe282417289f88d07) (ReplayFast.packedGroup 6 0x2d4419282c51b1e4decb2496a90eca62225a8c2690502083c10c80c704fe0c442db82cb264e54ec0db85ff0cca1aac1f697552a8247dc687970d15120fdc591c3d1151f47dcad38b8f2dba41ec86882cf22692a263c693311a61250eb5a950c82335bdc50240c7818e58d408c493d924e24f44a589471126250a53dced7016a3daa08cc0c7060604624e7c143028e3fea388cddb045d131e0d68bd08827104c7e14405b0564de445b81eb15110466140811886d7577cb1f4119818e0b0c08c94ab2a6a52c40e992ff0de61bd4c10821904d209fc0b895e51a360a5404f92532a4a5a5423384c706d657eca2781df29850f5e12493d682330a0406382c302310dae833907320a63e5c789884286732a842718bc482330e341f6836d079e0da41eb836b2a5e031c08c8321236e06b43798711116606b41908dbb2af213ec99f981282330daca9a83ed071a0da4a9780c7197a198c927948106da0f5c190827f2b76119c2328501297e129c252811903360ce420248b3ae825e5a44aca7b1c1d17a638e85e8912312244e743d593a2269c4488a3286d70fb444a80c70e5e0d040bf930711660e34063872f0b6e0c841ea836b23d209fca2248b38e5e0c841c683ed0b6e0f541b483cf06d656a48f488b300ba13f244ac0c705860fb47c194808c6b2d4459184872a5917766e58b8f084e4412063c217018d104e72d80b51e1109ae72c80b5094108b650e8919049627f2063c281043209ac1f384132a82031ca97826b041e09fc13485bb2d924a1411685dd026e06bc9d58b6b085e10749b2852a845b1194233838d29fe139c29183db0a4208b423a82dc8bbb5c347264413818e104c19a85ba8acb3c8487883b121e9104eb948281082506ce0d98aec8827031c135820f043209fc13485650596104c0e48b6f08ce5e84aaa898118f60f9c45745658e660b14b8591d08827031c0df813904d60b2c150822d8a423c7209ad5530211031e188826b071a16dc063813507aa08b43208635059508b61c685b7026a1cb41ed934705960c946c785dd0a4a06049dc4135871a16dc1938f5f059658e41079462818f09ac1ed872d07ce0e349f485b70d564ea42b2971f25ce261ca898ccd0ad636444f0889508ea59942098dcf105a5acc291822d026a01b4b3988ab2e1a31ec54780c7171d26ee29c95b9137533361c6872d2a2633346c88e0e84d7083c1355729a7520e32b90d1010d9e5122b15c66f0c51519ea9795352f625b241ec426b843209aa4f0c6c30d9618ecb1e4767837e04e43b34565837e04e42db856528cd131ec0384c713c129ce5399683116d2c1e52f82e52c565c1411c8b06ac57091c5f4546397ce518aaa6cb5f168e193c124892aa8c747c429c89029a1f43fc7dc96dd21e130466878c109ab747a48c9861c982343fc87d8e8720f2433c82090f321ea151c83181bb0c0e1554a314a8d8f1e2a32189c4f9282509ae135821706263044ac58d5b04fe346c140826905b23934593970c9c9b26045868c7a9ab70a04608821704fe346cb4884212b160c4c13585a9056a119c23284bd0b7654d4280943b080609a46ad86651b4a55345a38a6716be0f7cb989729109e297c0ef81eb1c99553663d97492e9a5a0c0f587dd1369356e5b0968518f747dc87f90fb21e25c848674c1185023044189821704d609fc63d86652e16356c09b94a52a825c34134852b085d356e134954105b647dcb86898121fe43c4aa690ce98f73044189826918f60b2a608c28118220c4c135827f052a54bcaa082691ab604dc210979701a647dcad3962b171e03f42a3877526361f9443c835719a24342608c28104d609fc2328c1108cd4d660c5818302cd09969ac826487af0f5c1c64c11b04e0e3460883ecadc3419476291bb2142305c8eb40e3846247c411787050dfe376c07196e0995b376c93e426b8b6e0a04656826b0595031e3378fc522123cb486c80c721f509968f8822f032209946ed54cd9ea20aca135c2c504d209ac1898c7bad8a56ea189d68718f509ae134828104fe16dc6c797472ea6119c2769759064a0cfc23293d324423df4135840d06265332bacc3251b1e1016202838caeab2bb463d5743ab561e3c1d457318b7e1704537873505d62c62a89c3db2a255cae9d481d111e601141ec5729997e61649ec571fa49e52349cc571d91360f62b83c36d004538c616c81891c615ba651e84db13553046a5f8c10adab32fc50054cd9c3a0aca44dc0a92999101644d83d5067d09ae13584050c3920b637b882c8d4313cc39692332c32117cb668bab0302041434d869726ce107a135c26b0d415a6e337862a897f039c25f568f8dee15b23bec6f50ef92bae5758926ad03535416556699aca21bab25d71f2b5d58f623791e8a42f512423f4dcb9b96109421e83b1242d5286976854f294105460ad81510335177636487650ac6177230bc6c90c2e600ab13d5ab130158961929680ac4701ec7c05613aa6a583614a8dc8ac0b281c51e82eb135557ce9b089aaabe30fb4608c36d07ae0f3c6084b4196824882aedc6150b1556f6a9783ed11024d0aad4d4651757464c36e4a8da3160aca544d02b02823e1253dc6ff175529c6c2881d494b70b6c16c86f33039227e52d8a71151a29ec44f8a8891731af49a14423884622e2aaad5a92aaa296421b8439240156a6ad48a59245e))) (q (ReplayFast.packedGroup 6 0x1bd48a895130a4a4f0c2298183084249f4aa086831b212eae6e281191116083c1398a7314b6550434190de927b006c9e383d51b8a0e346e28119041e09cc2dd9151250a0cd4341954121fe43c487d904121be3a1ca9b945a8d0724ac3418b5f1662092c12184e126ea24f244ace1d05550f56396930f07a91c46aa0984a8d431c742f243d5823216dc39686a107aa48ccb5096cd09e6060c1ed869b07460864107927d2a82439478f83b521d11926aa08b3087ab1a842db81190e5a086410793c307aa59cc08496a501c21924bf188af29ca612a1eac6ab051a0f54a2488cb174624d45e1847b0a86162c44a83690e22597a465cd0b2d5257bc94b46a18b6e0464396888b119648ccb6684f30d42060434d8a772b0656e45a0c27308c5232e2db888b1b1e232c1399673306d232e9e18e89111609ac9588d0b2bde5aa2135c28d04324f0c20d801b1d1209ac73443d5851a36dc20d88af21be43bc78f8fb721c247dcb2990e683b358e492581d92d890ea608c9671023209fc06383d504d24f0c416872f0682060c0c0817f175614e4190877d251a16dc2319367083e0ea462643d5818e5ccc08c872f0b6e083c13483410302060c90b89670b5212f4185969d17b258a42e088cb07aa28d24b3cb4124f924d61b7847a92575b3c495896705ca24d25e2ca3b13520bac5024399a28a474c8ed839923890496092807a954f141427d8ba32af1225644a8193062e485a527ce2324fa3234048493d84965ae22cdcc4d26b2156a08cc0c7070a0462215c385018d046610b811927da5774c309535018e0b1453985bb0b360a54215827f0b5208646d2801b04d24a1449e4a459cde3a34741846d1d1524f6aee8aa72f4222dc5e283db0e6614940bf8bdf127a2d84b3a493d968e24f45278a43004229125e2c37907da0f145b08c10954f0de49e184212e662f845b0935907b257822add5251b7510ae08c82c52a8229cc2db83271ebe156c188842a8ab7031c08c82c52a8229cc19385b71ebe4be43b2855b04d25ccc6ad4a738b7654d4a9783352efe501a524cf2121ea0ed487c48a583f60984910826911490ea600e80f108160ea2499c66f14d523463378f2d1f8a420c86c802511a119fe5268a510912292228dd24f246e5caa132c26116de073c2a14119818e0e1408c41cba19e575487d4119842e22ac06382cb06f204642dd859b051e3334210827f0b524cd410c826903960f6c631826508962d846c84265916e2d844e48932839729dc2dd859b2d920a542d482b507da4f4c726411984fe333416581cb018e09942db8d8f062216a415a8a770432083c134831305fa396c0df851b09e60f6c45b8d0f139204645e2451b837e0c4c2db8d8f064a0a3c2d483ed036e19fc2eb87652e7a5a44b4e8bd9061617043e1886f0a3629ca33fc5390d2e1874204867e84cb0b2c666954103970c44107826527a6072c55383ec9c9b0de41f68e4d26b20f6272dc3791c9a2a9c279882d0ad93936b4e8bd906161704b348a03093a26726e5c1f7110a01947934aa78e5a464cb664a858cde151cab5464f8c9e5fcc57d4a7786f2492a499c93314ee2a9c0108a849b770de4b8e83ec9b2343dc87f90cf073243ca687caa70e6a59a453b4ccda786031a63dc46b0bb131361bc8c4c98831df46ad4be1a1e6410487b8b3f219d25c686e9127210e11b488f496592ca25c24e4d0fb0cde43fa08cc1190e3a1f0c4e589c905ca265a5e2c913122a0b944854b73905a5b2216ec46707b6148429184e705b92d469bb8dc8964759ccb5295108d43191435040c78036031a55cc43d0f192a3e31d91e8932713dc91e467fa51607522edc99315722bec121894a88bf117c2ed841e89c347ec5b9427b9dd6077483840c7818e0f9c13d442f889a2cd2063c0c709c210bc33f8dc4885f085c547866504f64c44270842e951f031c2708dc48e2308c438889030e0a4efa44fc77901f1138613d93e904f60f9c10c8281042e083c063827f04f659c42db86ab09c21994a9d93270bfe227caa0970d23ee0f6c62083f70f1a5284698489f84f6031c2db9671041e085c270932700be13a4332827f2c321aac9e98f7d113e22bc1348a8f1a1d227e455970c89c309fcb0c872d0b5259242c5937b04625504b8683db09c2227c45b86c924220b2a270c72d09c21a6c0c2861495130614292426b84d64d9208cc11913512246243891a84f7086413d4595924208f4487430b93a222444ea427b86160c8413d8595018d0c2e063827b06164a9c2ca430b818e0c2c33f866504f610be0638595064e1e34aa08d3117c209a421e97150c0e33ea185c27b1b8a031a13dc27b0e5e0c84063830b0d864b32185c0c704f610bc164872f06160d040c085b7064220b482b827f151256ea217c27b0e5e0c8406386c90c2a0b242c5442ba64e017a13dc219085e4a9c063827b0cf6161c612427b87be562caf292a726f6162cb2498750aba4d9c86a876504fe2a24215958704f6592a215d3e108552a2623397472ea64b32215c41715120a042154a89961a513a2edd6b108cd10be5a88315026e16dc063827f0432083c9ac816f0d921b3c5c786650cf654ec2ff85db045e09fcaa083ed23ee1b44b8686ab04d22a242178b230ec9176e2c3867b2a161d941f685db1b492e3e2c596490aba18547ba985e96a316dc063827f0502) (q (ReplayFast.packedGroup 6 0x4bc30b4aab847e2ab254bc405116e08eca5c89d090232044691471b83521c6c342c2e713e5186ea478aab09b22f1a100d8550402613a2b6c4d92faa1224b758a9688370cfc2b686a2881b17e42f883dd242233a4435861a85bb1404a6797f6840310345d341958152002208cc97121fd02a60ca841b015216dc394811917d902a634285bb0b2e161ca978d6d052a5b240ca8421070a0e2c1bf80c72cae53b405494db29be1ccc32a8657239a0b742999541043209cc1008be1089e513a5f0cb6117c10f265a38564815353b41c285872a5e35b414a85bb07920fb472d818b0306064405680a9193650ec40693ad29e91a1608c8688832b065420dc5b5256506560ca8119997a04620cac41b0b6e0652259d35f2a7d106e342841b0966083c10c93c3051a595c78988af2a82166c9584f1382de5c3445b89a08967106c34296570d1250fc2c3820f043209cc45c853301c655049e18a9113ba12ca45cc6572cb65dd4c1b441b88361a162da85890bbb4be4342441bacae106ca6f86890cae0a5453995410bba0e14b8689dd0432612a2eec41b0e66537c32b943f0caa53b4b2b88b9278629cc14a82192a8217744ee984a883754d4a9784fb2af614147898d6d2c2608649ac940708360a32789d57b09f60a5434496132a5e0f240c895bc9d1b13bc496439b8b6e0e6a5a1cb4314052fb697c868b0b0e2fb25bbc23718622dda72dc37f2d9539363e1847c9c3b2a6c5504e199eb23b148e98015238937ee8ca8eb51e963fa400a91a29b6f115ca944d5ba972269a092d3590249343e70c8ff0999b18e436186cb2c79318e0328067216d055e0ee815696d700a45b54c11885254525fbc1df2b010a5e0f1829697971d346fd4bbb87d261a254fc3e9208d1da60948768926b0b14c3f476d8cba24d230bc5970c2d1a96277876c879b1a9454f431b86360f32252c69b09492eae302938c9747033494a45798a8e15e2127c6a3303d055e2f1824e82a7054c0ab4b8f88522f2a5b5c55517ed299621f937093270ad490d4967812e1e1220dc41b1a162e8a49ec37f009d23ae19e972d067520469bc81eb139e29947ad47c383120644b11461b9b1e13da2cdc0ef0c362c8a27bce1d055d0f269639394820b1cb427488ea801308640828009023206b413f80c702ce5e8409494352c6a46dc98386f30dee166a004c21900124c4c3e1888b020a06bc6318b6b041e4f0c4088273127a1cb427b8993079212cc4b39540927b4c4c4458a73052a1c42408c1af16d60a34a5497a104ce13dca9747c3843200249898105035e318c5b5820f27861f0c13988110b6e13dc924958290230c94a9a952f052a2c8c70e95410556481c0a8944e8f8706bc5b58c6327564c4c146936b26b22374a7287c32a824d94744984a8f873874092943100450a5e3388a168013041414b810110220864107801b0012376cbaa927d02b620b2004c00910220414107829704e60864186810727860404aa0893d0f862a8e29c865b2cb524f6c3a801b0b6e491449e400980360a5c139820f04320414408830d0d56041c9e18101026e47a45919541154600243e14b239bb62a9e910927c8013006caa08aa31116565c25990df21de438417795650a9e1f3c873887b00112a8e32f82ad26f65192408c105289654bca9a8297020a041c9e18101043209cc14a88111bb6501a408d5412b764a6c3e1c88b30951a0ea4c81c90e0a4bba14bc105026e0a3410c97a1265a1a0c355831331021b3c36493c311ba2e3c14b9541115e3334445959a852f47dc9b28e891f6e43bc875829721cd1a0e082801b04324d64bd0820f051a37142dd82952d92165c0928c4d0d062a9cabd825b12791a0e1f683d91ea25c1a2add0e721be41dc872846d21990ffe0df813907fd0f562608a3087531bd4a2441b7954613345dd4105875208640db83d5020a031c13f82c314e64f0ca9a85bb0b2e5b2414a952f0b5236ec2ad8c4d06f200740c181912a1e0d0433187132c5257ec18587c3116e07044cc410587520a540db833b03065b241ea8c4d041e0ea410c81b7067605fca9785bb0b2e0b7c19e86f51b8a0f54082828d003624f47a8825b102256ea082c3a9036e0cec19e86f502fe006c10782191b8a0f5449e8105164656ea1d4c1b707525bea0dbc3d5023216a4341828d036e37145d5954116623044b028a3d14724c0c51a4babaa5e29cc12d8baa999b096c12e8baa836f1a0c107821907aa04642d481b700365d54aa08b6d182222dc36786c92bb62cc451c8923146a12744ea4c11aa82265c4d489ab133a26542e082bd2cd125969bd987523e11a0e139820f12ca16ec9428dc504320f5408c85a9036e006cbaa95410d062db459890cf21fe43ec86f9561146a071c44586611e6a1f0a535d82f162525961078273270a16dc10c83d5023216a40db801b2eaa55044cd8b311822437c78f959712ca020c5354c1191162afc6d98d0b1b1e0ab439181bf0f85266e5b693850b164decb24855d055a1d9444590e921be3c7cacb814713352eae9109854953b13642608a9c927b57c41c647c386165a743e18bd887ab4c441ea8dc5127a046414682192d922eac12c825b30aa55043418b312be63c825d5cdc50232222c53995411662581486f493d927a0f546e2811900362eac1478219041e09ccb6482951c3a296c94d82af0556) (ReplayFast.packedGroup 6 0xbfa102c2cb04fe1f0c705854327720814b9a410380360e34010827f08ce0f9413c8cff0e2a538445082cb2e6e0f7423282692cce0b6c38d87c323ea150c9c3810324da0e923e1c53d255a5c7c1bb811327711c6e00d838d07ca14dc2fa836f13764a4c27782ff85fe2f645b0983d2ce91c56b1097f1078247d2354c6a923791c3e9f9821a84f709ec0f581df1cd51c1e75383b91d451aa69009155214e5abc8ff463987720ebc80d46339daa3b341db8e3c880f007420395108bdf0f94add4597864a0cfc7bd810f299911860d3891484634f548e18230881b0d141a391e2879335944ce437380d207da1b6d29b2b75084e1d187c2833b1424286850f171906660c8947e824b08ec58940e987ca1412010c2170013002401085b70d861b2c07481250c664be43874125804203a400485b9024a277c004802101d20494206978b111616dc36889e10c764e7ca4091f12efa084c9e1880a824b03a401085b90012333431c948130ba0fb40c1923281d300842dc800905025e2caa0828b0da2086445b85b905025e2c0b7801b041e16dc32089e104ea491c9c2899b11164174acb8a40815b18dca9d402181d200249e1828b01d20dcc0049531197a16eca9795351ada0a54b64840d04ea086494288b914e65504a2795412a6a074ca9882952d9254bc2d480ad0e660f6c291812509d61c1ca60841d0cf200848e58f912e96078c82d85648043287448c852b13fa0084505412580360f245b0919b21bd02b6aa0801b097a54d40e99531052a16a41f68505015a030c5e88881033a04948e595a703320cd621f8952824b28744e68f65143503a607483352622002431e83732a6a35b42dd82952d9209d41458219250a05bc092845106da550453988ef195a062c5d3436d82de2d84524433581d20f6c00483730c7a190caf08db7024b4c44004863d06e654d46b686431b8a16ec14a840d04ea0864942801b071a454419a88952a82222c82e83c881d300241b985bb0b2e18f4a9a8d6d0c86371414a96c9081a0fb4056821907da4f4c0ea863d0c8609d41458895024a36241b6845100360e341b48bbf0cc6007407495fb1a8e58a4a1e436d88c231346188dba824b113409240ad815a0db4a33412596a2140406181250bdd1a3e37a968e8c2f0c9c19287f7003603222dac7150d750dce0048373081a4f0c30b437380121aa41b94413839e49421b9c01b001218f496e840d0d1e16d461e845707ca114492f976f041e09d410c892d06e6222c7348abf248e52e42b5826508262d8470c437380361db416e97d1073235f41b98dfa8d531614bf4468f8012103430bc01b019206fc09c85f511524b722fac5850ad60e322f7d33f1c51170e2a48b6a881b0a0400440a9885e03c203dd713166a3722004c0a900f616e4004407b803601ea1e0cf450a090e6616c878f17a906568eb866f23b501ee0ca83e500f50bfeb1f96e5291a492a135c9a7297a26aa12fcbc71e6101ee0ca80a9041e01ecbb7825f04e609ac13095ab05b6609416c878f25ba140437e8189306e16149b3888b2c7e35f4c08426b832a16d4107807b04be02a413582732ede222c55f828f1196560c923819100922f9c9ea93fb071a4f0c22984590842041ca5c8b61073109ae12f819500f6086410780a90bee09ccbb7826b16c2041c9e1838d22a20322135cd1f1e86460c4a4425f832a01ec2da80a9051a097c2c285f50bde4b74b1b8517032611e490b963e84bf01ec14681952ede086410780a904d6096413095ab04be222c96e91f516461034adc83c105fe05bc37e86f30b8611941bc963f17b260f459890e72a0e438a206cb951bfd0f06280828d2b72118cadd426b80f60a340ca85b504d60ea446582d3178611ec1bc80c884d701ec14681952ede16d410c820f01520f04061935927aa1034135888b1d1a363c12e93b925ba1aa42fc846e881b56ecb1f8e8d08f241742fc85f1081a073c53845f183a623cc98b8a54878301ec14681952ede083c05482dd1116097412d8b23032a02a403d976f05ba39a455f94b92c7e0c2c5b0823b1a3e4f9c50342ddac7e2d848c141d98fba2b42097c01523a901ee13481950b6a086410780a900f60ea409794410596492c0ec93bf1b1504be2da83a902fe06040c1936726524b746e7940511bd01ee03d80a92b7501ee107807b04c214e4134827f056a06542da8219015216a42fc85f10bee0f74a7f86bd288a118c1aa8379097a51a40978d8f301e484416e868f0d3e4d649ea963f17b20c2c11d96d514061c6c596412f897a0b2ca20944302fe060c28093d50782372203dc1950b6a086410792dd00f60ea41b7936729761f0c1ee95ae80f706542da92dd0b0a53fc8fa826904fe086410780a90b5217e41ee812f06f201ec6c7980f2422611c98a82650d523a3430b963f17b20c2c5b0823b1392186cc154617851e1084225963f17b20c2c5b0823b1b2101ee210826904fe0b2ca20944302fe06040c193d500f658fc5ec8a97061608ec6ad8f8930562344747407b86aa108425e844b01e2185c011807b07830e3c18583c110062024a238a0d294d185e00b804f074e15a4afd8bd9061608ec04a86171d0e49847dc90f7002a43ca30bc9710c2e2914468c8d113552f1e71a8f2d1e4a3ca43028c7a8c2f020c4b18e35293a234451a412f88ce11941c6856306e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c09194588c7318e480383b3200525067e983af1f9d23d61f3800881bf037c93d48a58e724eba437cea71d321ad475444238842108a25fc5bf0b822c5a211d33d08450a9e15384be901f0e8c40548038a46119a269c34b09a502c61f480b08c5b18b4ae747c38ade1a22397c0210bf91c6e30380d91a7102f643787d90ed6203caf480bc8e2b1c54391961e8e2b2bcc38e8af48e1f4c9c65046ff8b2207e2306c64329d915c612096ef11e914566fb8c59188513563228f62883701341bb837587be00821a0c6f72f010ce62b8862885670fa4486425f862233fa0ecc59909aa17dc2c580c718b9072e2888cf081ff139c201942d0a4a1bf4b0e40ed87d2008205cc5b9018d02861ba8480813f062c38d4047808e023c1878d1a80bb2b1456f8ab528a62bba023c27901da03fc1ef870f07be03b4b33874d04f25794ac5826907ce03fc04f82c307d2028415186e1164e011c86a985509fa0174c2740a187be03b4b33874d2bca562c13c83e701fe027c16183e9164e599c134804719d9027e05c82cb0de61cbc0d8817114aa09a4b33809f01421e2401195251ec103fe07683df07ce09e41bc81cb14ee0b0c14782b504d2599cac595e527861d340238b2d01fe1b84b998ac72b623cb48028ef881ff562c59680ff153a5f446be973c81ff4f0c59683e901fe076412f973c808f22940ff81fd008d072e05c82cb0dea1bcc39781b12962295413496672b1657949e1878909025b7c20d8d7d03de5dea076c3e704f202cc06280cd0116072c16194ab01da09a410688db071a493c19c850506822a4415943418a0a2c6c2828a8b2dc209ec522433988ce609c28a42b395161292100c3af223e434cb57907c81db09e406681cb07be0f9c1bc826901160d0437a94cb295652c4161807d07d208349e188db084208040f781032c7e5a7415980ed2e665bd44b883390aea28f435a8fc7210a44748899125004e036c0dd806917550ce64cd912e81db108423184a501da2efa159d0fd13921832100c421254607bcb1f830b2cea200c38a84a5038252e44f141ef87d258fc185823d2d39072e13482cb04025b1413c820d0596022cb9a927b039608041ef83e7071a4ea44a08b8d003207bc62b938e83970b2c14783df07ce0ad41bc8a7706720acc10693c30f861084596972f03962d8437084bd09da5cccb7a96d512e2266c3378b2a8673096c14e8b9c8567022c10693c32b7e4fac0e48bfa8403028c066820d2b7e4fac15086ff14e50766b4883e90c3652e45018b4b0fb21f5c407886903b215d419c41d987d20804508838f27b60762100c201076a0efc90e42019ef20ecc7c540479b1e0acc023820094e729cc9104bbf977e15d430d4bbfa25e0ecc88d4ba380ae4cccab5416d880635f20a8c1ab02da04040a84b8d975a0aca5b7c3e908552a769a097d10a012a6e545898121f1097e210850108961264563825e836f2a740db48119c3a2a6c40845158a2a1192401c355097a106c1c783c310062024a238a0d14212dae16a89f496a30fa450248b388ce31fc7c088b2965b0fa4b424b298d6e30dc899468fa2561ad4896441b8a02112c12796df0d1e1bf420d4b13a4da55fa576c1411ed12b1e56383b71d16445c7df8015221d2b1e89291131f8e00547494743868e00e43a14663804a00ac727461387be58c22b3ce3700fe3a9a23ac4750ace184c331457dabc615f20a8d25302a12b0e37b86ff0db51a7634e872d0db525064a094d506ed2a5e01b8894951b2de457c872315e918ce770863294e70a740e497eb0c3929c65f48ac68a3755fc28d4a5595da562c9514a4d8d3a3282524d2231efe0efc9134a47a302451483291db038e475a522cac3148d27860268022883712ec37f841a93bf56443d0410382063a4a4ddcdef137648042a591fe937715142a39202933725c484196af21b11e5e942879692731b849c284ed174522567a3802925d51a0644a93e714862ac43408ad6895712ac03b48f3a83e0edc8f548ef91a632823a4c54f0e9123464688f671f160ee47c248d191a247fc1dd922c91a30efc1de91f89197297c26c9682912b293455a8ad5112a2bca45cc3212b164aac951479784c2150a33fd2152bc915b61728a8083b3511c59440ff968e19fc07f861b0ada138c57b40ff83b22b545798adf0f2e03fa454d64729ae0f34a9a854291375c2c25c48958b824f8a408c4cd177117862f0960a8f870b640c58189250a2dbc132804e8f2f2bcc2d88af68e370644078889a8e2b40f4826904f2d5e40da2cbc383137d129687c912d2256435cb579080880b20442024461958e2abc12189388783091445842ff8b120bfa0d4c1a908c2280a17fd4e1114107be25883a4816309fc058926d00420f743a692e12ccd040e7378e871d2a5abc74140b18206161482f85890ade09fc233827900420ad41f285f307ba17ec1bf82ff00fa08341e09621011a0b2cb9a832524962eb463f8597012606fc058963f17b212940f787970ed602f4b2181a914051296122811b2cda280a1e0c3c10a0212949c342ffa0be086c38a962105960c94925944505fe150a38ac21b08ce11941e085010a86100c17fc1ff0e1e58fc5ec823b061508161d78ff48207008413f846707ca09e467f871529c222841ee826900360b2c1c68103041a081429b85f506de53549498a8d0186) (q (ReplayFast.packedGroup 6 0x5f642cbc1e7065626d2160c0d9042242942a68281217a1ad4303859684230844140827f217a3ea413c8269213a423430380d90582086485d93c30a961ad42108597a9de18ba160c21104fe3ea413c909d04d2423431890ad00723c5c0a093c304fe3ea406c80270166108464a80fc8423425c83e81e701664f0c2cb805b1f521d6410882c108ae42f2318c63127522f9c8a8859b178518c62b5805107d24b9c9d4924f04f20b143cb80a329625a3484e937b20fa59e45a381eb217116e62b08da526f5165e1c2845d217a19cc22990b52172151c1bc90ad08d65aaa1aecdc90a010b0685b82c11e2e0d740a28596858342dc21d814301f216e498d909d058221e485e86730d6e18aa2dcc43b01f24c6c43c85b9050e42f22dcc43b0ce618ac359821721750d7685b843b01f21dc498d885310f20d742cbc21521390d7685b843b05c60b041c290bd217219cc35b81ed24d10b06531909d216e09343b887bd070a42e40f6867505820cac83e424d8876051407c42118eea218c013867308822f34954862b01f242d406c908d042209bc84e4211828a0bac85b844b13f90546108927c829702cc01040e383fa306cc2740af815e45ec45a80e3018a033434c913d21ba006c75481e702960fa4057917b1ab2023c10682152792452c146832b06ba18c456b92150b62012449c8ada829741540718699227a083410a93c921ba4254adf95572295038e057917b0d3244f4106821521ba42548a5828d065603cc0a8905501c6076c10f8ab1261658d4a2596fb11b6176c2308a3f0b2e1ae40a54151815e45ec106821522961a6489e90dd051a1d9c9ab8ea903ce054410e8091002e1e3c0ea93fb03a215a415781810676550467f8b4682a30a343b3914b227a4374195909503ce5edc8b388850f361eac12685e322f20e142dc40af815e08647a0414787be561a057c01b21ba1a6489e821722960cac146820f00fa356475480b503ce02bcbec958b2bca0b640a88a43168e051c2db82a322ea560c3b292f9111502be49d944b2df602bc57546998d3222fc8bc8b6f00421a6246bc0ed018d22fe13c914b04fe3f7434c82191e82050400d8ea921ba07ac010958b2ae6265234cd17b0d3222d603f8f408e17128cabf469984fe3f7400d8ea922f61a648bc820d212a16441c291590a9a1c2c1bf91628e17425486e86df8072009c21f954b112a4dc43ef87e900221e643ae81f70476548a34cd0dd00363aa413f8fdd22f607ac2a285e30d324564013837922c6550c99995228d3343748bd85e30a8a006c75481eb0ade09fc7ee8279229635641dc83af22ea459c0388fd1041a0b6c34c8091026e1c2a34cc3e9008e023cc108ca116bd16e61d7915888eb1a4c1749804888b53f4167879f0f960bba1b6c3cf07190c3634c941881a30c3400480b927d2344c22284f90dbe03441b6888a81a31b7c22284f90172002468993e906da16e418a86df051a111400480d10d8a1b34186831301720c5467f84752c1e332c10d4475811e0834aa0939f2399034606884450b720c5436f828d0d8a1b3427884f9017200246898313117e5b8c00e801902463d3c45a960f2ae650849a68475071922d6047815d116a472c82e89b8917f16e418a86df2c82111427c831311b222fc106959713d922fe22285b9062a1b7c18988d909e213e425e80b90012344c18693e90186583cadd96f1071e332cb598bc308fa32fc5bb8369117d22663cc87c681a316e418a86df2c820c3400480b9064e03441068d3719ba35741678cff003633f423c8a708dbf111427884f911ba09d418a80090906111427c85b90172344c9f495bb08fe1a96a4180c2888b002418a80b919fe0c542dc88a311ae504c0049451257602e4689830d06264fa409b83ed041a09d49e982af2a82222c86690e11f6e43a406c8f11088a23022dcc0b900120c5467f801b27d202e418980091a26041cbe68dd686270c542dc8021011e0c4c9e397e7070e562a189c5b90042023c18945b9913216e2189c313278516e618a973f2785131ea6584072de50026004818d80365f32004c315001102e618a80b9011e0024263828b0319131e0c68641062a16e405c808f031a131c04693e91b5a59242c5937b0dbe15742af88a329960e2c1f6897112d205ac011818307b24b0434d86a52b75131e19083272a820a043208b6c89071bd49e2418d862a4af4b9f85b927d2056cc3a858b0aba157c4b040b981720c5427c892c81730e2c1bf80b881a30634c2f40b9862a034406198810b724fa405c827511ba09a4263858b0aba120a263c31501864d640b784c7009e4cfcab98a458012339a263c7290ac2542c6ab91931b360024328910081730e142dc8315098e4dec2b086411aae02e414644c7862a05bc0619359070a16e402784c717a20614388828d0172056cb40858a8e231b3436286412bb5034614583150b720e1413f8273148a295456184f1061a04040ad8dad26f6491c445871100360342388c21b27ee55fc388415ba64e3292068c28b148a056c99d80d094ab006cbe68020948b0c5495d923d0036534c00446df8d9a1b1434693448b730c5439585b925d21b7c27c93c30b0a2914ab78542948b0e2c18a92e926d21cac2dc86df09f21624140853d07ba1614b6993e9019229140ff8f7d270d29165ca95ba93373b540ee906a92e3) (ReplayFast.packedGroup 6 0x550a2eac2191e1d16561bc900c8ab7166425192e32d66007443f86cf0bf20a52022c1bf027232ac022804918fd12b663684331a3911860c882af23850f561678e80861b4964594868e85bb0ee4a3642db8b22087c16781f482eb135c1ea4135a1f2435c1679080825b462c61c41198baa0c3200cc215041a09fc139801904ca0b6c08c828b02ea086409a88ab025a2d8410a8219041a0a2c13f82730032006c05d940309065b1c9e382ad055e60dc71191510312060464d838c825b099416d828f219e43f487f86070a9604b421084610c5e500c43895f90f5e55a487b412d803601f49af81092f5204b449a937b05b9118687f90fd0a96433c30384210c5e21c43d7956921ee57e42298616826b0854106827f04e6006413282db02320a3c145817504321aac23086650cae60dcb398b61026a550471184a58dee17545f6413588421aac09a90cf21fa43fc9e3854b29d61e4c87844618d560854106827f04e6006413282db02322d840ba827f04e600641ec8215041a046400d828b00fa0b7468f8b7c87b34dec6d6924684cb4a14132965485b702343b3978682330f6419d85370302560a00cc27304fe0a2c0ba820d0432085403e801928964c4465e96fb11b623ac19d833d02fe1bcc08c82db0732118425682bb1332279448889e3094a271a256c9d5124628e44d58a35094b136c6614461932a26fc26d89af1382330c4864399938a28f415d89e885b7437c87790ed2b2e1ad44fc41198bb6046454e88c72bf2554208cc99102320b6c2ca82bb0492279216dc99505d2118208cc991003619cc76581e726d900660ba88ab095a09cc13f828b02ea083410c82150032500c9e388c72bf204641cc82db21bd0e6610c828b042a08340ba827f04e612b400c8ce711150b6e83b90ed219a438487384312d5d006600c82f721be43bc83b90ed219a5abc210810901c2508c5b04019803601f425283990f2e0b6c00c8e31190a222c9d882dc894b04d446395f90ab6222c34493a32b12169c97c8c02826b12942108134894b129461b8b6121f9185ebdb8b610a7d12b613f828b02ea086410a8161020e4aec9e188ab095a2a744ee84dd0d1e43e2256c2f721da2c7c87043d9867a23ac13986f52cb50b7674390df21f643fc0f6867115f22b644a48725281a238455b93d315c105d60ba827f0036041c3b393c3019105d613f820d04320a2c0ba97b70e62194c343417580360a2c10a827f2ede09cc106821901225edc655878f00d659cc210817501924f1c229940307ca12b46be84a5070a291c0cbc27b168d05d69ea801b2ede06fc8a881d127f65c5c94d8cff0bfa0f6438987372d2205d455f94b90a3e20e496d8b61061658fc506879b27a105d600d82dc82bf08fc59240bb8c2e02ec3c6815f02ea231c19383210432550469683af1a2d05d61f3817482bf057c0bac28502ea185c14581930e120c9c19081972bf211fcb42827f29d9065e1458d31032e02ec55c419780fa02ec0be820d032e33ec6818cd72d5e08646964197851634c20bac175041a01f405d817d051604e438183230df60c9c13f82850dba065c67e8d851aba337469b86b7043e0b3c5844197841a04e41918325032e34c467d8cd71a060a4416786b7166d065e1068139064a0c843e28291032e087c67b8cdf0d6e2cea3e2cd3d2a92336a0cbc325064e2c0c26b8b0082eb08346778d2104fe0a146ba95491b2d057e37d8a88817705d414580bb027206fc0c983250e120c8400d838527da0b2c445905d011657ea05dc1750c2e0a2c38186fb064a0c9c19095411a62065c0b0815f1a42340c36e86b705ee02ea0cbc6170e1a065cbdb8c4c82eb1bec0c2852502c205d43e246178e1a1bec30b8aa381da17f230bc27f070a185a54ed2e5230e4604359918482430484a3b4a918a5e14a40f69544951b10ec2724a73868e00e43a588590aa607aca49874294e314dc01083e90b75290e07c89a5a74253aa33dc43f086e3f0a28bc5512695017628b805d0cf61b3c4d2467b837e04e436486cf07d2576c33d9100934b0fa42db8bed26f525c610796868a2f258436b86cf00ba06fc09c86c908de006c8f482192bca0f7cada9399071a1164151851680bb1b2436789710dae16dc5f689a509f213cca55969109da12f400d83e907be086410795e52b1656fc97b932f11164174546805d0a3e20e441397c30fba2c1c65f49a580360fa4aed8219254d25c61f480c7070a25862db94ab0d9e4d1cb1282ca87374e8c2c594ed073524ee576900a927357d4bc8475f80ca00ac06c814118a21d7a153c19b05be0a9c19f48bf97ba4cba45ac9f7057a27aa3dec4dd2da1097612e8aa28f570e449f292d727b51e6e8c181e903ce3b1a3b2c15b16791a66320872928ad0846a4a847a80a7014c00d8e7880a7084481c805304fe425c139908d0522078414590bd0ce626c4c1489c280a7084481c803701663ea40138053212e0a0413490bd211a036464a92a8858311244d24053856a014c34c909c80a7084481c80b304f20a1c1378285212e42f48468fa90522014cb2894c484230b0484e8211050a3ea2108c211214a0b0484e8287217a09bca82908c85830b0434c82e304220fa4063821a858308448528765217a1a6413f8fa908920b023b2c2810d310b0610c90bb0d320b04134908c8d3341f417190970c63))) (q (ReplayFast.packedGroup 6 0x1c14036806f00d6060413782a68ed31a24ae58fea872b0de480980392e66409423593c30842038450c88150fda0d841ca9733204a0de480993c30842286440d87a3041a3ebc10a86ff059e3fea1b9c3b703ee0de4b99802714c60dcc904920d0a96540433988cf232e21e4aa78279238d0dce53197332786108425a922900720dcc3d0931b0eb64aa4a0880d90ed245aa1b9ca632e664f0c21084b5245200e42c783730eb21dd495480d922d61da49148269234a1e06344945e8ed309a489181e723490dce013941100aa083489190bf04760dca25ac0db004e11ac78280fa83ef4f0c1c39733278e0de421084571c8e3dfc7858f6f1f1a036c23595c30ede4aa2070c5a901c23de41df88f324320e1c9e38edf03ee407213ec4272e1107deb9983792426005490241098a421b3428240e184fa47ac1dc9219021212d48f580e123d6153480e802f087e0d5c3f4875d0fbe1e643b4820d042a024485c91cf2236018c2c881f703f2087c174906f0fc64d5c121823d00b63b7a3b4d1eb203a153448044b584fa47ac1dc921901c240742a68137120104260658edf04fa47ac1dc921901c2042480e413d8d6a18aa084c0b30d3503866f881612bf2484c06f81090842116c90f86050032032c76f8029027a1da206fc0e101be554a13ed3c304fa407422c921908ba487c3598453242600641bc83e7240a11ac25a476984fe467225ac5a9096a28dc512937308f512d62d484d90f264aec3e2427da78616a43b481370f0248641c383791dbe12d490f86b3257620dc13e8a37091205d451e8129113509f61f283db035e0f9c0da9757147628544928a09147a19cc13e483788421e4c247880b913e20923c9c175074228aa25ad205243203cc2288287096a484c4518c1108d611f42608a228f03298c2258165243e484c3c091ce8ed34f0c210838706f23b7c902876914c6112c90f92130c0a036c23583fd2ada206a3b4c3871dbe009c1bc92052786108490c87690f26487c228921301b6304423580f7098256541fd4793a43216a430f86b30f251f162d48793935a08543704769a43205143b4478181b61814220954f10e221e4409931b07fa4aa42358edf06fa48123b4c215239d1d9e1f489708d2b14f446f41218d2a048202ec6d100b919762a495428b2b00a416645838e5a1652050c65d014104ae0959422885b068c2c14315862a1da2206c349081907460eb8539154e074205dc159017610b23a1d2b516951c4e1948b068e070ca4bef46f9a83a1be234fc69f2ecd1b762a3962a8da74a14ba1469b887e1534b8788948d1f4c949fa8bcc8ca70f9c01045dba906370a18fc3b727fd042e41c92db108a0c7c3c08229021651522eac63f0db1170e36986d11ff1165634d96ba8857067c0d08914883b1084b72441babba10aca1f436d9116202a16bc2192b1502fe05f93532c750766aa080c70675010e2ed900d03b240d420e859503b240d47e4841b2066178c16b85db201a15340218ca300a207ac1d783b9204240bc20c83570b861f847cd88532a862b9c80b836d24da3df49d4441b9f92076481a85db201a010c1c58e61083607740f38f9b1fde4dec2ea8f0f041a0b14299934f075e40822eac5db201a07641de90348837176c80681d9206a106c20ec3bd1e1d106e65185db03b240d480683af20420ee48178419083612642a682d706ae1f7c40984a32052556c057926d00e23f2441b82691ffe1bc47f7832b159d106e2ed900d03b240d42a682d719460ebc81083b9205e10641ab87e90eba0e2c73092e1079e548c80b441988424ac41facc19094614f4313841d1bea144216bc5db201a00a42ca41d98bb6010c06385d505ae176c806804319460ec41dd9021205e0a5436486cf0c2a076216bc01b1cc23f247f781e70bb640340148043194640cc10c820f1e1e3ecc05a81bb00ca305c7cd83b10776408481782950d921b3c23791e905ae405c01c8bb10e86573423480d307ea108420c902885af11bc20d82d7177600822edc3850bb5185e95f93888bb702942cac01b1cc10fce0f68675267102967e4903303d602947878219206a15142f18379202e550c42888550e82217c1068e031f6640a42c897330b6640bc35c82151ffd029681980a520420ed48178617016a00940f58bb108d65ccc81440a5a0660fcc81a80b5004a07ac02182950b320de480b8bb108d24f0c1078217004223d4bb1930500ba0294b428b7324f90fce89c86168087006c73080ed206a3f240218f0f07e640cc89c9017077a16521f9c0ed206a010c7878385077a4032021c3f3070a03b481a80430bb640821f9c043204203b481a83f30bb70ebc80643f381da40d48198545003639847e481eb008640842ef8379202e550c42887411c0640a41d99733205d010e7e480ed206a006c73083e90bbe01c4021903303d615141068091042a3ecc7ff859107e60d641bc83dd202e0e94aa184ef10aa2d1481743f381da40d41f48043041a3ecc2c881bb00e202448198545003639847e481eb29c2177c651900d068a00a41dc902f02aa057432990172a86176c2a9885110b20f1442387410fce0e94a7c835709460fcc814465380e20f3c00383a525a6128c29b951125e1010e1bf838500e203b481a900d077240bc2c483dd07ca0e9493684a30085185e1bc90168bb715240f5957724ea) (q (ReplayFast.packedGroup 6 0x1da42c78fa8898313042f185792d5e0e147ec4579870a3eba111c2230f610a66140827f008619ac30381bd041a15e49e1838f05421ad42a582b50f0212f43c996af0c5e3e946348871068a1ebc40983f51f5657b4ab4955b29e212649ff92e1258220ac1e7858d0f763e9c423855905311e4e13f8281008610f413f8281054215e4106866b0f024f0c3c684188f034f0c0218b1b2d5e3eb41dc8fa48cd715e49e1827f04d23f3c33583b91fad19ae13f828104d215e49e18fcf0cd63ed49a7820d1f3e16440dd834518e201c47e8878107ea3f523c0c26904fe31c4140804305421ad42a586052e121da443885df0bc6211c7ec85510b3a0fdcc3a85428cd710f4021457988420a84140827f0086083433587932d5e15e463487811f5d1e4e13f82690502010c1508421041a19ac35a8f9f1fb216443c9978910c2218c315866500e20a0413f838524da5e3497083dd1b591e4e63887818bbe1674960838524d919ae134820d08420a84140827f008619ac260c4c11f6919ae134820d08420a0413f804305421ad42f185791f3e1644bc4886110c65a6a2bcc42100e21ad42a586072d5e18bc3b488710b1a1d0440992c125a61264aad8fab094612c4204840b1f5a008c1dc80311f4a0de49c4951f1f4d0a86140827f0086152c13c82691f9a006c72985791fea0a847fd866b1fe20d642108fb903d6178c3378bcf29d51da62a58da70c5d19ae7298fb903d6178c5da42a18cd609e413f85791fea006c7298281008609a47e6854b041a3e8c2c883851fe20ee47fc82a106fe3fca150cc7d00e23f449a783f700723fc40218607037a5b6ca2d87df0e82204c0c7951f14323e542c58ff70a6617ec1ee84a3054251322bcc27f04f2006c7298281008609a47e686070af20ebc1c28ff08af31da47fd8fb90bc607ac1bc93c31fe6108433785530af11da61d78ff08cd709fc13c866b0cce3fc2335c3870cd5063e1a3818e8cd719ac2d496668cd709e413f87690cd63fc23b4c76904f209fc77f8e5304d23f341db8ff50f020efc7fc478180f21694a8683590e9a250c6d592e308420f1424c8ff72b26037414792c9249e3fca3b4c27904fe3bfc13481fb076e29d47fa46a9870a3fea335c27904fe199e1de8efe8c7f18bc9d3889c8c63397c7538ef510863b5214fc29f2545171e28084fd11a618fc02e8ca082f3219496d87b902f108a62e082288b5f0b1440645178622086a260d6af1f390e561ca801b1c9d0e5653180432e663f0430293c308420de41c28fbd1f8a380c33785472a4e1fc21bed5c50aed0d46012800b81ea1dcc3b887610eaa01540058086869709f41df834b06f2298c905434b84fa0de41df837d06960d449e3920a86970d2c1bc83871db10d2e1a583bf06f2482cb99920886fb0de4906434b886a51f4052838f069601fc1bc826f238d0d461bc9012869703740de86050a960d2c01283bf06e65e7c95495010b2e4ae4ad0876f0cd6199c2d786ad063a1e6440988472fea4ffc09087d1266e171c426427da78610842608f7f0d523cf41a88395278e298c7858f8d0a9609f47b7837d1c8e009c1b995011eb619cc13c8f4c84fb152c06e81bd0696286459f846b1036205c4098f1517b61de4438828f255209f472385af0a2e14d21cad3c30d523cf41a884c11efe10842d48f8506f20e1c7b78e471432204c43883951f1a118c31894888d531da43c086a924c91e065318f8d0d6a1e023b4c76924c51e061378f5a8ed313047bf93c308421aa49e38a631e163e3406d854b0c0a11ac1a983fc8d5313049e185a9070e391c3548395a4be3c2c01383948d532d049e146318ce609fc7a644c1a78610842d484532e6611447858f851f1a1acc2a583871c8e009c260845104d23e347a686890ce628f4137890689833e3478585971e7912d61b3852f253d0e56210845708a23e14524838701b611ac7238c1109821364beb83fa86a3181c3048f8d08a23dfa070c3792a464832052c0e1076e0ecc0528f85042a029407083b3075e47e41bc920b070e3bac9e184210b5253741a8902b004e0e549118451245e1b842a586b5096a165c13491708b2f036430394c6896b48bc8d486890ce628f21cad3c3084212d21a8c3b3075e47e41c38eeb06f2482c01c93c30842497c229922f2446152c35a860508d60d443a0881306c20e441fc40a581c20edc1d780a51ece08548de80612012006406580cd04fe3b4c19d91090b2e463a030c0e1075e0edc7b38215237a16a410690a70c62463c03083950d5616c413a915508da0b3c8f9844d244a2cd4884965716b60cac5a44395a31e0834853910906560e54167827522a90e5698e889905d9018607083af076e3d9c10a83950c62463c88480611da6079c9008781231d018688491bd041a429c900918f00c22f049ab906880c3442419586b50f3e1f2c178813719560182318c281237a0834853920108b209a48aa445981b2181c92e4395875e0edc7b3821501963b4c10683950502442422c91bc872b44240658ed3237a16a41ca84598c62463a1cad201088209a4354437381b653bcaa740a581c20edc0fb8a63014a4f0c210845908960e1c1bc8e5d1dca3bcc76c80db08d6570c438954f042a3b1a052d3c701c20edc0fb8a6306e6325c052973306f24094809846b072a3f64134876908f62ffc23e86f50dfa) (ReplayFast.packedGroup 6 0xd246d28d7d083e423c78c903b2102431463190af04f6034c0de8555006e151c53981b883ef0b2c1478a7703de41d45e49086832f5794164930525fe05c437a8f8f090235f40f79080828f065c03c802704f209a410c820f070a3c6c84890a32106050405a80d9195e03f43b98761010e00840318067028e014a0cbc079004e086414c8385032e09a414082d9069e3cf40a0806503ed0d3e29880270c0e0b3c7c68f770282019405a89de85b344c430390d8832f065c10c8299837601e413c826905020e147ad91df228e019406c802706f2471c1a380391825065e03c802704d2065c10c83851e7a050403290d903ef02d404387630eea4f0c21080f8832f01e401380d9059e095c3da931b195e03ea042c0ed052901e60fb8279010a01e410782190592006c01d828104fe235c01083e91a36562c95388a917761d9c47a98612e165b7c1ae95351afa36947fc81971f8507de042807900760a0446b81498b324be49e1976311420a5203cc08500360b1401d8079050209fc13c8269206207dc14c80432062151c72f8ffd1fb619947e381eb0292407c1be82cf069d05268188e5f1f8e07ac02185470cca052416c437da062397c7e381eb0a8e181c65c834f9f62083416ccf0d004a02d4150837920290a8601c8ba28533154c2aa9015249e3e620a4cffd1fb608347d882cf00860d6436988ef02922b2c35b902c83ef0a0413f804300f209a47ed8607010a006c72f86650532402a05bc547016d0216140827f008601e413480851fb6181c0fb8e5f007640c41508fc706f24f0c0f59015084219bc6b442a1854209fc0fb8079010a397c01d903104f23ff41348fdb0502010c8058029041a3f1c7d881eb059e0b6480f86d3069d0b667d880430b261e043ef95ad25d90a86140827f008601e401d8085206207dc72f8c9d1e1a3f1c0f580b5008e19bc4a44149a78610842a39733204e57b43379280816f1adc221863e810b00841f480c704321d9c134820f04f207dcac582d907ce09fc68d83e900760a0402193c306ba02148158ffb1e163f647d78fc50d6e273c46582cf260a29b2042c379041e562c16c83e72bca346c1f482a106fa021452f92ff0dea12040f7408588420f9c1ef8d1b07d202cc9bc8405023a19bc0f7871515ea2b8455b8745016e11a41d08a4b02920f2c0428bb086fb0df419c435d87d22584b99829514e20d721bec405069f19bc56443399482574453442a19f723ed47ce8395059e22dc49941f7870e00ec03c828104fe010c13c826911ae3f6c7fe9031201626ec303866f2b5a53ac9988871005a1ebc7869267041a3ec201dc03b070a235a01dc27f00f200ec1bf9014807701e413f82691fb60a04021803b204e109c50c846b167e205c5ed8f990fca0a3c46a8e5f28b607da01dc38507160a0403c827f201600ec13c8585008609a47ed8c9d1ffa397ca2d85fb0be61f7c35e85430b1a1e047d885a5041a368201dc28104fe010c03c82691fb6181c01d86650036397c0fb8299ab5a5c5201dc27f00f200ec1c58e5e807701e413f937b1f32162c2af85511b5a0a041348fdb04f240547fe803b03ef0e14805403b80760d1c0218607037a153cad6945b167e1f7c3f290270e82211c4318363072618bc1e2901f0d6e0e8c251902c80f301e41de827f04d20a6477d80790502010c15081f71dee10f4b5741f784fe09a414c8efb00f20d5419c81f70502010c15086b52afe0d3c250844309463c221a7c4990086152c31788711026556c78384a307723c2203cc33903ee0a64140827f00860a8435a826900f23c0477d86391dee0de41c3874d27863c0c71783c5070a108401c834f1e1501e600d8339050209fc02182a10d6a152c03c8e551c9e0de49e18e57070a108472e862f0cde154c2f1837c80f3130403c878d067207dc150828104fe010c13c82690812575c3a6957f194e40047dd8789227240242b086a307ee0f749bd44098f1a1ad47d283bf088a0b3cb579007026e5664210939101a6128c65896b309fa140c39686bc80f306f419c828104fe010c15086b50a9618e41bc93c3070a1084317887310c6214c03c8fa71f5e0d1c33785530aee16b429a4079850209fc021854b06720a8435a93c3084218bc438881303ee09e413480792afe29d43c484992ab615e4204840b19024d6a2bccfc1202244e481244c184d201fa19cc299050209fc02182690c0e0ce20fbc29904fe16a46d08299050209fc02182a10d6a130430385790b1e010c9e184210ed20ecc1db8ef91e12178c1c281f68af30a0413f80430542130430386b5070a0de42bc4639995e5aba2bcc54b203a3efc80785e30aa61b74337837c89830a6413f8269067301fc77d4299850209fc02182a10d6a09a414c863906725ccc9e1820d084213042bc8fd31faa163c302876886730a64140827f00860a8413c8269067208344a087930b225abc21082cf0c0e1ad42a587810f8e217443882ed2f1218a419485df0cca25942c58551197227c47df9019048e48945f447939f520ebc7d2433985320a0413f8043054209a40528941041a181c35a854b0f26400c7d2926f059e1e0465c885d10e20ce4bc44793875e3ea42c8878110ba55f4bc447818f321ebc335c60722dd18e6140829904fe010c15082690c724f0c210820d098215e47e983b31fad15e635a86072d5e)))) (q (q (ReplayFast.packedGroup 6 0x7e41008269229a00e414080af021a09e489f86b500c2014c03c88ff041a422c1fb8441079650440ee8245049241442b0937b1aae0b245bf43f780721ad4013844100aa0f2e3a987590f16218c1b2862b20a219949bd437383f209a403c8281015e09e489f810d016201840298d070d6a11045104365807215640ee95b283f301e40138269050202bc086854b00c2014c13c835508920d5c3f2882103f20d941b9855f1202124c24781370cca14642c58d0701622a2c282914486e734ec69f8449004e152c1ab87e510421f7c3a0914100720d84a7b85c50a5e155c1dc81470d5e1ab44268901091e210434d819f0a3d0d9603c8269050202bc2248027021a152c1ab87df102607e4549874100c21ad4b6e81470cca14c4297820129ee45741de8f370fc60ebc1dc85df22b6457c1b1cdad183108061bf806083f301841bf8269050202bc03c8449004e04342a583570fd21d743bc827912024aa434d971928f6034ca0881f922820804799820d2112433c2c886de840309a413c8079004e0a04057810d0a96240434d971908920d5c3f4877928f64aa4069875d282207e405a90ce83f302cc09b846904d20a040578079089204342a583570fbe1d041aa86b5028a05040a3852f0bfe07e479c8f3b1e6e107c99e836309ce0f1405883ec83f309a414080af00f2112408686b5028e14c4059820d012201c43f1824904010436029826900c204341c29156821b09a414080af0a9e01e400d805304d23a9c14080af088209e4a2d937112021f7c3f4800d026e0f2c3cc875d2822225410680b32126436c048823b00e222148b2406184d20a04057801b00a601e413c836500c245dc75385470c72455c224889d0fbe1fa43f287990ef2218c410866f12024aa4ace96dd092e0f2c23a80110a6208340fc909280c30fdc1b28269050202bc00d807900c24f0cb99837908420dcc75088bb1d3a036caa7846b02190dce03093c308420de41b2973304d20a0405783f70d6a152c03c80270afe0dcc6a68d4b22ba19bc01c862b267221c443c81eb0e824c6c3ad94f92aee493407c805508e204fc0a0896686e709a414080af06e601e22bfc37322d501861348281015e0fdc35a83650036014c03c827f0afe3a946a99155004e1784332804700c20ef479e40619aa602bc35a854b00c201c404881370b5a4a648b545e1adba45522bfc269050202bc1fb86b506ca006c029807904fe15fc74d8be50ace178402386652db9178674d802f17ca02bc35a854b075e3a7c0388091026e16b494c8ea08b5b057403884a318320fd4313853d116515fe1348281015e19bc1348281015e0fdc35a85ad0a9643440f585e30afe215c42a886310be18a429897888b5b09a414080af00f216b41fbc36504d20a04057801b00a601e413c91491a7e451c74c8d3b0a960fdc89f863f0892009c2a583570fca208443186af0cde2404ace84970a5e1804a48849b0bc220e21fbc0272e660fdc8a1463f80f2006c13482791d32009c14080af00a645242a59147089218fc1ab852f0fc2214c6bc90ce86cb09a4029827906ca45248a391450dba0ee489f46dd80f2006c13482791d32009c14080af00a645242a58379228219bc99c81eb219d0d961348281015e014c1b286b70d6a45ca1b2c26900f2014c00d8281015e0d9438a93c306f2108436e8ea70ace19bc106862b1d0639c443a85e30b22217cbc446dd84d20a04057854700f2009c33786dd22be4ce40f590d68e2b353c36e91528e0f1c1c74d4365a2e245dc75280270a96051435b84471202455412683790ede1dcc3b8931b22c21d04419885f0eaa21e401c9523253e18ac02a85310a5e0d8c1b284890b662a3412487aa8dbb1adc223866f0c564e841264639ae66151c01383f722d916b635a8d4e8b4b110401385968b1b019c22080392b3d16166b794e28af31ebca7144c183d644ca063c5470882031a250c2cf00d21bfa221c1411efe3e2c1b98f8c881310240a281411f0d10267ae814323b110167628e990d66181c3b443f78cde54021e5d14902823cfa1cad1d7245e1ad4916439381b64d521bec60727810d760158027005e38f21a7c54b0a9e46fa19cca1d141627f44648a1a85b32c5456d823b12e50a660d08cf284f7471c33791c883ef050401580d90c0e0b3c97d80fc83730364015814129fa51d407e4197ad5e05c622c91ec818f19bc521405380a601e413c8269050209fc10c820f00420fa400d8d1b2b161d9c063838527860de447a835d26f205c452f8e911d2a39bc7438e831d1e151c16786b7258505c6af282c9260a4bfc0b886f51f1e12046be81ef1d1d05266a2813880a7014c46b41478e924bb2029c05303e2051c2b7805104f209a4140827f043200841f48d1b2b1657949e188f506f222a43b3835d02920b2498292ff02e21bd47c784811afa07bc45b81350671052614081470ade086402880212b1609e413f8d1b11ea0d743b383e9164e22dc0a482cb14ee09aa0a4c281028e15bc10c80510042562c13c827f1a3623d41ae8bbb0ece0de495383e90166014c03c826902926184b8595352dbe36946be911121ae43e48228f2b068e1d7a029c1470ade01e4013805104f209a4140827f0432083c01083e9254e346cac595e5278623d41bc876717760d74231819703ee052420a98612e16014ca9a952f2dbe) (q (ReplayFast.packedGroup 6 0x20c081827900f201840009505004e036495492b90ee20a3c3aa805b00aa070c018977320c1088e1c991b8832b079450b41458206014c13c8269050209fcb4c410380f20004030805304f20e14081951723b9040e1c28102818f0004030805300f209e406381452a2e0e148ee414584f2014c06391bf00c2541403c40c7828a0e1406381370a96018403c8001004e036413c828104fe09ec177837f0f5e53141478385004e03640de823104460652177c0d90cca5b6c4d280fa8447009c11187592db6540a13dc76f2db603ea118d5051ea5088e05983e926f6418c02a4195812232ac03180712ee61034831873e831f0004030951700f105160a28103a78610842a5806100f20004013827902061acc2cb410386f24f0c210951723ae040c06c91c72552565450c414580c201e4a82827900f20184000810daa2e46f2081d73323a9031e08181f10b2204342a580610c0e01e4000802701b206f413c828104fe031c1c2837f2db646d40a293c101fa0d1c147876f108e063c2a890610b1617cc29940c78a9601e4000802700c2036413c8281018e4f0c1bc84210e3603f4359876f263621e4a75881319a2065413d973314324752063c10d00c201e413c80c7237907e61e792d2828b1994b6d8a42821b152c4808078820701e4081854b00f20004013806101b209e4086871b01fa1acc3b7931b102621e40a28cd103f2083485090a32e660dec84f8a19213507e67ac8f5b2e660dec7ab8a191ea9051613c8f53041a4262086c44100f1040e2a589008003018400d805300f209e414080011dea3b243038103021a39fc16794e30f6a1ebc40c87e710e20b0476a93c32e6610847738a192b3a3b6c1bd8ef0821b09e4029801b00023b2403c8269050209fc0fc863127860514210810d1de107e60a0820d1c91051608180610502014c00d80011dea181c13c8ec900f25ccc1068ee71c9250dc9d0959c821b040c13c805300360004764807900c20364134828104fe0834724802b028203f4318876f2e660dec4098ee714323b6a081c27900a6006c0008ec905023bd4030807904d209fc7768447028a1adc3188103041a39241b98547070a3bc2081c27900a6006c76482811dea018403c82011cfd0006030801b00f209e4134828104fe0004765854b02064f0c210810d1d8a1acc0fc820d1cea3a1c2c884050bc6088a0fcce3b26f200ac38d410d82064f0c2108281003609e40008ecb00c201e425e97331d8604340f8820d1c7607e4111c3851d8d07e6303959d10e21ebc40994e32ab60edc090410d800209e400d81032e663b0c9e1842100c20a04765860700f239d40868ec71792567414788711026134c50c85551d7e493c733410d800209e400d81032e663b0c9e1842105023b2c2a5806104d20dec75f8a19167e11ac4098e6717b621c42b0828f29d61fdc332937b1bbe08c2081c281003609e40008ecb00c201e4a828ebc8003018400d805300f209e413f810d03f2181c2a586b5028e040c0008e3d02820dcc22284471cee3b44385863280031ad42a5860727865ccc21093792d5e18bc1b9871b10e238cc722800107661d04720838506f21d34723951b1c7d040e03c81f900c2181c35a8147021a006c0818145041a088c9e1973308425abc73d422384463b420a3c02f0892051a111c20d0f1a39dcb57845908420fd4766410383f21ad4030801b00f2210c081820d1cee08061678584820707e435a854b00c2181c086801b00a601e413c8269050209fc9e19733041a108408186e12d5e18bc73d887110f616143d787cf298a0bc41d9828f065239e4165820126fa0bfc327420194a65edc12383e9155107e6086807900c2036400d8281040207e411193c32e6608342108eef1d02051435c82ef0f8e1f343cc931b0dfe000c07e42239dae088c09b81451dde0ebc771807109460e941ef809084473b5c2a680d9087e2302100ce4b04025ccc1de8ed68403392c1df8eee83f3018400d828104010436140801b04d222ec030807903f204349e1842106c6088c2a596af0c5e21c443988751026214c42f8373079608347378e7d0bc619bcbc4852d0aed0f2e03081f9021a4f0c210801b1c8628641bc8e3e86e700ac0a0871a844707e408693c308420a0400d8269117601e403080d91de63ba41118e4b005605041b942238a8a01e403080d900360a041068e951d02178c16785910446095a1b1c1f9021a4f0c2108281003609a445d807900c2036435a8ee90796095c3da881906c50f2e35a93c3084201e403080d900360a0416782e91d020834725802b06e703f43b7881306c728641bc8edc821b0a0400d8269117601e403080d900a609fc4dd8e59021a1ad476b802f06ae23043ef82e929d10436140801b04fe396413488bb00f2018406c810d1dae3ba401783570fbe1ebc40982572ab60b3c24c8e81075e55fc771410d8502006c13f8e5904d222ec030810d00f107e6140801b04d222ec030807904fe0e1472c83630d6a07e21b1c07900c2036400d82811dae00bc2a6835711821f7c0a087af1c96095c100c20d07a907e62a5810dad5e18bc43c87e705823b3c73b947d041a38f2030c01b00a601e413c82690502018408681f910de0e140578e9b005e11242b396dd028e199429888bb0fc60ebc38385df06c63a7a0fcc061070a07e413490d106e6) (ReplayFast.packedGroup 6 0x2af42f18066816f05143c640b18002006c09c81bf064e0c8406492a72a8101fe09f813906460c94190807f016201f4106817d19ae33ec00082cf19fa0a444ec8aba816301fc3c680c72e0501fe03f878d06460c9c05880b725fa145205bc0b1016e01fc0c28327020502c609f813906460c9c190807d041a05f4000818f0162087caa48d37059e2abc58282451299063e193832102e30fa4593413f80fe04e419283271a0604fc03e820d02fa337c69e8001043e35740ed8291155904fe03f8d9d1a061e340c28327016e30cc1de8da30bee0762081c0ed03b1031e05b80208163000466d80c719b901fe0588215016e040c063821704de309c03f8d54820700043c682171859031e09c8325064e0c840ed8291157a2aac49b40b18162031c10a8c20818f1e3403e97030bee1e341dd83b11a42345c36b8294816f006c95340b18f1a02c403e82171c3d02c610a8c5280f300dc01485490aaa15f2033c1392aba3552030d50b1935014e2b08f4880172f0c5f3400180f2018406c8001018e002c058805305d255c4a714053828a04fc00580790002009c0308053031e02dc8f284412b42040c0338f68816f063c063800b01621adc09f80b7000201e403080d900a60dec0b8820d1ee2444c05a8350831f000401c8145027e02dc0058079004e018406c8053070a442c22092a92b421dc408187551ed202d402a40b1816e0e140584171a786108401380d9255256843b782cf102642c48618a192e664302058c18f00a6051409f910b01621e3405b800b018e018403c827904d209fc09b893b02e2083408190a90116538c22c87b123da1f242ce83a70da60bb49e98712831f014c0a2813f221602c405b800b018e01e4000802700c203640de801b04f2063c1068f69016a06e41ef837f0e9a47948f6840d0b1906e688581b902b602e49bd899b124d06e64a5864f13360b249bd40b1828a04fc05b800b018e0004030805300f209e4140827f07d205c40c7820d1ed202d40588d070882260a0c7c201215105c609b893b041a0244854807102e10516063800b00f2018400080270892153cab1413f80f20184000800b0a96031c35a85a482430fa44e040fd8d6a080205bc0790002002c0309517018e002c07e86b500c2181c03c81470242031c00580fd016e018403c813f2212538c3d8885f0f921e7435a854b041a0bb485385910b6609040fa413f824202dc0638061059e08348534121818e002c07e86b50a96018403c8001004e4f0c210859681fb02dc00580c700f200040308053041a03f41679517218d03f607e93c30842018400580790002009cad040fd8016018403c80fd0242538c3da87e705810486030800b0c0e031c03c814705d2210a07ec05300c2002c00080fd00f1040e063806100a60b3c10690a8816f014c090807900c20004063800b02060a044dd80b701fb545c8ff406780f2031c0a0800b0002009c03080d9037a014c0fb837d01fa42a41478775194e493c8f6906b0692019c01b8746816f02dc0a080d90892230205bc607004e03647c58f69089202dc4608357028e04fc3ef86b10efe15e2090c0530502040c4dd80610016181c063800100f21ad409081472a2e3d9a090c6b508820dca081c07900c2002c081854b278610840008027018e1ad42cb4103801601e400080612a2e040cb9980c7000201e403080d900a60a047c584430241040e9e184210016031c03c8001004e018406c805304f2102408186b70e36151c7c5812186a202d48974103aa2e48b2070c2b3128d002e03c8001028a0484063806100360a0413f80e1070a009c06c81bd0f1a4434005820d21560b3c081876f049a03ec8fe841923de0d2425080690f421e7c3a587b3006200dc129906d051e5dca081c591059e1e643d782db03ea094c081906c8017009c7b58a7b0282002a070c14502420a040709201221a178c00081eb00a627041f294e101622284b7240e180f2018406c8001004e4f0c21080fb0ee21d543b78799018e0a041bc818f041a06e4864920d01c244c41678591007207d411d805483731dc4429876f0f5e06e48599115059e35e4297825683731dc43aa88530ede1ebc3a087990aa655dca918d79210e0b3c2c884a10371063e1bc807900c2036400080272786108407d87710eaa1dbc3a080c7037a0a040e18141031e0d4405a9131222a0d1c01c95770e7e0f14033874d223d070e7c68f731e6207aca9141b983ea0cdc129418f81b2009c9e1842101f61dbc0de814103720d4485983470072020439f4145824201e4000802700c20364029828124064f0c21080fb0ee21d541c2923106f2483c26095228243031c03c8001004e018406c8053050209fc1aa81212b5a4dc407d85290a4e1dbc3a087af04ae0b3c865820d0a821d3465383c52aea483a090c54d00f20184086c0d914c9040e10e828f0fed031e13c80530502031c8f081032382153403c806101b209fcb6d937082070de49e1842104f20a0406380790002009c03080d9239203ec3b887552a460e148ef81eb21fd031e13c807900c2040ca82818f237a0dfc0e1838f021a09e403c80610002031c0818053069e0514a82802701b206f4140827f236a0d1c01c96db0e36567c35980652b4246ec09090990e16088a0e1c10304f2031c9208144821b09e403c80610002040ca82810d018e))) (q (ReplayFast.packedGroup 6 0x24d4a3f8dbf25de60dc02681cf04e609d42a1868907ce05f409a838508cd05f633285052b1250fc2108b610b4e3a1c8798fb9163a009c34790f6826b4f0cb518a9a818f070c0de801b011e083410c821500024f2417b80c702fa0c3414582750c864f0c4ee84dd22423a3c8948135244a07b44d9417d800202de64880b6818f00049e48215043206f40e182f702fa083406385330fee15846a4417d861a0a2c32193c313ba137433d9106818f0e1403381bd0002023c0e183e70a0a190ca1f8587042a171c35193c92d22006c25e820d2b7e15bc17b821907d2031406683df2e8248540638189038e05f48cd8680838f169c25d94cf2a75070e0de8219042a1d920dec08f0116083410c821500024f2444581d90386071c0de81df011600049e4888b042a0864106808f03b2070c0e381bd097a0a8c8c5947f07d236cc00d807d04ea096c241921525de0f9c026937b03725a4455f91930a864c042d3883b071e2014b2683c283bf222c8c5801b306e061c155848322a2298c1c641dba4424faa0ecc20d042a000412c8264838f0fa46d9807d07ce5a4455f8f3529724c0441f8869038e16c487e8a590bcd071e4e288b5301a26b4aaf8b808387000404593c91116462ca3f83e9041a070cc1b870527d62c9a0e1c88b04b62c8c59341bd84320854000940328a261f20dcc5690825064e5f19438831f0bdc17489d9168d05f696983cd14ce2d7cb98941682af18ec2a1414989b60c12095c12b04c22c8a0a2c0012df502663958098825b0e34240847b0896114c2ed40658036019205cc21b2a1a22c203cc1370121019603c80b903d2019205cc0b900f239b40ed8064817301e40f3806480f301e403281ed03c2412a03cce631d22078c032c00120b900ee000828c806f00dc7f886a91f7200dc7f880651ffa178c01d8e5303d601e477f913902f901e60328ffd0a8a00dc7f88379278608347f98fa3068e550c0dd859110a221540a2874110be3fe470185b31fee1acc2288042807700dc1c38ff0806f00ec7298079006e4d5a03ccfb900ca3ff403c8ffb0bc63e540ef854d01723e8caec88510f321e2c5fb40b980ca3ff41de820d1dfd01e601d838b1ca500ee0008065006e0d540288fb900763ff41de8eff07723fe41d78ff5269e01c4378806700e202440aa815d041a01e4022802322d2128c05c95412546538492840b9a4fa4f4c0c883a701e214dc12d81d680773ee40288355006e01947fe83b9075e0ef47fc8ff51dfe01c49a7820d012202e40ae815500761bc403c8061008a14cc92a8dab183624d412d84ef18cd01e6b9180c92a8100de0a48ff100ca3ff403c8043006e3fec7dc85e30036394c0f58bb4806f01947fe81491fe2199c01b807902923fc40328ffd0116023c1dc83af1ff23fd47e88ca107ce559a01bc0670036394c03c804300ca3ff40a48ff10a9a0fa4059937b1f2a00dc7dc81dd077a54e41dc83af1dfe10842188ff91fea0fd47fb40799f7201e40968ffb0036394c1f4937b1f2a00dc0ee801b1ca605247f880b300ca3ff42a683e7083a54e2096c06702923fc405980651ffa006c7299381025a3bfc045820d1f723e8cb0b8157075e3fcc7ca8ff513c22dd41e792e1018a03347c08ca8825b01947fe8149077a3fc203cc6650c3e01947fe81491fe21534059800104ea4a2431b818f1ff6006c729938103da0a8403c8ff31f2a15ac9d4924f2dce081c096418f80ce05247f8867d0cf201947fe953b1b0608120a4c1490d51061e1f4818587b2222a0bec3791fe505260328ffd02923bfc1df8ff906f25ccc7f98ff700ca3ff45318013008505260328ffd0a8a02cc1bc80cb1f723fcc72985e303d6154caa34087ac061972032c01b1ca601947dc81e700023f7a032c0210036394c0a48ff30072086477f8025041e3e8c03280b300ae1d4c3ac87570eba1d0443187610fd2216c043817d27860e142108ffb1c063fdc22584511ff2010c271866f24d105f601082191dfe006c72983e91fe2343c1dd945b052a170c02141498042086400d8eff1ca60fa47dc837f06f23fec7f88d0f03d60eec14a86ab0b86311c02141458aa6298cb9980431fee151c302953d1c0504fe12593b282731b5cbc5410d930616c44bf410380ce1b8a063c38b127902de1f385048163090c04a964280ff10ac1e440678e12000437d80b70d1602c403f870d030a0c9c190852500ce07bc397968480cf019c1bc941c816f019c00093c30162064c37d81850e120e241bd847909021494306963e81630004033807f03261c24193832127865ccc306847f016211e4b1f83e707ca5502058c38700cd01fe03f800119f901fe15a918900fe0ad4a76407f80fe349403382b502720c941c4827508f25ab467d407f80fe33ec13a807f19f609cc63683171a3a04e40f185551a6219c43028435030d01fe09c82910ade0ad437d83250e121a2c33a89e680cf019c0588139016e33f40be8cfb052201fc0f18325136102c603380b11a620a2c03380b11a6209d467d807f0f1a15240868c6c81631e340168067016e33f403f85490272071c14b8cfb10b20c5c13987e7095a0d5a033c00100ce02c403f856f0e1a1bec1938321043217f4aa04067816201f40be820d00fe15bc3c680b307d2085404782190036019c0a48bee80cf04e40ef8323064a0c9c19087132e0a) (q (ReplayFast.packedGroup 6 0x7e41d3850d0a1219bc24a88250eba378c68643a783d634321cbc50d0a125f2c247439386f20dfc6e0437786c6302a195c0cf06fe0dcc19583bd1c410dce21e81f8865707e4016810485270ef4704427b887a04120ddc361007230220bdcce32f5e36d209ccc2b06c10416286850906ed033e10c80cf020a16641bc838700420f7c1f395e5033a0ea42404105819e07e410c83870a1e142c284802107be0de41f395e52b162e440ce93671b92093c20a840f23d22e14bdc8b9a819f235c082817b03f206ec13d8393005a0ec40678df31ad607a4338854f25da4cc43f0852f24d5033e0678393037607e40828217005a09ec46b850d0a12166414981391b3e19c424695c725d90a4e6bd837d1ace0f3c1d184a3279e35c209cc0cf03f204140dd83930a9e09ec0bd832b02720dcc70297a30c0a204c14943738556113c1b98c988273166406781f9020a0e4c13d88d702f607a43388139072e0e9c6ea84a306ea0e8a1d3d7a30c0a204c89b4397879e0e8c3448396819f0e4c0dd817b03f2041410b83b1077609ec46b8d991c2235dc6f6832b03d219c42cc81391bb20f3c1d18397019e17742dd43978a1e14245c38b9b2bfa2d9a1c9c21703f205ec08288d71ac23634195827b1b8219c40f4850b0a121a2457a8af115b257f4574427b8432041413d41bb820a086413d81ba85e30ea4a5d427b8a1e142c284802100360f7c1bf83e72bca06745c2962d172106ee10c88d7185e07e4287850918aa19c401083df07ce1a245cd4139a9e63192082c8d702f607e410c843d072630ec2108d61042e363419581bb026e020c287820f020a141428183432b5624ac1f18a6e820b143c28585b7027209ec0828b6307c625b213dc50d0a1225bc13d8b70837707e40bd843d1ac20e4c0dd82bf884e36e20ddc20f19c606ec21082171b1a0cac15592251b6a0d24bd7859310021ffc3d187bf0f6e0bc44428bc10cd6188c3108625043a32ec6a1878705a6154414782bf27fa079c5fa439383f210f4bd942f18f9e085c6c6832b05e105ee0bd802086fb4bb41bdd2a118c90dde5f892ec86e719cc28685090282202c2484365906a13920bdc219042e308c1078cd90b520d9468c97af0b2620043fc87a30fda372c1f4850f02f61b9c286850907ce0f7c5cc83b12e9e343495283791a210d9668283e90a1e14242cc8295153e00241f383df17962a048bf8b6486a35b6456a823b16210c56bca80db269107e60fc8e2b01da07e4715850f0a1614241078021042e0dd41f38da9172256ac5a783510b320a5454f83150ada2d921a8c1f91c5600841f38375033a0864630820f1bfa0ec41da8dcd1c360de4b998e4c83f30d440fc8381181d07e61a883791b9a0dcc1a883651bfa0de46e68ca703f10d961a883af06f237321a8cde506a2303c1c38dcd06ca0dce1de8c6086cb0d4460780cb0032010c1b287df0e8231941c58e2486cb00bc2a68357075e0ee421084331bfa386c0338e0c86a30d946308373075e0d446fe43738a1e143401c83610e8221446e683851c4a154c6bc8d3286cb0ef46e683851c4a44e469943638a1e1434bc7435186aa01c410683b91c3607e460780cb0032024402182b3026e00bc706843301b65f5cbca41f99a660ee470d8cf90a9a01c49a78351012202cc1f493eb019a0d8c6f283cf03f212ac29b8207000e3e041bb43638052143c28680392c2e0d8471287f50ea21d741b2805719a6079c2dc8d8686a30d5409b816100860acc45e8e0c869f18cc0f682f4867f0fa450283e9056e279217ac0a52c01049e09382f502d50cde2a083b7077a109c8f343278e6e17f2051cb0d014622ba164c2c92df50c96bbb806486474f0c1c64321856a512a18cc56f00c906ce4e680a3937227f4051801b2d1a0c841889679041e06cc1918699063106ceb3c801b041a06ca191d679041e0f7c3a693c3041a0004b0743218146006cb4683e714360fa450e89b913fa091c51089a1062f0bac47443058046104425b42ff8e2e52ba177c2f9100d0a66390867705310bb68d98fed22763ae4a8b91ae85b72b745738acf11c224fa033c06707e90a7e033829e8567019c2d640df80ce037a153c067054d0aae033855a8543019c49c429780ce1c42108c0670421072e03381ca808f019c023428d80ce17c213dc0672e4109e60338c7e84cb019c2cf425780ce5082073c06701cd094e033859c8463019c612422b80ce360a111c06724b5087e0338e0e840f019c93d420580ce4a8a100c06716b1001e033800683ef019c2b141f580ce1c020f7c0670d79077e033868c83b3019c30a41cf80ce14420e3c06709fd070e0338396837b019c19f419b80ce066a0d1d49708065ce20c7c067029e5de40ac800682fb019c1158580829b019c2d1413589b6068ca4892d90299031e033965f0d7902f60d2824b0b7e025c05e8ce0809b00049e4820d011e06f402680c703860f9c2828643000250fc9f58170818f01340de808f0116083410c821500024f241f496fd018e04d413081db02e104d600d83e9000204d414580c502fa0744bd4818f094a4faa0c7c2f714be1fdc0c784e3072a60ac69a91d882fb56fc0b8413587d204d401d863703b62c9a09ac27505a6118c9e19190818f000432b893525de0724593404d837a006c047808b041a086410a80012792070c06386572316) (ReplayFast.packedGroup 6 0x5a45d98985035a5d445b843658376001c01f838706f20e149e1842108a20d945eb8bf918025e6c13d436586ca04141bbd79f1ba90d9601280070a1614346438c99191e17641b2852918e60fcc136c26d18f10dce21d810486cb143c28580dd25920d4e1bc8c8685830e849e142bfa4be36ba07ec36301f909ee6328363181100fe01f81bb182907e629397dd103906ee145800680f3182406e8400807f01e401f8c3a832f15241ab407980f2108400384511896036cbca881b0ef20e1c5e9802701f501e601f93c3187500fe21f803f187601e45e98381187e0e2c62a816386f65172067c5ab0a4206f203cc03f187614342848105187e123c41087e5113a0dfc62a403f870e0de45e98105187d001e00393c302c600fc00381f908420de461f9799020a31541c48bd2807f001c65780072786001c03c844b032e00fc003837903f2563440f88730cde208442b9799019e37646f0948900022a446b3403f83f2001c03c844b032e5e64337803f019e07e4285850917f237646f080cb0d660ecc6e897b70c5604dc1b28878832f001c1c283791bba04141c38c08820b1434284884906c501e603c8051000e0e140fc8379037501e60038079070e300203cc00703f25e8c4098871070e07e43028079000e0e14604959d17ad01e60038387070a07e41bc93c30842114c0dd403f86f2001e0fc8007007e5ecc1b9803f800e01e415f81050032001c03c803f03f20f3406780bb99260ee464f4079820a001c0b180cf03f2142c2848c3b1b8e36f435983b31b6a01c405d883100f102ee0b18c3b03f2033c6e380071b7a0ecc6da80710d6604142858509017601e603c84e48177058c61d8105106a21e400c81f90e82033c6e380071b7a0ecc6da86b3007e143c2858509190602ec6d783cf08ce2e145c18583171102ee287850d007212d201fc105000e058c06781f90a16142401f8c3b1b8e36f45fa86b301760ecc6da83812f6e36bc09b84e510621d041bb9357197502ee01f800706a500fe0fc843d032d00f601f803d0175065e0cb8105000e09ec60282c10032324a160c00703f200bc1c08dd906fa0e2c708427b819e0e5c1dc8c0b058207e4017827a872f04140cb80cf0772006464f42c187163882159c0191931065e00382be820b001c15981050582033c0cb42c182c6006c5e942b385660b046418397019e371c0fc80071b7a1acc2a583c910f2208c1d443cb800235821e4c62f0c56181c33997aa872f001c1608353af6607e2160c3cb03f1065e0658196857f058c0678c5b0772313a159c0f3000e143c2848b1b08ce0f9c1ef8b84832f30141dc8c0a820b058c61d80cb17e9001e0fc850b0a1a142408282b3057e320c2208007032e286c51684031449065e287850b07c6283c2738a0a800f07e408282bf1906110400380cf1b8e0f2410682150122338c6c6807102f6065c35a87fd1a86218c31586732f6905ee038806f02f50afe15995f907910ace0fc80cf020a371c2a58db9057e5e8c409887105664a746c642b3842a0f2207ec38b17e9001e08281f9019e371c2a583c90a1605840b28c831b1a110435a80071b720d4cbfa4007820a07e41e481651b1a058464180cf1b8e04dc1068ce301fa350c046808f02aa057415980ef1b6a008cbd78045000e1fe465d8daf0fda0dda13fcc9f075e322a082c3d5079207e42868509087a0fd408295f907963004bd18815103e1234339827f17d504161fb81f904a604145fe83cd1915094e014802f17ad04161f481f9087a14342848105279e4bb43f28821091a19cc16083cd072e323c63c825318310fd61ea83c907ee0fd45fe88c705832f5c0fc843d005e0414604850d0a120b049e787e5180220842518c19091a4b843398beb07ba094a1fac1f90052516c1e687df279e1d041b183f5080a322c6758c8e880b231cbe243f783f2033c1fb8029079a0ebc9e797a687ef033c1d78c0a879710f41e543f59ba2231c64341398a1e1434284848f103a20843a087e502710f561e480cb00320f540fc843d0702321cbcc838b19310f560fc843d0792032c06780f3005e4f3c082838b1c4238141d78df305665eda1e4c16303f230ec1e48c15005e11240828c55079a0e2c5e943cd88920f2e28685092b92516a1e4c1630792312c0b183cb050a30d21e5c1f908625e8c409887102c6033c62d854b25390f260b1828507960f2462243cb82c630d4227850b0a12128c38587f32aca5acc60f9225185207bc167852116ad0f260b180cf075e316a1d3c50f0a1206742018b8486ef143c286960686570edc1de8db482c7033c0b183a71b8e00b41958de1019e07e421e827b25da38843ef838b0e820dda1d3c0cf03f214341bc8385070e37847108c0b0a8e379c0008d8082c707e4286850902c60de41c28387195e06ec1e4866f091a20743a08c65077e0e9a1e4c50f0a1a3774604803906c21fc44109793072d06ee287850d07921fc41e581bb1bb90f2e28685090cde3194246979d1ba90f262868509102e2084bd1848d0cde38121d3d7331bb1058e0fc850f0a1a0e9c1c5837f077a2fd46d7803906c21fd43f887a310420edc6da83a90842110421384392f92320c6dc8dbd11ba4d443858d430a7a338ca7e92e31b1a058cb3943a98a1a142424743a7874e0ef46e043a783f20e9c016827a874f0e9c00d8bf4874f))))) (q (q (q (ReplayFast.packedGroup 6 0xfe1ef83a72f5900f600280070042327c01f84bd089a00f201fc021017500f61d78054800b000c0dd8c87070206ec1298c8f0a1a1424212848f0a16143440e882110261f946ca83f88007000c01f835b071a000c0168005007a032c1594005805a032c0028c650e8221442a9803d014203d463c8675265607a463740a18502001a01ec0050a1e1434284843f091e07e409c4005800600fc002802d000e36e46e08c650fde1fec01e844d00ce36d4bd7820d19c500f601f8dbd007a2fd41b981bb190500f601f80031b8231943f787fb005a05ec0028db9019602440508c83007a4e5a050c03f0006370463287f110421434284843b091d000e001803f071602046058dc706c600e43fa875d014203d464f843f020903d600c802c814302cc7a340038716000a02ac02d1916019c6494003807e000c2108055020a2fd202ac54d07721084002800700aa094c1ab87df0e820d8c600844d18090156003845b08aa3802001c5a9000e00fc002802d0a1e142c07e8db917ea183c01c83630fea1fbc3bc875d0ff605046de80671b6a163cbd7839d19c6000c008814d166a1b1436681d90a8657e464180f500aa04dc14b80b31956028408c93fa828300fc01683630fde1fec0bd80051b7216a425e83730766320c6da934f000e183c1ad934326de12bc0e18b3505125144a6540fd800a0ebc07e83b902a503f61d7854d0b5200141ad802d000e00a41b187410fbe0d5c1dc80fd1bd23804aa58071269e3f44647953f03860f9c5ff8cce81fb05042b083630e821f7c003802d0c1e150caa580fd00ce0a2c13f40fd800e183c0168ded192601c42d0934326de03f418284b1019a08020a0c02906c61d043ef83570fea1d74016800702c6552c0b78067028105be1b187410fbe552c3fa875d000e09fc66082830b2a35aa0b1c3630e821f7c3fa875d000a001c662954b0b2a323c1418d708283324c66482830b2a05020a9c02d180230140338bfc81fb03941ff8090814332ec5fa80070192343414181dd2822320a040c219005900fe1c38007000a4f0c2108451020a3002002c005000e02842108429007e03f403c80808143001405088150fda054c0828bf518ca0e2c6e04153814220543f68385070e09ea07ec8150fda0014003925f18ca03f46e040a1800a143c285850d2f2a01e41fd83f9001a14bc1b387f11042001c2868509091a02840a98c8318e60e1464c867504d9054e003845d04ee350a050c007007e020613b925f1a8500fe9e18c82800b143c285850d084a02041fd83f9000a00fa040c50f0a1a205440b87ed0fca0d7c1b08527185500fe00685292b6e0d82016c0070102054c016852302c6028401f83e700420a4c01683e7004206ec050803f2f3e0ef464f41638946189c0e54153805a0f9c0a94143887e10dc6494081807e02841d883bd1bf2194c016c50b0a1206740168a990a1e2e4401f83df028500b601f802d010602841de832b033a06ec1aa850d0a12068c1b2898500420da40b78c9f09460e7cbe782f112f900b60ce850f0a122a0401683df125d00b601f80a10a1206741de850f150223142868a95065606ec0168355068a02cc040816f00420da42518c9f1c123784be7831502c600e4710838b18150d9628785091502020c4bb432b82a6068e1ef850f0a1228420a9c02102a506760dd97a1033a0dd40d185090a1628b20d1c19d07be05bc27884ef033a0f7425e803f01420f3c25183bd037602841aa80070c3e1bbc37586e70a12327c6f097cf02c62e945d485e526121aea0cec1bb01420d5401f850f0a1614245c8819d077a068c25184ef09e22e1404297cf193d068e28785090a162e4409481bb02a64a0c07683ec833b142c284850f172206ec050803f0762067464584ef087e2e120cec0a1007e0ec41dd8dec82df028401f83b1077a00846fc4141886e35da07fc0ff0dea05020b4c6cb0bf216ea0a9c0a1007e0ef41dd8e168287020c4c541418de6068a050c36502d20f7c0108dc7007e0d940dd81530282050c0b483dd0142142c284816f09de13e45de85b1177105be01f83650376054c0a0814302d20f74050850b0a1205bc5d08ba509e250920b7c03f06ca06ec6418153028605a405083690a1614241be8a2c81430d940a98169007e06ec0a080071b7a370c99480a10c160ed46da97b1077e371a0b4c5090286143c5084143807e06ec1b281530282143c28583db07ca4fa43298dc707122e4c2d88b968283320c0b483db07ce0f94287850b028229fc54180211b8e0efc2d88dbd09d22a1a0a0c0070a1e050c0a080831b7a36344bc86d500425ef44bd4169800e143c285850902d22e445408143028236f46c686d50a0a100cbcf8db882d30f74003850b0a1205a454c8aa106ea371c1df832b0b6236f41e8839f09522a94366821e82d30f741ef80070a12050c0a080831b7a36344c686d506ea5ef44c74153807e1434284815302d22a540ce83df010626120b4c50f0a1a0f9c1ed8a7d010625d20a9c3650a1e142c286815302d20f6c2758b8a82d3142c2868509175e067427883df07ba2edc01097bd1765054e1b281bb1b7a0dec0b783e707b606bc010815302d10e262758129035e05a21bec007085236e430784a30656371ca9485d7078e10521bdc4bd02de0b8c01f86ef0a1614342848baf033a04a41df83dd07be) (q (ReplayFast.packedGroup 6 0x55a2055c2630075029e08280ed07160e1406480bf26160f941ee837f07d2029c0fe81ff0e9a2e7cb1f808107822f62053c10501da17441c58385019202fc1f2837f27aa14cc10d8d5f195a062c0c880ab014e492c928828704de0c441428ba728fe56ec5d695670816117a05fc5d107d2388c1068091020214ca057c3850191021e4e285b11381015e0d380be8087010c1c38eba8087002c1bc91990072010c8d6843b070a46c4013805728221d643ba80fb049a03648c3826f015d015e0f590ee8087002c1c2838706f246c475d9199004e4f0cb998421234e036c70194c90fe9002e7db805700163f8425e801b1ca20e149e18feb08ae301c1bc81eb008649cc7f1400b80163fb406285f7010e3bf400d8e2d00ae0ec47f28599052a453c10b86ab0d9e1b2402180cb03b247a41bf802111ea17fcaf2805d29421be49c140c59fd63edc062800b1fda006c72880871dfa015c0f583b11fca16648a780430b761aac62340cb80ae002c7f6835508420aacacd40c5801603b47f6408782de002e0438e2d1ca203147f581530fc2214c02b83bd1dfa15347db89052d260ebc7c98fe3041a3f941e78c77001503160438e2d1ca2015c1de8efd075e050c7f2934f00e23f440a987df0fca1d04431837f1fc600e4a8f80c50b16085433281c31fbe04f402140c5818a021e043838b1fd5021e1de8efd019616a42b79357010d015e7db817b02c63bf400d83851ca20de49e18feb004a02d47f181eb00722ec402b846b0eba3f9c42d8451150a010a0bdc1631dfa3fa41dd8fe082c73fa40b18fe102f6058c7f08fe906ea54ac1d68fe482f70ee47f6416382c63f947f4821907663fb20b1c3851fd60de40388fe302f632cc1d28fed078a0e1c72881632aed05ee1bc8fe3070a3fac1c38e51007205ec0108fed031e0f1443e81638e82058a0c7c07102f65edc094831300423fb41c28feb1fd2230c9e1845100861a2433786b3147905ee1bc83851fd60fa41ef83e71f6e54ac7f685e3058233d4b4e416f84323fb20b1c8512d263eda0acd6372b05021e7f683871fc20e047f183bd1dfa3e4c7f58fb700ca178c043820d1f41054e2a6814306ad05362c48cf4818b0d54716854d019217d40a68fe3071a17cc2fd83dd02860ef41d783b906ae3bf47f28fe90fbe01c4062874d25c2204c29984a3054a3f9c50c8fca829b0ef40668efc824f06b4093414388424f0c7f083bd075e0ee477e8fe51fd2019c46c40b98a76380a050c2b501720284092c0ed16b50286076811f056a028400d80c901725384158818903020c3c3d494b72785028607680b929c2050c09282b5065e0fa4734811f000e05346af8071269e60dc9288327061e09d40228abf02a602840a084d70cea0e520a9c30d029f050451e414d8286357c05c973702860ad408f812504ba02340dc938682870f7415a832f07d202e408f812504ba083cb9b82fb15fe1cdc55f830f2a1a08349d48143278624b47468457029a2cc450989f713aa48e4517414d9cd202844c986750149050e00d838c824b0ad408f8101800e0c3c0e485d101c6362c99f927d021e040412d80a98152322205cc007056a006c1c280c9024a162408f830f017217440e48d8b267e038c087825b0152323493e40b987d20e1415a8589065e0084187811f003603242b081d504ba02e410d804500360ad406483e904ba0f7473481bf07ca2e540a1838f2c7e5b04185983d0f4d050e5ca83e50ac22eb49c380530d4656ec13a845e8173006c15a80c90ac20fa42a180211cd2083410183e5172a02e4c1e963e828360344e241398e4e1c645ae41258b120ad400d83850192047c0838e890ac204049038d8b024a097433082a9247e0a2c21141258202362c1398052823f0ad4a25888a82332d0c4df410b8d8a1b340de410587d200842c488a6807f51ac01f40fda21649c488140f586a230344a240e5afda183c95b40df8b1203b4bf040dd8cf610ec7dd40cd80020f741bc838101924e64066806b00de4f545ca40cd87d202441ee8379070203241bf939b273251bcc2040c5837a1a8c12b40bb812e047a054c0a90075028638f82450249022623781d4810308cc50140038006042a03cc00324ed01560018784807f000c3c1403d8006212a016cfbb1f7e0ebc7e3400780020342002c29d2eed000e050800506fe000a002c03d005a0014003843f0a1a14246048d7b1a4e079c24788250ef21d74a3d9410807b0014003843f005e143428495c9032d00b61c0800380060014003843f005e1434284848f10421f941ab854d01023782003c0050006001c0168daf278611441bb402d86f20014bcf8db9072603cc0168007007e05ec01e8db5079e4b842518dbd08760e9c1f382872fde024201fc50d0a1200fc3fe403daf5e00f4671403f9042125433a83ca807b083401640058006001401e8353190500f6002802d007a0234016806f00e2001cb39807908ba09dc1448db91b6a338c6a1846d1b1900f601e803f06f2001c03c8db904ee0a0c6a180551ac101e622a96a480ab00f401680dd0c1201e440d87b704aa0a4406f89e1197500fe01e818f005900f600182bf000d0016002803d005a001c22a860f2686006407296a5029e05640449253022a066a01ec005000600b40038c87007a033406281cf07ce00fc210814303e65b8c2538477040d) (ReplayFast.packedGroup 6 0x186445686ed115a12fc14c8734817f170438e85ea8093002475c838506fe3ab4b938eaf07720ebc71c8eb51d6201c49a78fd103860a44759804908d602fc06781bd0bf61b34b4e85b1145502fe004837f1d5e0e14b938e391d723ab41dc8eb5075e3ac41488eb308d60124212934f00e23f440e1860b2bce0a3c0c482a5017e3a5a0c4c009070a5c9c71c8eb91d5a0ebc758934f07723ad40388fd103861574064858a809300241c28ead2e4e38e475c83b91d6a0ebc75882911d6610949a780711fa20dfc757987b0dea157432c847d031206040c880491cca2cfc74b8271054d0a46226806685130c2cb0d808083b3195c3fb40bb93fa27b417289a0816702cc0ec8995137a02ec4db428389b2069c239427fa7a6273213ec661090103b600480ec84f714141268e8e81bb19ec06e910684ef1de421f80f884db2674a0a899481fb1eb416e80fc84c7023449a41ab860e4c4a047c1ab011e522c00d92532d19097625e82e327cd08c63288539046207da12dc6510c39072600b81c925dd095e9dd8d7e84ab486c129c689138501763be805d0905093e13e8f8a849b52d4c0c41a3833e020c0d1416b857a15d447683330dda19da010c24d000e093425e825302d6008412a825709ba252c0d783e515f65d5c56d89c30282093a12bc255049a05ac0108253097a2b3c49f94d91d120f9457380bd07b62b7212ac16b2bfe00820b5c9c509ae26fc4e284cb049a041c4de830f2fdd04a60d6812911f208b40b54253938a0f9c26b89be849b265412684e31389093e05e83db15c50936127824d137d093e4ca84cd09be12f44de83e70e5a06d41f2865307b623f417184d5127e020c16d424d89b22652120d7d926d908ce032963e845b023c00c4217ad7e0fb2109c675138508460008cf4841f1c74a51420983120a7a103d3eb149d080e31681bc840306c445c41f986521d0a071c00101c507de1888a4483df289c12589fe83bb3e2c13e88d083b74f4c28d948083b32434041899483af16c426e81cf965e5c920e5d4ab056a222c0ddd5a505fa197c32d94848373135cb4b41b795fa29440dc83e7036d06e61048af8836f2be457e85b115f2294456c8afd15ea0bac0d084c32dd611d4578888b29ce2b22076c64106221c3c59e400981da00220d9c1f12801068e2d882fe833b0fa40044101a62e04020cbc7310ae5063e302842708d60ff20bdc5d10b9a173cc198b5482df03242b083e91956029c0ea4169a49e61549d441678cae0be4b5b82592caa59dca04805326410216042880c82c7509c394864106221bf42ae8d9a82b30c3c01d4153975a13da0a8cf7d196d01761f4805c82871194adc803a81c7072407140ab8316376c30880aa821f03341c640c5818a287412089fc818b06cc116404980924a3c2b093fb03ae043c07180c4827b4dec05393fa819f0f6c0674105a59e0cec37b815081ff4b7c0d797ef25c2059a07dd0f521e20ebc87e407390d601dc1d2968900e6066a063c4e701fd022604480648043600457b84dd15c9002601080fb018e0004004952f041e017410c829503b60414593944e820b0e1467a40fb8012371410b8653018e002439e80212a6a54bc107801b00ba0864be6958b2d920a540ed850717be35f40828b4701f504165b0982a818f00049e48020810b5a2c02fc10f0cfd002600085b72a660dd402e805f0012031c1c28085163615bc01094ab0ca60e6c2c380a31d120ce2042c0c7070a16dc0428a8e818f002406381050b6e00840b4820f00360dd4af293c3071a02148f4860f0446182c23f8902820b16dc0108169041e006c1ba808b27860c8c04291e90446182c34a8902818f086400493c3018e008402e877d0b6e0a84004805f2956006c1ba8b1b071a0dbc8f495e508fe056420782b9101d031e2db82a10012194cadd400980be16dc01080092956083c1ba805d0ca6031c1c28379054219143be882d043253ec0a1813d0209050e24082c1042504f6b4288b6820b297c59889aa818f119c0428cd480bf16dc01080092956083c00d837500ba194c2d4821904e6562c170805f070a0de492f9793042220b494893eb0d125a44b42830b2d3a2cc42e081b727b22caa02fc02100360864af285b704e6560ca55820f06ea0174329805f23d2076c9b380c70b0e0a82063c0092d2216a4445968506160204a90969c810b006c0b486c30201017e10c95e50b6e09ccac1958b29560a2c34b8539001209cc10c85b700be3104b5292bf07460db202ec6530042006c1ef8a55010a4f1c06386cf0d92017408084fd2ce65ea434f91e8818f021452a80210036194c28095350a0a113c10c958b2c19021652a80210036194c04286d1052a1404a9a8505089a0b5c6e440858042006c1ef8001010a1b3c364805d0b6e4f0c08080c7055654acac395e5002e485c1cd8612818f0214010801b0d9e1b24107805d278604048f48a550ca613f41ef82192b16339406381ef081e56fc481841b26f60e32080c1d903ee0e32042c6530042006c52a85012a6a1414080808505ae093a080c65314aa1404010820f042e56ac1ef8001020212f4ab382192a5e194cb48820f0b52076c0828a6716be5cc4427856f0d122962082cb270ac9040610b97d881f70fa409089c5132a2c9c98189be8197462c16940c5aee64fecc2a8d8b164658ccb2440bfa6c6))) (q (ReplayFast.packedGroup 6 0x4140c68003013a294c1f380852e765a44030805f036202dc5a3808e820b294c1f3969107d2297cb358a3e816f07ec095409d800627140d8809d02920ad41759491107e21a40c683e7010a5cecb48805f0e4616c436081b90c3e1ba43e185e4813b06c4a48883f10d220e44138809010a5cec02f87230006011c00d83df159a16fc44185b10bca2b4c23a856f1582389c0cd838c810b000c04281b71369021600189c50006063404282eb1329021619480030362270c0c683e9132a052426d82b513b64f9c5938085107a26ca042c1b1031a000c4e18995292220ec43b877b10721f0426d814900be1c8c023801b0d26122c16a938b25e64c7c026835d044101860d8805f000606341f382e306060be4b4889b3010a0182047ca41010b1a4c0dc40618006271202fc12100070fa400194b100c22814047806103620fa400194b11e6a06341f396910036021428f87dd10721f0402f408f80c2000ca58818d07d20b8c5af940903f60984910405fa9620fa415a833f1b66195c0e489a91476017cc1d8dbf04a22daa042c061036206341f4808480c304140d883e9000652c479a818d07ce5a441ef8061011e52e49f39701022a1c0a047d7d50a3e5c0441f85bf10d22da42d885e680c30f7c0828061000652c40d8818d07ce006c047809d02da186c414409d8ade0ad404e81ed192209ea047c01b000604140ce856f011e0f7c03094b103620634bea811102da07b474782b5016d04462d88b80811f023c0e54105803604142b781e90bc606740884105800652c41238a09048e06341f3800329625a440d897d50b620f7c42788f10dd216f49e5940914dd01860d883e9000652c479a818d0cca15d40308105013a2674a48883f10d216c423a85e513d604562de9408820b01842ba818d000652c40d8811507ce5a441ef810529720524b8085bf13f504560018061036206341f394b12d2215d4123899d09b616c447883df13f5018600194b103620634c0694b910522822001c1b1031a0f9c1f480610e46000c0b381b72d22045412381f910521f5c434817102d6546410786b313ad05c61f3861a822b1c8c1f396912faa04520b3c00300c206c40c682b527920274bea818d0362018400182b5279202741f396910e46045628f883f10d2272c1078a06813b091c15e96052dd24f9a001c061036206340018247022a275c18b89968007059c0c683e72e765a4403081b102e2064c2e081d3282e170415a83e72d221c8c17b8a79169a195c08e83df16d25f5404e80030a3d074e0c9817102ce0ad4b9d8061036206340e982f70cae5a9c12c983683a70f9cb48966a83275cec4e54171ae7605c20b3c18d07ce5cecb4881b100c21c8c1ef81670a3e20fc434882903a608f40c98201161616c42b793cc83a706c4030816710520f7c0c683e72e765a4408a8b1527f22c2a08ac1b100c2059c391818d07ce5cecb48851f107e21a408a92c482cf0634a5c81b0822b15bc100408591ca26a2030c1eb2e7606c40c683e900c206041008587010a1fdc6d2816716be0fa45a889a9164e23a2042d73b036206342d7833f03a5018600081eb003608041bf8061010a07acb9d833f036206340e9406183d6080400081b1031a006c1f487f700c2059cac5807d022a26a409a89f48403011c00d972900c907ae0d8818d036e0fa46d981d387d226a451d8149140906c60d881b780024f220d8c3e714060f9c51b81b107ce26fa0d8c1b1031a0f9cb488247036e269c17582928397000487641b78b6206c20b6c56f07ce0634023801b06320e349cd924f2732563c4c3805f058a5b5c0b690e883630f9c1f48a3283370d6cbff418bb0520f62088c001022104161f489a9133a23244cf408f811e44bc0f68e92811f07a40f38ef0808f011c04783df033a0e141f3801b07d206dc0008255279206340888db3020a066c040411587d228ea088d1af1d7207ac8764105848e364c55f826d09b223da023c08f06f20e141f38047020a044453b8115137e0f9c01089c32dca0f7c1f489b7074252ac4de82cb111626d41c88cbf23423df4593411587d2021a088c105008e0f9cb1f4105808e0fa44e085b101da2712023c3790396011c20a801b0222045433f4047839629dc1bc838507ce006c1f481d32bee543c02382cb111601941d0925317865a3422588113021011e1bc950f14ee023c0ce8385003606c4032818b178608042298047020a2e52023c01b008d074e0e58a7706f20e140cd81b100ca52c45ca81d304125e0a0cdca77011e06741c283e700360b2c445806517862e54b99834d0336500c0b641cb87be0f9c1f481b72d3a16c44b1831329565a44040824704d6072c51a8a110b7e23b20e5c247295623a426c82e5197e072c45a4203a2fa28da0dbc385040a023e00093c308a2115c30f8379033a0e141f3801b07d2023c9e48645050e190cb4881b700ca2f0cb4e8081048e1c940b597612c0a60aa0dbc3e9138200840db819b3062276a0cdd1a921d2178c8d540e58caa03920b6c16d049900762d584ab074a5acc313819b002e00741014299b0460cdc915420580021a220c5c18b1bb608120bec6790c6e05f42308aa680f319a4336867100f108b61168090852b1a24032822f0c92270a149c4e3039d09c64488922838728ec2b889d6837b4ba4bdd4189abee5bc4b4883df07e2) (q (ReplayFast.packedGroup 6 0x24b9b40738b3201ca11cd2d11bd507e600c83aa82c7058cb0a41eb8a9655620dec4491c0d06862248930833b16c45024113a7be358a075c009114900160008005033a08ec075824313825dbc47340f5800a067411d8243138203d43fb811281eb00140ce823f01d608ec12189c12ede0a941f28d0b15a203d20cec0eb033a0684bb782708343097c0cec19d000a08e40b6419d800a08f4075976f03f500164d7819d000a01920cec1a100020014089c38b015d001607581a100025dbc152800503262e54158819c800b00044d7800500ca0e2c4d7800500ca02bc0d04005837a06844d782a5275200143fb93fb0226603c122827d161d00160d08009135e03acb9b81eb0e725884a20976f2fe202240bf80050b96005c116967e83d726bc12289ca839358241c382f4837b27441f281a1935e066c12489d281d703ac4d78303034203ac11f89b4834306c4075c30301d60c3c17c8311054606841228a5705262c14a0782aa83430a8c18882f9061e03ac17182a503b207240e981f903260af444481a10fb21f5442087d110ee017c4e682b3037a50bc07a41bd87c2031c0de888303d50ace1528193033a12241f281c2854708e415142b189120aae1f280f4854f07fc97c42a5997a037c11a422f845e47c4055c19101550a8e559816c8007000c259429580060a52150c0032729085e0018216832f000c0cb40f5800603d2086c003021901fe001807e853f000c811429380060b62070c00301c1011600180448523000c3274019800600620fbc00303ed06a600181a88513000c21641038006040a13dc00309c109c6001936c84d7000caa6426180060e0a12fc00320b104ae001812a84a7000c734424d80062ce2123c00317b109060018b7c846b000c455423180065eda116c0031955088600195e08413000caa9420580064d82048c00301210806001891883f7000c49041f9800625320f7c003122507ae001895683b3000c49441d38006257a0e4c003129d070e0018958837b000c4a841b98006245a0dbc003124906c6001890c833b000c4aa419b8006243a0c9c00312b90636001891e8313000c48d4187800624420c1c003124505f6001890a82e3000c4ad416d800624520b5c0031311059e001891c8293000c1f6414389de04a209ec04f03da0302098cdad26f64bda08dc791000604ac2f78635049628740f78487023504be6e983bf2cb104ae1388918824352b425c4115859e4342088c00b21c243b49d290cc818303040908ebd022a38ec088804f077e04aa090c1151c760ef40604115822a04847608111009e0ebc1d98ebd02573b14b99837914c63b0c75f80131d9504860008eab0222013c00180711d0e02442f1879b0142270208ac2191d91044608885df00023aac0018e871156000419d965703064decb24823523360902088c0011d56000c7438111000202bc75580a101be00247648003070a3af409e8cab077a38ea088c001138222ac8cd965726f5014e029937a81ef014c2b0817c80a7076402940c180123b22045c0f700360304045800114c6001c0b740f781824ba49ce408980125cdc04440c18012097a045c00906220d0496a8009062206f202ec00929c1013e00491dd009e03dc027800923ba01741df811080bb017401b83871d8e013c1bc91c72e6604ba02ec04f001247741df91d6809f000c7ad811500ba00dc060812123be013cb99808b23a9013e0018f5b022a017401b812123be110406083872f6e0c4c1bc800923ba475c3598a2108c603fc51b81750806013a07fc3db01fd013e02e88a3191a01c428c851d02ea258c258840b0252037c0118a0907da013c0e181cd0c2d04860018f5b022a017401b80c1070e3b1cbdb831306f2471c53193c323ae228c228847d23aa304423584d7145503060608f5a822b002405291dc81ef0ef48de40c1818246f2045c0f71d8e0e1c8de808b00120ef48ee40f7886a036c07b8e07237903de00491dd014a03dc7ad8015069503de013843501b6000cbdb813701ee1dbc409818f06f2471a088d3c723ad041668f8252818301f404591df000603041dc91d7014a01c4a9f80370a9a0a448ea80db0866307404840c180124772045cf5b011608648ee408b8006083400c80a5077201c48eb80911fa252940018071012204dc01b84490a9e022c1e982792316210c460914701b60b4c8ea408b826e00dc01792e10932128c04591d4816f1724417409d8ade0ad433a95a31385023e004821a811710cc06d80c111810216041946080bf1a4c196405d80e208b2026c3011499011e014835680070004001805d009a09d43208645008e0f9c00d838d2b765b9494d8371277a019202ec04d04ea000cb4f86410c8a187c0c683e707d215bc9bd81870311013600183110002011c0ce83df009a0174b08821a80bb011c0ce800300ba017c370804d010a0a8c1f3801b011608349f5838d275201941b5408587be06740c683e700065a7cb4882a307d215bc1bf8dad0b160214047808b041a4faca65969d2d0a0a22047c0472c1d02161d184ed09461db4add404d8006067437083df00be5a7c023888b009a02141bf8187249609cc0988e8909da050a042c0470036021498c8541069e19c44e14085808e4c6417a405f800608c40b1805e80c312f407e405fac2a000e0c68003013a0214b9d81b100be) (ReplayFast.packedGroup 6 0xc69e180192e1a00a60248005041a085400088eb0469009e13d8148802b005400d8e92802b072c00a912f03da0ad4013828b04a900561c28014804f000400d8e93002a009c1bc9112804f006c7498015004e0e1489740279f8e006c74990ed004e0fcc0f695232a1257043a991330e82380cbae9124802b442c00a801911623c8c014828b2266516c3ef87e50fc21d04410885300624494385896a806300c4897800106fe43b48898673264900c6024866f032a380c826911316ea0f3c2348c6b029100a621e842522660fac8924015802a3f1c885843f005201bc1ab805d0fd2444c3ae837f225e00c402c806503da493c876828f053a0a04b974031a21610fc695800d006600d446081370106067c79780550462085409d80fa802b01247e3910b087e00a4028820103f600541ab889500ba2a5c3f487e5001a00c4889904d0eba2084460837f00b644bc2ba81ed277a125c0c182c72cf605b200acfc7221600a4ae0854f225e44cc1bf91130072019c7978f23002a1134892406fa2163f1cae0912f0a9e44cc014837f222600e40338f2f11623c8c00a91250e16317a033c0492b8244bc1bf91132216153c89985270a523f1c21f820d050e43f45c7912500de04dc033827702921fd4a8e406f846203f422692250175019e02483db000e5fbc07f80fd04422c84072842e80bb0d6c028838d009200e48858029087e0d5c3f4875d0fca208444a800121da0b34826937b0cca125c28c814900ba08349e993fb04ee04dc116405da2163cbc041890080930004037804900ea019c004960f070a017411d815f000a0a940758bf306f20224b99847a80eb002403380db025e46aa024c0490ade049403a804903da084a024c07500de019c00485df00920e14052824f225e079c05a80e08093019c00482f5009222c203ac06f0012019c03b8633070a0174033806f00ee002431983852c1208441ee83e506f24c2c03a88fb111501de0378067001201441c3838b00ba583c0e488b103d2027203ac67504a6222c55f89c32496283453581e3016e0202037c3dd0002006c037874d074a01d49ea98350192022c037874d074a01d49ea9835000a5d1403b962f26160e3c9e1814d06f20f940d48239011e094c55f813902ea147c41c884510121f6c500833120b6364ca23982e811f01bc1d280750e9a5a2411b80050116003c03380090bbe3c7c876903f00ca07e4875866302d5022e0378f7d306a02ba037c3e50e9a022c037808f003603240bd80990b1214cc142828704de4a6c93695ba81330b8c1f2805d047a026455187311116094c050966104da064408b808324fa063a047c01b0116023c03780c902f60024033874d00ba4dfc002977d27aa14dc0c896612385023e037808b050a0a1c0648589014e2e5493685ee80df0e14045828527860f94037808f070e09bc143930b029a002402e8379008652ec17680890102258c3598b31197e28d2047d30b0e9a019c0048d5f2d2209bc143814d06aa0e3c1c2805d1116094c55f826d29720ab4b30808302f6064408983c324fa284ca43809a81171d34033808e80df002439584d480cf006c00080df00ce01bc04580a102dd022e004808b21da019c87080c900de158405381d507720114874408b809201be087806780ce01bc00285d1014e03ac1f28e2300ba022420394cb02d2574a044c081048e0914b1f406f870a017411d806f01420cbc033808b041a0854a5290df0e9e0334096808112c65c44342406f811608b4048806f00d64f541c280b30112085439c923b16c204f2059c067070a08ec048806d04620d542ef89c301c22cc409083dd0165019e9e18067011603a40338207001208c407e4067840e002405090e121da2c7c0508207001e0f748708029001243b409b808b0006059400590df2e364b4c0338c4921ce07ac8774207800a029c0668322831f020412389632cde0c2a0b5c5450af5057e8768f1f076e439206dc4bd025e374c1da919e81a7190412f4049814e0012007c0d300923ab40078eb32e663ad406d83b31d61036e0248ead031e38e41c28eb72786003c75984511d7619bcb998eb50d661a24149820d269e08c4038821506263a14126820716665b0c0db400f831e38e40248ead041a39cc2c883791d5e0d1c1c28eb70a8a0a4c00583ef01b611ac0078ebb14c60a1c75a80c10d720ecc758934f046201c41898bff1d0a0934103816b02be28220c7c07d04f9003e302855308d6063c40a88170fda003c29a427d80923ab41bc83851d5e3adc13e973314c63acc0098eba852701247568019278e09f213dd3d30009012602480d380123ae2024c0d300320122069c355052501261aa829300160ebc1dc8eb11d6a0124210843300ce3aca024c35500920ebc758807107723ad4022802301a6024409b8e2d001615349da4049819209ec75d8049054509ee13d80c1042a0a4a13dc0c91d5a0ef435a8e39075e3ac4742807101220934b9180d104f50a8e75b8e8500ca34d2149c5a91ed909f671c83bf1d69085e161930b042d09c62e985a684bf00240ad86d9264e1b1a121c8d30ba9056e0ad86412dfe0024241424193e612144f7413d827a460a042c19f0109017e174805e832b19bc0ca414d800205320adc00902b501260008048825313ac0944017802e1a0a11fc2a5048108f600497f08477)))) (q (q (ReplayFast.packedGroup 6 0x298c1c2800d000200941bc8f250b5207742a283871c6a4f0c009802708a207b433a80b91e5100961c383bf1d1e0e141bc912922221514012800121d100be0008012803344c435a804e802700c402480130cea1a240048015003228e42d89403005d006602483790d12003400480152e6628e40c185b1005e001c4d5808300323cc2009c009002a43bc01b973321ce0de400990e2806f002400a800d004d009601283f2806301240068f2d16621a2451c8009002a08142d889ab000e00ba013cf1f077e43a200ccf291e5a004c792400d84320854013800d120e13cc024800d042a08640138645158608340038907045a22fc048806b041200c4276815b00025bec00c853930ea075414a4019803200ec0358267006e4ea48c68032806f012400080192d52107c2328385052900c60068027041a32b492b96c6805301240ce8a088023012451b85b114650036024820d042a086400c8029001a0014152801100022594475823f0522347c90d86b50b6236cc0214011805208540088030806701240a44011841a00340028029004e00642cd8464801b012410c801500520034008838700020e140198e9521de44c40f6808680671ad4017cb310d1228f2008c03304320054013820d042a00640088fbb005a0ee40208fc2802300a40198219002a009c1068215006e004488683af0082447a008c03304320054014800d0d6a00040178215041a009c01c808d00e2000487080370032004428093110a02005429098852c8a00d201cc091026e108487086730c5621e498d80f88023012483d910300d200542c88d090d6a108424c84e702920f141ce88010ffa1fac3d1886310ba1bfc991862b2f120b442e08079002100be10c8015005200cc00686b50a9608541068027006e10840178039075e00fc0208d15008a13bc048806306ae1f8c0a396dd0fbe180c3cc93230002170403c971a808b0854106802700660864014800d006e005435a8041075e00bc00c8045011a1404988880308ca6214081847724960bdc00090e4808b0124048813702aa057411081eb222e03bcadc80231f02071c0228968808301c47e88231294a13bc0ae86272582039c13c853d2316099a01fd07d00e23f4411894a5026e13bc0f5862720fe032c13c40398a62051a01bc01908cd004613490e0801b086400a8027041a085487f8039009e0e14878800d077243e2006d079003200dc210838b097a43c4680807d0182152c02381bd03421f7c008800d01aa035c3cc9323112a02540cf803e807315bc10a8039070e000409e8104807315bc10a89c90432005487f8019006e009c21090f12dba5af4017852f0b62126a019c029042a00c600c803a805300a4013863d04ea0a04210820d042a086400c8091045a08c4104806300d601b43c78b23000a00c4988801b06760cf40c086f50de60abc09081d11afa140488c8fc321ae3a3c8248349038900c6321801516c200d486f4029804e18f432182750502083410a821900320234a2598250052001400a8031006600d486f90e92b2e1ae44fc4035809236cc2d8814e8067012422b84ef09ea09e439e8f812316006c080828d0b1608ca018c049191a13d4226873d013e0a7a014cb23154e048c0c880a8804f083410a8219003200a40188027000e02349e18275000a0a9414093d3045e312432392d30c1602acc1b81d1008a047c6b94027806200a41068215012200cc0138031005200149cf8e22804f012413a878f006a4c440134035809209aa019c09100da08241188031278600a410682150432006401b853f007200cc28182a500f500ce024931111fa5b8caf580a2806308641068029006600c400393c304620102018c04900aa00a40288a63006a09d40188033041a085410c8019007260940aa814909f601ec9e9976b0002006c8e5905b005a10fc83d90d112a60b3c5ca824080ab00a40288a630062085400c8037087e43c2028c0310032014201ac031006600641ac80dd09f6128c12b403180aa08c4024802900b209d49e18035143a00cc10c8015041a085403e9825006216c41dc8b53022a41ea02cc055000e08c202ac055278600cc10c8015041a01f40038061006101569e18033043200a4106804181fa00e6024850509fa04243628149041208b4020827103e6183c2eb821e806b4f0c10c8215041a00cc878801500fa03ec1dc8231000e00c2019c035043208541068039006600a40ad827500324f0c07f98250a5603ea01ac029042a00cc0ad827500724c441068219006a296c4c093c3046203ea01ac029042a00cc0ad8039262208641068a63006900ce01c82150052083410c8055000e00ca02ac2752e2600043cb8e890a56437a01cc019007201469e180dc809701246d940398052006c01c804914c6006400091cb042a4c4410c8275030a012414b8a63239603dc39985872dce19e4115804914c600540438335005900e60248019042a00a4531801b2622086400a820d064614841ed82750002472c8a8822f00ca012c111808702c6222a01ac231006a140a018c049143a04342d88ba90292330c13f4029a78600a400c970d009200c400382190052005450e85b1144100c69e18219042a08340148031006600e41868a208073086410a820d005200c401985050462140c9888035ac4e03ea019d3c3046208b445f80bb01f5) (q (ReplayFast.packedGroup 6 0x6ec4d94047804a4dfa01ac009009600dc129824b000e00d400a403180ea00ac0238073006e091401e804b009a0344b888030809b00dc1659473000e05d465f404780e600dc28c805d054a00f600380310c865c44b2782b5056e0b9cac4804105f6011a01bc037054a01340768037806e00f4b784037806e00f44da8a070aea014c501802b00ce27ec02d85ec80a700f4501803d140e016401b89b50aea06a4015805b26020f5ca1580531395016e26c84d7133a001c504405380ce00ac01e8a0700b200dc4da8575035200a400680532d7e0da44ed82cb246e03441c7899d09b202440418d2902ee3d2c374927f16f5014e01e8080809f0034045404d801200a400a403d8006002401b8053141100be51e8003146900ae04c802f009a05b404e8033012605f4144803d009e063498088390f8200ac0b3947103de4f4c17281b2809b013c04e818d012605f4144803d0336016c7b2402f805e017c0c1402f805e06dc049817d013a0a2401e804f031a4c0441d877b1072209c004802b02ce056c320804d05c607bc18f8c7480bf026404e818d0cca017a04cc02f028a06da017c04f013a0634049817d0512002401e802b02ce1aac2d880990986140423a82e31c2a07bca14809b005d027600181b701325da400181b7009e00ac0b3809302fa224c1ed81b880bf05b401e804f0362094c414403d8056059c049817d098a133c0c68003036d00be01581670d22024c027872302fa350424f883907de00f40179235030500be326864b030e4a5c0c4402b809e00bc0db802b0336024c0be805f031a027c0b682eb0139027e02796630606060cbe981b1041e05e40c3409d8b62502a02fc02b005e06dc02f804f012605f4130806d03de0bcc353813305be07c4a48883925b6539c0c3804f033617040d8800503820892036d491107621dc3bd88390f82136c34982e905aa0a6c98f825101e6187c181803a80bf024c0be816d00b60c5a017c02b0336024c0be804f0006063414484d9260220fc434802f0592060c10781b0805f000c0c6806d040200ac049817d02da016c02f802f11d1017e2458182805700ac0db8e2703de017c0a2816c80bf024c0be80030512063426c804f260221143ed832900ce1afa015c04f0b6200ac0c6809302fa017c06383db040206e42df8e2703de0ba43de809d111e060c43486a10aea06c202fc02b031a017c273809f1c4e07ba04fc12b013b024c0be82e90402013cb31816d00fe0a940eb405f809e00ac0c685b1012605f41ed81b90b7e06d40b6807f05d6019cb92402b812605f402f8317005605b202fc0670057024c0be9491107621dc3bd88390f82136c130821d285207bc09a847525ea0a6c16a93370f42017c01580d90eed017e049817d00be32f40c1409b8b82066a049c093000e06da049c09b031a0264bb581830126122c100409381320c8404c8107013e5dac0c1809b031a024c30f809d1212061a04fc6910d26059c0f784ef024d0276326831d09ae013c2d88723003e16d40b9888d110e1eec01e94b30b7e17040df81b92902066a049c10701325dac0d6804f0b62026c0c68723061e05640d882470d4a085cada81870126099c00694c0812706b402794290a26066c04988cc8137000c0db965d01330024027805380ce014a042c08526a64f6a048c0830505023639285c1105e225c0f687a4801f006c007402f85c6056a013c0251161000e000808d278600240178091011a0c44013872d09d2026407680030516026c92182991d11026e004802f0122023418880270e5a13a404c80ed0006608c744960e81335e949b786970db500be000808d0122148c01793c309d212f49f4809901364ac4188815b0076096410089ed134227f40379043143d026e46e929b03ea066420b4099811a024401793c309d2026495888dd062200ea04cc08d035600bc9e193e90622056c15c800d001259f434e80ba805f02349e1808d0c820264048802f0da206ac006811b116102660d5809109d2023404c97db0c82222a04cc02f0da20034b074027812200bc0138483019d0246188800911fa023400685172afe4f0c7b0408f801a086a046c645001213cca01406d801213b4a4d4017802e098c6af81ff03fa038cc1c402d804a0024791401d87b60074b2e8007006228240db8a15028202f200ec01d000e28f200ec73328f206bc29283db003a536c0368007005a00945108a31142a10fc9ee402d8e6651e40d7852507b60074004806d004a22c40b0802c81170094791406dacba001c0364089801a25aa043c00900a716c400a40498092014a03dc049026101e6024818a80ef0124150407580922872039c049138101c6024808680df0124062406d80920a42035c049178901a6024987480cf012411a4063809236b2030c049198d0176024969c80b70124593405980922de202ac04926f50146024858a809f01240fd4047809227d2022c04913a5010e0248a38808301244f2403f809226a201cc04902e100de0248a048063012451d402f800e1b5436882312632001c11880310a6e32d401786d50da2086a017c02f0d8a5bb44a14031800e1b3401381df0a860e7c1ed96f8805f1b34013810b0d8a11bc3228157000e00bc274852307b605441548072805f01249db8148804f01241e896b309d20522012c02500120052012c385005e) (ReplayFast.packedGroup 5 0x72016c1ff003900a60fe801c80430044034401f80220152007c001006e00ac00e801f0b8200140168003012a008445689a3001e07943e992db0451008604a85c1011a07840f18056803f007c65e8020803f007c28c805d006e007c002801d0a32000c0158095005200fc01e8060805300ac3938090803f1464019801f008600ac002801d0012000c44096bf03020104a6880370dca50cc15b8015077e32fa00fc01f0cca0086002801d0a32000c000805d1a162e540298d510081007e002802d003a17040018575041e5c04436876b005200aa003c065000701cc00189bf005a011401c8007132a50a44d9806d028a2712003c0491386011401c8073000626fc01680092852512c184800713662714349807100424c0400a801f1072188c413806f0586050c0ed89bd283626da024ccbd008b013402282e302b6019c0048048809b01140338037000626fc0108cbf056a00d4445899505d60b9402689c4808b019c01b8003137e00849f34003808a4c440048067000601260388014808b000c1718045006e019c01581a5138a01cc0388021039d011600189c5005601cc18482f3132a068c4d94039807200744df804500e600ac24e8007132901160028073007226fc016801d0b82505c4e2403980561cecb318003003a00140398071138a270c2e085e9293e1c5c433899510ee0c2409492af137a13243ca401d80560014022814b002a16c44eb8145003900b60d3802a803b001401680030012005400e8045007200dc4d785b114c20f6c58c8085017a2ccc15a8030803b01140168005010e0072016c045000a002400a85b113ae001401b8039034a01240ad82e327de1f64420804f260200b426889cc809f056c1718007000a00e452e92cb097a034a024c007006e00244d78005305e012452e8cbf097a013a024c037000a26bcc17967b13a100e601b89af000a00e400480150b62074c001800703860764b3d82b5057a07dc0c940318e6600446d89321064900b6004815b04ba090a014c0b100fa12f4002802c804f00141c2856f00ba091c18585c1012a009c11381f1011e00a402c937e8053025494389e6804f170496d8865017e58ec51a4011809200a4006800900220a1c0568265011d0046a6f80ed197a0a940048015070a009c045970d0d0e065cab38011061e030c6af803111022c4c2d88202805300341528009002a195c65e80ed008e00a403882b705ee16c40204049801a0a94004827301120a1402f8049054e016a02fc789004d016e14594df287e5624004808904e600341528587009211840ff953b04b601dc385808a80b30c0c4ed405380e6010c15d8040809b))) (q (q (ReplayFast.packedGroup 4 0x49e4002801307190056001800f00020d0c181804106760cf400c804303021bd4009924f0902005a003c01b001e0c0c0038009011e005400cd39b071a4ef493c8042802b4f0c00d8007002a001493c8025071900560008c91001e0c0cb7d803f00820cec014802d02fe060400d8043249e005413a863d0a8600cc01180f12fca0e3200ac001001e0c0c0208029067a1bd4263800319220d0c00a801780ba092412340158002006c0078303000604f401f804100865bec6488009002a00c41cc86b5003207b474a400f807a00ac00d8003027a00bc003802700124e6c1c69321277a49e400b800e807b009c017800300360b147c18064805700bc0009584804f0844017400f805600dc001800d0012023c0f880ed16c201ac0229393004e003c08c930c805f013401e8007037e000c01b803504da0014007804b04a60af401785c1012a238c09f403d80ce01340038009056a0034445804b008601146af808f007a000c01b826d04a601fc171831104de0af46c988b50e4a4fc408e929b02a628f42df80970fa628a41c7831a809b019c0008031801200340234027843a00c200ec21d004d003e10e800e802f005c00e4005843a0012024c21d01e90116177801c8087038c00e404191d6007201fcd2f003900f69e9801c807347c400e4033839a) (ReplayFast.packedGroup 2 0x9cc03c888b00ce4dfa003c003006e0014000801100aa003400480070076002c445803504da466c15e825926b9002e0338046800f0a1400380050002004402a820b0042012401c4007850e0014000801100c60e1402a826f248e222c00590cd21c2541487740058036003c65e80070516000c0328001002a)) (q (ReplayFast.packedGroup 1 0xc0c0807b1c26003400e4007800a0e2c002800100220e140048055000e0a2c13a80791116019c8e58110800f0014000801100aa00341c28009000e) (ReplayFast.packedGroup 0 0x8007000a0d0c008800900a2007c181833b007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40870 : (runProg 6 (evenMask 217) (s40870,get4 s40870 0) p40870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s40870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7128,(R u1 Z3 1)⟩,⟨(R u86 Z1057 86),(R (R Z5007 u12 12) u76 76),Z7767,(R u86 Z1057 86)⟩,⟨Z2109,Z6007,Z2109,Z2109⟩,⟨(R u49 Z2914 49),Z6659,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3864,(R Z7407 u88 88),(R u38 Z251 38)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5168,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2240 u108 108),Z6130,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,Z6792,Z3115,Z3115⟩⟩,⟨⟨(R u90 Z491 90),Z4708,(R Z7522 u88 88),(R u90 Z491 90)⟩,⟨(R u86 Z1535 86),Z5439,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2398 u102 102),(R Z6357 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),Z6891,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4887,Z7639,(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5752,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2673 u36 36),Z6487,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7151,(R u65 Z32 65)⟩,⟨Z1132,(R (R Z5041 u12 12) u76 76),Z7817,Z1132⟩,⟨Z2136,(R Z6046 u88 88),Z2136,Z2136⟩,⟨Z2971,Z6703,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z331 79),(R Z3984 u84 84),Z7440,(R u79 Z331 79)⟩,⟨Z1376,Z5187,Z1376,Z1376⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6812,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4748 u12 12) u76 76),(R Z7553 u88 88),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5494,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u104 Z2494 104),(R Z6386 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3271 63),(R Z6948 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4914 u12 12) u76 76),Z7666,(R u15 Z761 15)⟩,⟨Z1917,Z5843,Z1917,Z1917⟩,⟨(R u113 Z2743 113),Z6524,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,Z7070,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7309 u88 88),(R u65 Z117 65)⟩,⟨Z1191,(R Z5061 u84 84),Z1191,Z1191⟩,⟨(R u44 Z2152 44),Z6068,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3004 90),Z6723,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4116 u12 12) u76 76),Z7477,(R Z379 u40 40)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5247 u84 84),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u38 Z2350 38),Z6263,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3203,Z6831,Z3203,Z3203⟩⟩,⟨⟨Z688,(R Z4778 u84 84),Z7579,Z688⟩,⟨(R Z1656 u88 88),Z5639,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩,⟨⟨Z922,(R (R (R Z4934 u12 12) u76 76) u84 84),Z7696,Z922⟩,⟨(R (R u38 Z1945 38) u40 40),Z5868,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2815 63),Z6559,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z7089 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3814,Z7343,(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u90 Z1268 90),Z5101,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),Z6099,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),Z6747,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4528,(R Z7502 u88 88),(R u65 Z437 65)⟩,⟨Z1499,(R Z5290 u84 84),Z1499,Z1499⟩,⟨Z2367,Z6310,Z2367,Z2367⟩,⟨Z3228,Z6861,Z3228,Z3228⟩⟩,⟨⟨Z715,Z4838,Z7602,Z715⟩,⟨(R Z1787 u36 36),Z5707,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2624 113),Z6455,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,Z6993,Z3375,Z3375⟩⟩,⟨⟨Z978,(R (R Z4986 u12 12) u76 76),Z7732,Z978⟩,⟨(R u104 Z2064 104),(R Z5974 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2860,Z6595,Z2860,Z2860⟩,⟨Z3633,Z7108,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7134,(R u1 Z7 1)⟩,⟨(R Z1075 u81 81),(R (R Z5011 u12 12) u76 76),Z7784,(R Z1075 u81 81)⟩,⟨Z2115,Z6019,Z2115,Z2115⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z3874,Z7412,Z275⟩,⟨(R u90 Z1333 90),Z5173,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2248 44),Z6136,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3121 u108 108),(R Z6796 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4724,(R Z7528 u88 88),(R (R Z507 u66 66) u76 76)⟩,⟨(R u86 Z1540 86),Z5453,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6361 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6897,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4893,Z7644,(R u79 Z747 79)⟩,⟨(R u100 Z1860 100),Z5822,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2690 100),Z6492,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3467,Z7033,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7162,(R u1 Z39 1)⟩,⟨Z1154,(R (R Z5045 u12 12) u76 76),Z7841,Z1154⟩,⟨(R u44 Z2140 44),Z6051,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2987 u26 26),Z6710,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4056 u12 12) u76 76) u84 84),Z7451,(R u79 Z341 79)⟩,⟨Z1387,Z5191,Z1387,Z1387⟩,⟨Z2329,Z6236,Z2329,Z2329⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),Z4753,(R Z7561 u88 88),(R u79 Z648 79)⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R Z6392 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z6953 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4918 u12 12) u76 76),Z7682,(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5849,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6531,Z2753,Z2753⟩,⟨Z3543,Z7074,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z7316 u88 88),(R u65 Z128 65)⟩,⟨Z1201,(R Z5067 u84 84),Z1201,Z1201⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z3018,Z6729,Z3018,Z3018⟩⟩,⟨⟨Z390,Z4184,Z7487,Z390⟩,⟨(R u90 Z1433 90),(R Z5256 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2354,Z6279,Z2354,Z2354⟩,⟨Z3211,Z6837,Z3211,Z3211⟩⟩,⟨⟨Z693,(R Z4782 u84 84),Z7586,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6420,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩,⟨⟨Z960,(R (R Z4954 u12 12) u76 76),Z7704,Z960⟩,⟨(R Z2001 u40 40),Z5890,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),Z6564,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3601,(R Z7094 u88 88),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,Z7359,(R u1 Z213 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5135,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z3075,Z6769,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),Z4624,(R Z7508 u88 88),(R u65 Z447 65)⟩,⟨Z1510,(R Z5296 u84 84),Z1510,Z1510⟩,⟨Z2377,Z6320,Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z6873,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,Z4852,Z7619,Z719⟩,⟨(R u100 Z1796 100),Z5731,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),Z6460,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z6999,Z3395,Z3395⟩⟩,⟨⟨Z988,(R (R Z4990 u12 12) u76 76),Z7744,Z988⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5982,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2883 u40 40),Z6607,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3641,Z7114,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7139,(R u1 Z12 1)⟩,⟨(R u86 Z1110 86),(R (R Z5032 u12 12) u76 76),Z7804,(R u86 Z1110 86)⟩,⟨Z2122,Z6028,Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6691,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3878,Z7420,(R (R Z295 u66 66) u102 102)⟩,⟨Z1343,Z5177,Z1343,Z1343⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6148,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u63 Z3127 63),(R Z6803 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4738 u12 12) u76 76),(R Z7535 u88 88),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5460,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6367 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6920,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4901,Z7650,(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),Z5828,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2707 49),Z6500,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z7054 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3742,Z7170,Z88⟩,⟨(R Z1177 u88 88),(R (R Z5050 u12 12) u76 76),Z7852,(R Z1177 u88 88)⟩,⟨Z2144,Z6056,Z2144,Z2144⟩,⟨(R Z2991 u26 26),Z6715,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z349,(R (R Z4080 u12 12) u76 76),Z7459,Z349⟩,⟨Z1392,(R Z5211 u84 84),Z1392,Z1392⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨Z3190,Z6821,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),Z4765,(R Z7565 u88 88),(R u79 Z659 79)⟩,⟨Z1630,Z5507,Z1630,Z1630⟩,⟨(R u49 Z2518 49),(R Z6398 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z6958 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4924 u12 12) u76 76) u84 84),Z7686,(R u79 Z792 79)⟩,⟨(R u38 Z1931 38),Z5855,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),Z6536,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3557,Z7080,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7322,Z141⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z6736,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4248 u84 84),(R Z7491 u88 88),(R Z400 u88 88)⟩,⟨Z1456,(R Z5262 u84 84),Z1456,Z1456⟩,⟨(R u38 Z2359 38),Z6290,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3220,Z6844,Z3220,Z3220⟩⟩,⟨⟨Z704,Z4805,Z7591,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5691,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z4962 u12 12) u76 76),Z7710,(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2006 104),Z5954,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6571,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,Z7098,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3842,Z7392,(R u65 Z227 65)⟩,⟨(R u90 Z1321 90),Z5141,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2198 44),Z6118,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3086,Z6780,Z3086,Z3086⟩⟩,⟨⟨Z455,Z4656,(R Z7512 u88 88),Z455⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5305 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2384,Z6336,Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z6881,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,Z4857,Z7627,Z723⟩,⟨(R u100 Z1800 100),Z5739,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2652,Z6471,Z2652,Z2652⟩,⟨Z3413,Z7007,Z3413,Z3413⟩⟩,⟨⟨Z1023,(R (R Z4997 u12 12) u76 76),Z7755,Z1023⟩,⟨Z2084,Z5988,Z2084,Z2084⟩,⟨(R u104 Z2888 104),Z6618,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3647,Z7118,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,Z7146,(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5037 u12 12) u76 76),Z7812,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2131,Z6038,Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6696,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3882,Z7434,(R u15 Z315 15)⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨Z2295,Z6159,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6807,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4744 u12 12) u76 76),(R Z7542 u88 88),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5487,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z6371 u88 88),Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6942,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4908 u12 12) u76 76),Z7659,(R u79 Z755 79)⟩,⟨(R u38 Z1880 38),Z5832,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2732 113),Z6519,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z7066,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7299,(R u1 Z92 1)⟩,⟨Z1187,(R (R Z5054 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u44 Z2148 44),Z6062,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,Z6719,Z2997,Z2997⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4100 u12 12) u76 76),Z7465,(R Z375 u40 40)⟩,⟨Z1401,(R Z5221 u84 84),Z1401,Z1401⟩,⟨Z2345,Z6254,Z2345,Z2345⟩,⟨Z3197,Z6827,Z3197,Z3197⟩⟩,⟨⟨Z676,(R Z4772 u84 84),Z7574,Z676⟩,⟨Z1651,Z5601,Z1651,Z1651⟩,⟨(R u113 Z2531 113),Z6404,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z6965,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4930 u12 12) u76 76) u84 84),Z7691,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1941 38),Z5863,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2794 86),Z6547,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3572,(R Z7084 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3799,Z7335,(R (R Z165 u12 12) u36 36)⟩,⟨(R u90 Z1262 90),Z5094,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z6742,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R Z7498 u88 88),(R u1 Z414 1)⟩,⟨Z1494,(R Z5266 u84 84),Z1494,Z1494⟩,⟨(R u38 Z2363 38),(R Z6295 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3224,Z6853,Z3224,Z3224⟩⟩,⟨⟨Z708,Z4809,Z7596,Z708⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5701,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2610 49),Z6446,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,Z6988,Z3355,Z3355⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4979 u12 12) u76 76),Z7728,(R Z969 u81 81)⟩,⟨Z2029,Z5960,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6587,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,Z7104,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3848,(R Z7400 u88 88),(R u65 Z239 65)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5147,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2235,Z6123,Z2235,Z2235⟩,⟨Z3099,Z6785,Z3099,Z3099⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4672,(R Z7518 u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5310 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2393,Z6347,Z2393,Z2393⟩,⟨(R u127 Z3251 127),(R Z6887 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4880,Z7631,(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5747,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2669,Z6482,Z2669,Z2669⟩,⟨Z3420,Z7013,Z3420,Z3420⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5001 u12 12) u76 76),Z7763,(R Z1048 u22 22)⟩,⟨Z2104,Z5995,Z2104,Z2104⟩,⟨(R u104 Z2899 104),Z6623,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3663,Z7124,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z7129,(R u1 Z4 1)⟩,⟨(R u86 Z1058 86),(R (R Z5008 u12 12) u76 76),Z7768,(R u86 Z1058 86)⟩,⟨Z2110,Z6008,Z2110,Z2110⟩,⟨(R u49 Z2917 49),Z6660,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3866,(R Z7408 u88 88),(R u38 Z262 38)⟩,⟨(R u90 Z1330 90),Z5169,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2241,Z6131,Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R Z6793 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z492,Z4712,(R Z7523 u88 88),Z492⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5442,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2399 u102 102),(R Z6358 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3256 127),Z6892,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4888,Z7640,(R u79 Z744 79)⟩,⟨(R u100 Z1854 100),Z5818,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2678,Z6488,Z2678,Z2678⟩,⟨Z3462,Z7026,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3730,Z7159,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1133,(R (R Z5042 u12 12) u76 76),Z7837,Z1133⟩,⟨(R u44 Z2137 44),(R Z6047 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2977,Z6704,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z3992,Z7441,(R u79 Z334 79)⟩,⟨Z1381,Z5188,Z1381,Z1381⟩,⟨Z2326,Z6166,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6814,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4749 u12 12) u76 76),(R Z7554 u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5496,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2495 104),(R Z6388 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3272 63),(R Z6949 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4915 u12 12) u76 76),Z7674,(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z5845,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6526,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,Z7071,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7310 u88 88),(R u65 Z118 65)⟩,⟨Z1192,(R Z5062 u84 84),Z1192,Z1192⟩,⟨Z2153,Z6070,Z2153,Z2153⟩,⟨(R u90 Z3007 90),Z6725,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z380,(R (R Z4120 u12 12) u76 76),Z7484,Z380⟩,⟨(R u90 Z1421 90),(R Z5251 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6264,Z2351,Z2351⟩,⟨Z3208,Z6833,Z3208,Z3208⟩⟩,⟨⟨Z689,(R Z4779 u84 84),Z7582,Z689⟩,⟨(R Z1657 u88 88),Z5655,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6411,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨Z925,(R (R (R Z4935 u12 12) u76 76) u84 84),Z7697,Z925⟩,⟨(R (R u38 Z1946 38) u40 40),Z5869,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2820 63),Z6560,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3595,(R Z7091 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z7344,Z194⟩,⟨(R u90 Z1271 90),Z5127,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2185 u108 108),Z6100,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3068,(R Z6765 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4532,(R Z7503 u88 88),(R u65 Z440 65)⟩,⟨Z1500,(R Z5291 u84 84),Z1500,Z1500⟩,⟨(R u38 Z2368 38),Z6311,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3229,Z6862,Z3229,Z3229⟩⟩,⟨⟨Z716,Z4842,Z7604,Z716⟩,⟨(R Z1788 u36 36),Z5727,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),Z6456,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,Z6995,Z3376,Z3376⟩⟩,⟨⟨Z979,(R (R Z4987 u12 12) u76 76),Z7733,Z979⟩,⟨(R u104 Z2065 104),(R Z5976 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2872,Z6596,Z2872,Z2872⟩,⟨Z3635,Z7109,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7135,(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5029 u12 12) u76 76),Z7791,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2116,Z6023,Z2116,Z2116⟩,⟨(R u113 Z2940 113),Z6668,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3875,Z7413,(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5174,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u44 Z2254 44),Z6139,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3122 u108 108),(R Z6798 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4733 u12 12) u76 76),(R Z7529 u88 88),Z512⟩,⟨(R u86 Z1541 86),Z5456,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z6898,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4894,Z7646,(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5823,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6494,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3498,Z7034,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7167,(R u1 Z40 1)⟩,⟨Z1168,(R (R Z5046 u12 12) u76 76),Z7842,Z1168⟩,⟨Z2141,Z6052,Z2141,Z2141⟩,⟨(R Z2988 u26 26),Z6711,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4064 u12 12) u76 76),Z7452,(R u79 Z343 79)⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨Z2330,(R Z6238 u88 88),Z2330,Z2330⟩,⟨Z3177,Z6818,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4756,(R Z7562 u88 88),(R u79 Z656 79)⟩,⟨Z1617,Z5504,Z1617,Z1617⟩,⟨(R u49 Z2513 49),(R Z6393 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3292 127),(R Z6955 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4919 u12 12) u76 76),Z7683,(R u79 Z786 79)⟩,⟨Z1923,Z5850,Z1923,Z1923⟩,⟨Z2755,Z6532,Z2755,Z2755⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R Z7317 u88 88),(R u65 Z129 65)⟩,⟨Z1202,(R Z5068 u84 84),Z1202,Z1202⟩,⟨Z2167,Z6079,Z2167,Z2167⟩,⟨(R u63 Z3024 63),Z6730,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4196 u84 84),Z7488,(R u104 Z392 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5257 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u38 Z2356 38),Z6280,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3214,Z6838,Z3214,Z3214⟩⟩,⟨⟨Z694,(R Z4783 u84 84),Z7587,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6425,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨Z961,(R (R Z4955 u12 12) u76 76),Z7706,Z961⟩,⟨(R Z2002 u40 40),Z5891,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3602,Z7095,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,Z7360,(R u65 Z221 65)⟩,⟨(R u90 Z1317 90),Z5136,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2191 44),Z6112,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3083 44),Z6775,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R Z7509 u88 88),(R u65 Z449 65)⟩,⟨Z1516,(R Z5297 u84 84),Z1516,Z1516⟩,⟨Z2378,Z6326,Z2378,Z2378⟩,⟨(R u63 Z3239 63),Z6878,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z4853,Z7620,Z720⟩,⟨(R u100 Z1797 100),Z5735,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),Z6463,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7000,Z3397,Z3397⟩⟩,⟨⟨Z989,(R (R Z4991 u12 12) u76 76),Z7745,Z989⟩,⟨(R u104 Z2076 104),Z5983,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2884 u40 40),Z6608,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3642,Z7115,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,Z7142,(R u1 Z15 1)⟩,⟨(R u86 Z1112 86),(R (R Z5034 u12 12) u76 76),Z7805,(R u86 Z1112 86)⟩,⟨Z2125,Z6030,Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6692,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3879,Z7421,Z300⟩,⟨Z1344,Z5178,Z1344,Z1344⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6155,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u63 Z3128 63),(R Z6804 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4739 u12 12) u76 76),(R Z7537 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1545 90),Z5462,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6368 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6928,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),Z4902,Z7651,(R u79 Z752 79)⟩,⟨(R u38 Z1874 38),Z5829,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2719 49),Z6504,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,Z7056,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,Z7171,(R u1 Z89 1)⟩,⟨(R Z1179 u88 88),(R (R Z5051 u12 12) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨Z2992,Z6716,Z2992,Z2992⟩⟩,⟨⟨Z353,(R (R Z4092 u12 12) u76 76),Z7460,Z353⟩,⟨Z1393,(R Z5215 u84 84),Z1393,Z1393⟩,⟨Z2342,Z6246,Z2342,Z2342⟩,⟨Z3194,Z6823,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4766,(R Z7566 u88 88),(R u79 Z660 79)⟩,⟨Z1631,Z5508,Z1631,Z1631⟩,⟨(R u49 Z2522 49),(R Z6399 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3296 127),Z6960,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4925 u12 12) u76 76) u84 84),Z7687,(R u79 Z793 79)⟩,⟨(R u38 Z1932 38),Z5857,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2775 u22 22),Z6538,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3559,Z7081,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3794,Z7328,(R Z162 u12 12)⟩,⟨(R Z1256 u26 26),(R Z5072 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z6737,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4356,(R Z7493 u88 88),Z406⟩,⟨Z1465,(R Z5263 u84 84),Z1465,Z1465⟩,⟨Z2360,Z6291,Z2360,Z2360⟩,⟨Z3221,Z6845,Z3221,Z3221⟩⟩,⟨⟨Z705,Z4806,Z7593,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6438,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z6982,Z3351,Z3351⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z4963 u12 12) u76 76),Z7719,(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2007 104),Z5955,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6572,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,Z7099,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3843,Z7394,(R u65 Z232 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5144,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2209,Z6119,Z2209,Z2209⟩,⟨(R u44 Z3087 44),Z6781,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z459,Z4660,(R Z7513 u88 88),Z459⟩,⟨(R u86 Z1528 86),(R Z5307 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2386,Z6342,Z2386,Z2386⟩,⟨(R u127 Z3248 127),Z6882,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4858,Z7628,(R u15 Z727 15)⟩,⟨(R u100 Z1801 100),Z5740,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2654,Z6472,Z2654,Z2654⟩,⟨Z3415,Z7008,Z3415,Z3415⟩⟩,⟨⟨Z1037,(R (R Z4998 u12 12) u76 76),Z7756,Z1037⟩,⟨Z2086,Z5990,Z2086,Z2086⟩,⟨(R u104 Z2891 104),Z6619,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3649,Z7119,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,Z7148,(R u65 Z27 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5038 u12 12) u76 76),Z7813,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2133,Z6040,Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6699,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,Z7435,(R u15 Z318 15)⟩,⟨Z1367,Z5184,Z1367,Z1367⟩,⟨Z2300,Z6160,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6808,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z4745 u12 12) u76 76),(R Z7543 u88 88),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5490,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2466 44),(R Z6372 u88 88),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3268 63),Z6943,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4909 u12 12) u76 76),Z7663,(R u79 Z757 79)⟩,⟨Z1885,Z5833,Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6520,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,Z7067,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7303,(R u1 Z104 1)⟩,⟨Z1188,(R (R Z5055 u12 12) u76 76),Z1188,Z1188⟩,⟨(R u44 Z2149 44),Z6063,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2998 90),Z6720,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4104 u12 12) u76 76),Z7466,(R Z376 u40 40)⟩,⟨Z1403,(R Z5235 u84 84),Z1403,Z1403⟩,⟨Z2347,Z6255,Z2347,Z2347⟩,⟨Z3198,Z6828,Z3198,Z3198⟩⟩,⟨⟨Z677,(R Z4773 u84 84),Z7576,Z677⟩,⟨(R Z1653 u88 88),Z5607,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2532 113),Z6405,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),Z6967,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4931 u12 12) u76 76) u84 84),Z7693,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1942 38),Z5864,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6548,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3575,(R Z7085 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3800,Z7339,(R (R Z166 u12 12) u36 36)⟩,⟨(R u90 Z1264 90),Z5095,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2181,Z6095,Z2181,Z2181⟩,⟨(R u127 Z3057 127),Z6744,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R Z7499 u88 88),(R u1 Z415 1)⟩,⟨Z1495,(R Z5267 u84 84),Z1495,Z1495⟩,⟨Z2364,Z6298,Z2364,Z2364⟩,⟨Z3225,Z6854,Z3225,Z3225⟩⟩,⟨⟨Z710,Z4810,Z7597,Z710⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6448,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z6989,Z3357,Z3357⟩⟩,⟨⟨Z975,(R (R Z4980 u12 12) u76 76),Z7729,Z975⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5966,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2852 127),Z6588,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,Z7105,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z244,Z3849,(R Z7401 u88 88),Z244⟩,⟨(R u90 Z1326 90),Z5165,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2236 u108 108),Z6124,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,Z6789,Z3106,Z3106⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4684,(R Z7519 u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1532 90),(R Z5311 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2395 u102 102),(R Z6350 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3252 127),Z6888,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4882,Z7632,(R u15 Z739 15)⟩,⟨(R u100 Z1847 100),Z5749,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2670 u36 36),Z6483,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3452,Z7014,Z3452,Z3452⟩⟩,⟨⟨(R u86 Z1051 86),(R (R Z5004 u12 12) u76 76),Z7764,(R u86 Z1051 86)⟩,⟨Z2105,Z5996,Z2105,Z2105⟩,⟨(R u104 Z2902 104),Z6624,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3665,Z7125,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z7131,(R u1 Z5 1)⟩,⟨(R u86 Z1059 86),(R (R Z5009 u12 12) u76 76),Z7773,(R u86 Z1059 86)⟩,⟨Z2112,Z6015,Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3868,(R Z7409 u88 88),(R u38 Z265 38)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5170,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2243 44),Z6132,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3119,(R Z6794 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u90 Z495 90),Z4713,(R Z7525 u88 88),(R u90 Z495 90)⟩,⟨(R u90 Z1538 90),Z5443,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2400 u102 102),(R Z6359 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3257 127),Z6893,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4890,Z7641,(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5819,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2679 100),Z6490,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3464,Z7031,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,Z7160,(R u1 Z36 1)⟩,⟨Z1151,(R (R Z5043 u12 12) u76 76),Z7839,Z1151⟩,⟨(R u44 Z2138 44),(R Z6048 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2982,Z6707,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z335 79),Z4036,Z7445,(R u79 Z335 79)⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨Z2327,Z6168,Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z6815,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4750 u12 12) u76 76),(R Z7555 u88 88),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5498,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2503 u108 108),(R Z6390 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),(R Z6950 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4916 u12 12) u76 76),Z7675,(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),Z5847,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6528,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7072,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7311 u88 88),(R u65 Z126 65)⟩,⟨Z1199,(R Z5065 u84 84),Z1199,Z1199⟩,⟨Z2154,Z6071,Z2154,Z2154⟩,⟨(R u90 Z3010 90),Z6727,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u104 Z383 104),Z4173,Z7485,(R u104 Z383 104)⟩,⟨(R u90 Z1424 90),(R Z5254 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2352,Z6271,Z2352,Z2352⟩,⟨Z3209,Z6835,Z3209,Z3209⟩⟩,⟨⟨Z690,(R Z4780 u84 84),Z7584,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6412,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩,⟨⟨Z940,(R (R (R Z4936 u12 12) u76 76) u84 84),Z7701,Z940⟩,⟨Z1977,Z5870,Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z6562,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3596,(R Z7092 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3826,Z7349,(R u1 Z200 1)⟩,⟨Z1277,Z5131,Z1277,Z1277⟩,⟨(R Z2186 u108 108),Z6106,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,Z6767,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R Z7504 u88 88),(R u65 Z441 65)⟩,⟨Z1503,(R Z5294 u84 84),Z1503,Z1503⟩,⟨Z2371,Z6312,Z2371,Z2371⟩,⟨(R u63 Z3234 63),Z6871,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4847,Z7610,Z717⟩,⟨(R Z1789 u36 36),Z5728,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),Z6458,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z6997,Z3378,Z3378⟩⟩,⟨⟨Z980,(R (R Z4988 u12 12) u76 76),Z7739,Z980⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5978,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2880 u40 40),Z6599,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3637,Z7110,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7136,(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5030 u12 12) u76 76),Z7795,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2119,Z6024,Z2119,Z2119⟩,⟨(R u113 Z2943 113),Z6671,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3876,Z7415,(R u86 Z281 86)⟩,⟨(R u90 Z1337 90),Z5175,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6140,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3123 u108 108),(R Z6800 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4734 u12 12) u76 76) u84 84),(R Z7530 u88 88),(R u15 Z531 15)⟩,⟨Z1542,Z5457,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6899,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4898,Z7648,(R u79 Z749 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5824,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2700,Z6495,Z2700,Z2700⟩,⟨Z3500,Z7035,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7168,(R u1 Z42 1)⟩,⟨Z1174,(R (R Z5047 u12 12) u76 76),Z7849,Z1174⟩,⟨Z2142,Z6054,Z2142,Z2142⟩,⟨(R Z2989 u26 26),Z6712,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4072 u12 12) u76 76),Z7453,(R u79 Z344 79)⟩,⟨Z1389,(R Z5209 u84 84),Z1389,Z1389⟩,⟨Z2331,(R Z6240 u88 88),Z2331,Z2331⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R Z7563 u88 88),(R u79 Z657 79)⟩,⟨Z1628,Z5505,Z1628,Z1628⟩,⟨(R u49 Z2514 49),(R Z6394 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z6956 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4920 u12 12) u76 76),Z7684,(R u79 Z787 79)⟩,⟨(R u38 Z1929 38),Z5852,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2756 38),Z6534,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3547,Z7078,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z7318 u88 88),(R u65 Z130 65)⟩,⟨(R Z1204 u22 22),(R Z5069 u84 84),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2168,Z6080,Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z6732,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4232 u84 84),(R Z7489 u88 88),(R u104 Z394 104)⟩,⟨Z1447,(R Z5260 u84 84),Z1447,Z1447⟩,⟨(R u38 Z2357 38),Z6286,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,Z6840,Z3215,Z3215⟩⟩,⟨⟨Z695,Z4801,Z7588,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6427,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨Z962,(R (R Z4959 u12 12) u76 76),Z7708,Z962⟩,⟨Z2003,Z5918,Z2003,Z2003⟩,⟨(R u127 Z2837 127),Z6567,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3603,Z7096,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3831,Z7361,(R u65 Z225 65)⟩,⟨(R u90 Z1318 90),Z5137,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2193 44),(R Z6114 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3084,Z6776,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z450 65),Z4640,(R Z7510 u88 88),(R u65 Z450 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5299 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2380,Z6328,Z2380,Z2380⟩,⟨(R u63 Z3241 63),Z6879,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4854,Z7621,Z721⟩,⟨(R u100 Z1798 100),Z5736,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2645,Z6464,Z2645,Z2645⟩,⟨Z3399,Z7001,Z3399,Z3399⟩⟩,⟨⟨Z990,(R (R Z4995 u12 12) u76 76),Z7746,Z990⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5984,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2885 u40 40),Z6615,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3644,Z7116,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,Z7143,(R u1 Z18 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5035 u12 12) u76 76),Z7806,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2128,Z6031,Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6693,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,Z7422,(R u15 Z308 15)⟩,⟨Z1345,Z5179,Z1345,Z1345⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6156,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u63 Z3140 63),(R Z6805 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4740 u12 12) u76 76),(R Z7538 u88 88),(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),Z5463,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6369 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6929,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4904 u12 12) u76 76) u84 84),Z7656,(R u79 Z753 79)⟩,⟨(R u38 Z1875 38),Z5830,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2727 113),Z6510,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,Z7057,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,Z7172,(R u1 Z90 1)⟩,⟨(R Z1180 u88 88),(R (R Z5052 u12 12) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,Z6059,Z2146,Z2146⟩,⟨Z2994,(R Z6717 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z365,(R (R Z4093 u12 12) u76 76),Z7462,Z365⟩,⟨Z1394,(R Z5218 u84 84),Z1394,Z1394⟩,⟨Z2343,Z6248,Z2343,Z2343⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩,⟨⟨Z669,Z4767,Z7567,Z669⟩,⟨Z1644,Z5587,Z1644,Z1644⟩,⟨(R u49 Z2524 49),(R Z6400 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6961,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4926 u12 12) u76 76) u84 84),Z7688,(R u79 Z794 79)⟩,⟨(R u38 Z1933 38),Z5858,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2783 86),Z6539,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3560,(R Z7082 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3795,Z7331,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1259 u26 26),Z5090,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,Z6091,Z2172,Z2172⟩,⟨(R u127 Z3050 127),Z6738,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4368,(R Z7495 u88 88),(R u1 Z408 1)⟩,⟨Z1470,(R Z5264 u84 84),Z1470,Z1470⟩,⟨Z2361,Z6292,Z2361,Z2361⟩,⟨Z3222,Z6846,Z3222,Z3222⟩⟩,⟨⟨Z706,Z4807,Z7594,Z706⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6442,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z4964 u12 12) u76 76),Z7720,(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2009 104),Z5956,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6579,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,Z7101,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3845,(R Z7398 u88 88),(R u65 Z233 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5145,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2229,Z6120,Z2229,Z2229⟩,⟨(R u44 Z3091 44),Z6782,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4664,(R Z7514 u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1529,(R Z5308 u84 84),Z1529,Z1529⟩,⟨Z2387,Z6344,Z2387,Z2387⟩,⟨(R u127 Z3249 127),Z6883,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4877,Z7629,(R u15 Z728 15)⟩,⟨Z1808,Z5741,Z1808,Z1808⟩,⟨Z2665,Z6478,Z2665,Z2665⟩,⟨Z3417,Z7010,Z3417,Z3417⟩⟩,⟨⟨(R Z1045 u22 22),(R (R Z4999 u12 12) u76 76),Z7757,(R Z1045 u22 22)⟩,⟨Z2087,Z5991,Z2087,Z2087⟩,⟨Z2896,Z6620,Z2896,Z2896⟩,⟨Z3651,Z7120,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,Z7149,(R u65 Z28 65)⟩,⟨Z1129,(R (R Z5039 u12 12) u76 76),Z7815,Z1129⟩,⟨Z2134,Z6042,Z2134,Z2134⟩,⟨Z2961,Z6700,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z3885,Z7436,(R u15 Z320 15)⟩,⟨Z1369,Z5185,Z1369,Z1369⟩,⟨Z2317,Z6162,Z2317,Z2317⟩,⟨(R u127 Z3154 127),Z6809,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4746 u12 12) u76 76),(R Z7544 u88 88),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5491,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u44 Z2467 44),(R Z6378 u88 88),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3269 63),(R Z6946 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,(R (R Z4910 u12 12) u76 76),Z7664,Z758⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6522,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z7068 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7307 u88 88),(R u65 Z115 65)⟩,⟨Z1189,(R (R Z5056 u12 12) u76 76),Z1189,Z1189⟩,⟨(R u44 Z2150 44),Z6064,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3001 90),Z6721,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4108 u12 12) u76 76),Z7467,(R Z377 u40 40)⟩,⟨Z1412,(R Z5236 u84 84),Z1412,Z1412⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩,⟨⟨Z682,(R Z4776 u84 84),Z7577,Z682⟩,⟨(R Z1654 u88 88),Z5634,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2534 113),Z6406,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,Z6968,Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4932 u12 12) u76 76) u84 84),Z7694,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1943 38),Z5865,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6555,Z2806,Z2806⟩,⟨Z3582,(R Z7086 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3810,Z7340,(R (R Z167 u12 12) u36 36)⟩,⟨(R u90 Z1265 90),Z5098,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,Z6096,Z2182,Z2182⟩,⟨(R u127 Z3061 127),Z6745,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4508,(R Z7500 u88 88),(R u1 Z426 1)⟩,⟨Z1496,(R Z5285 u84 84),Z1496,Z1496⟩,⟨(R u38 Z2365 38),Z6302,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3226,Z6855,Z3226,Z3226⟩⟩,⟨⟨Z712,Z4811,Z7599,Z712⟩,⟨Z1782,Z5704,Z1782,Z1782⟩,⟨(R u113 Z2622 113),Z6450,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z6990,Z3359,Z3359⟩⟩,⟨⟨Z976,(R (R Z4984 u12 12) u76 76),Z7730,Z976⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5968,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2855,Z6591,Z2855,Z2855⟩,⟨Z3620,Z7106,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3854,(R Z7403 u88 88),Z247⟩,⟨(R u90 Z1327 90),Z5166,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2237 u108 108),Z6126,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,Z6790,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u26 26),Z4696,(R Z7520 u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),(R Z5312 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2396 u102 102),(R Z6354 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3253 127),Z6889,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4885,Z7633,(R u15 Z741 15)⟩,⟨(R u100 Z1848 100),Z5750,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2671 u36 36),Z6484,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3456,Z7015,Z3456,Z3456⟩⟩,⟨⟨(R u86 Z1052 86),(R (R Z5005 u12 12) u76 76),Z7765,(R u86 Z1052 86)⟩,⟨Z2107,Z5999,Z2107,Z2107⟩,⟨(R Z2907 u88 88),Z6627,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3666,Z7126,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7133,(R u1 Z6 1)⟩,⟨Z1065,(R (R Z5010 u12 12) u76 76),Z7774,Z1065⟩,⟨Z2113,Z6016,Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z6664,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3873,(R Z7410 u88 88),(R Z268 u22 22)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5171,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u44 Z2245 44),Z6135,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3120 u108 108),(R Z6795 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u90 Z504 90),Z4716,(R Z7527 u88 88),(R u90 Z504 90)⟩,⟨(R u90 Z1539 90),Z5451,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2401,(R Z6360 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z6895,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4891,Z7642,(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5821,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2681 100),Z6491,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3465,Z7032,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7161,(R u1 Z37 1)⟩,⟨Z1153,(R (R Z5044 u12 12) u76 76),Z7840,Z1153⟩,⟨(R u44 Z2139 44),Z6050,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2986,Z6708,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4052 u12 12) u76 76),Z7450,(R u79 Z340 79)⟩,⟨Z1383,Z5190,Z1383,Z1383⟩,⟨Z2328,Z6234,Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z6816,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4751 u84 84),(R Z7556 u88 88),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5502,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6391 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6951 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4917 u12 12) u76 76),Z7677,(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5848,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6530,Z2750,Z2750⟩,⟨Z3542,Z7073,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7314 u88 88),(R u65 Z127 65)⟩,⟨Z1200,(R Z5066 u84 84),Z1200,Z1200⟩,⟨Z2155,Z6072,Z2155,Z2155⟩,⟨(R Z3012 u114 114),Z6728,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u104 Z386 104),Z4176,Z7486,(R u104 Z386 104)⟩,⟨Z1427,(R Z5255 u84 84),Z1427,Z1427⟩,⟨(R u38 Z2353 38),Z6272,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3210,Z6836,Z3210,Z3210⟩⟩,⟨⟨Z691,(R Z4781 u84 84),Z7585,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5659,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6416,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,Z6973,Z3323,Z3323⟩⟩,⟨⟨Z941,(R (R Z4953 u12 12) u76 76),Z7702,Z941⟩,⟨(R Z1998 u40 40),Z5871,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2824 63),Z6563,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3598,(R Z7093 u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,Z7358,(R u1 Z201 1)⟩,⟨(R Z1287 u81 81),Z5134,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2188 u108 108),Z6108,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3074 44),Z6768,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4540,(R Z7506 u88 88),(R u65 Z446 65)⟩,⟨Z1504,(R Z5295 u84 84),Z1504,Z1504⟩,⟨Z2375,Z6316,Z2375,Z2375⟩,⟨(R u63 Z3235 63),Z6872,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,Z4848,Z7611,Z718⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6459,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z6998,Z3392,Z3392⟩⟩,⟨⟨Z987,(R (R Z4989 u12 12) u76 76),Z7742,Z987⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5980,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2882 u40 40),Z6600,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3639,Z7112,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3686,Z7137,(R u1 Z10 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5031 u12 12) u76 76),Z7796,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2121,Z6027,Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6672,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3877,Z7419,(R u86 Z287 86)⟩,⟨Z1341,Z5176,Z1341,Z1341⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6147,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3124,(R Z6802 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4736 u12 12) u76 76),(R Z7531 u88 88),(R u79 Z550 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5458,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6364 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),Z6900,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4900,Z7649,(R u79 Z750 79)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6496,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,Z7036,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7169,(R u1 Z44 1)⟩,⟨(R Z1176 u88 88),(R (R Z5049 u12 12) u76 76),Z7850,(R Z1176 u88 88)⟩,⟨Z2143,Z6055,Z2143,Z2143⟩,⟨(R Z2990 u26 26),Z6713,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4076 u12 12) u76 76),Z7457,(R u79 Z346 79)⟩,⟨Z1390,(R Z5210 u84 84),Z1390,Z1390⟩,⟨Z2338,Z6242,Z2338,Z2338⟩,⟨Z3188,Z6820,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),Z4764,(R Z7564 u88 88),(R u79 Z658 79)⟩,⟨Z1629,Z5506,Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R Z6396 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R Z6957 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4922 u12 12) u76 76) u84 84),Z7685,(R u79 Z788 79)⟩,⟨(R u38 Z1930 38),Z5853,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),Z6535,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3553,Z7079,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3774,(R Z7319 u88 88),Z139⟩,⟨(R Z1205 u22 22),(R Z5070 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2169,Z6087,Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R Z6734 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4240 u84 84),(R Z7490 u88 88),(R u104 Z397 104)⟩,⟨Z1452,(R Z5261 u84 84),Z1452,Z1452⟩,⟨Z2358,Z6288,Z2358,Z2358⟩,⟨Z3217,Z6842,Z3217,Z3217⟩⟩,⟨⟨Z702,Z4802,Z7589,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5683,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6428,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z6980,Z3327,Z3327⟩⟩,⟨⟨Z963,(R (R Z4960 u12 12) u76 76),Z7709,Z963⟩,⟨(R u104 Z2004 104),Z5930,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6568,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3604,Z7097,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3832,Z7374,(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5140,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u44 Z2197 44),(R Z6115 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3085 44),(R Z6779 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4648,(R Z7511 u88 88),(R u65 Z452 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5303 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2381,Z6334,Z2381,Z2381⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,Z4855,Z7622,Z722⟩,⟨(R u100 Z1799 100),Z5737,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2647,Z6470,Z2647,Z2647⟩,⟨Z3412,Z7006,Z3412,Z3412⟩⟩,⟨⟨(R Z992 u18 18),(R (R Z4996 u12 12) u76 76),Z7747,(R Z992 u18 18)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨Z2886,Z6616,Z2886,Z2886⟩,⟨Z3645,Z7117,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7144,(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5036 u12 12) u76 76),Z7807,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2130,Z6032,Z2130,Z2130⟩,⟨(R u113 Z2955 113),Z6695,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z7426,(R u15 Z309 15)⟩,⟨Z1364,Z5182,Z1364,Z1364⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6158,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 Z3151 127),Z6806,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4743 u12 12) u76 76),(R Z7540 u88 88),(R u79 Z557 79)⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6938,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4906 u12 12) u76 76),Z7657,(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),Z5831,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2731 113),Z6518,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3514,Z7064,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7293 u88 88),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z5053 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u44 Z2147 44),Z6060,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2995 90),Z6718,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z370,(R (R Z4096 u12 12) u76 76),Z7464,Z370⟩,⟨Z1399,(R Z5220 u84 84),Z1399,Z1399⟩,⟨Z2344,Z6250,Z2344,Z2344⟩,⟨Z3196,Z6826,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4771 u84 84),Z7568,Z671⟩,⟨Z1645,Z5597,Z1645,Z1645⟩,⟨(R u113 Z2530 113),Z6402,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z6962,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4929 u12 12) u76 76) u84 84),Z7689,(R Z810 u76 76)⟩,⟨(R u38 Z1934 38),Z5859,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2788 86),Z6540,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3561,(R Z7083 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3797,Z7333,(R Z164 u36 36)⟩,⟨(R Z1260 u26 26),Z5091,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2179,Z6092,Z2179,Z2179⟩,⟨(R u127 Z3051 127),Z6739,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4424,(R Z7497 u88 88),(R u1 Z411 1)⟩,⟨Z1471,(R Z5265 u84 84),Z1471,Z1471⟩,⟨(R u38 Z2362 38),(R Z6294 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3223,Z6847,Z3223,Z3223⟩⟩,⟨⟨Z707,Z4808,Z7595,Z707⟩,⟨(R Z1736 u36 36),Z5698,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2608 49),Z6444,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,Z6986,Z3353,Z3353⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z4965 u12 12) u76 76),Z7727,(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2010 104),Z5959,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,Z7103,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3847,(R Z7399 u88 88),(R u65 Z238 65)⟩,⟨(R u90 Z1324 90),Z5146,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨Z3093,Z6783,Z3093,Z3093⟩⟩,⟨⟨(R Z481 u12 12),Z4668,(R Z7516 u88 88),(R Z481 u12 12)⟩,⟨Z1530,(R Z5309 u84 84),Z1530,Z1530⟩,⟨Z2390,Z6346,Z2390,Z2390⟩,⟨(R u127 Z3250 127),Z6886,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4879,Z7630,(R u15 Z732 15)⟩,⟨Z1817,Z5746,Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z6479,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,Z7012,Z3418,Z3418⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5000 u12 12) u76 76),Z7758,(R Z1046 u22 22)⟩,⟨Z2095,Z5992,Z2095,Z2095⟩,⟨(R u104 Z2897 104),Z6622,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3661,Z7122,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3726,Z7150,(R u65 Z30 65)⟩,⟨Z1130,(R (R Z5040 u12 12) u76 76),Z7816,Z1130⟩,⟨Z2135,Z6043,Z2135,Z2135⟩,⟨Z2965,Z6702,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3976 u12 12) u76 76),Z7438,(R u79 Z328 79)⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨Z2318,Z6163,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6810,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4747 u12 12) u76 76),(R Z7545 u88 88),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5492,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2478 u40 40),(R Z6380 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z6947 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4913 u12 12) u76 76),Z7665,(R u15 Z760 15)⟩,⟨Z1911,Z5837,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6523,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,Z7069,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7308 u88 88),(R u65 Z116 65)⟩,⟨Z1190,(R Z5058 u84 84),Z1190,Z1190⟩,⟨(R u44 Z2151 44),Z6067,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3003,Z6722,Z3003,Z3003⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4112 u12 12) u76 76),Z7476,(R Z378 u40 40)⟩,⟨(R Z1416 u26 26),(R Z5240 u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2349,Z6260,Z2349,Z2349⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩,⟨⟨Z683,(R Z4777 u84 84),Z7578,Z683⟩,⟨Z1655,Z5636,Z1655,Z1655⟩,⟨(R u113 Z2535 113),Z6407,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6969,Z3317,Z3317⟩⟩,⟨⟨Z917,(R (R (R Z4933 u12 12) u76 76) u84 84),Z7695,Z917⟩,⟨(R u38 Z1944 38),Z5867,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),Z6556,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3587,(R Z7087 u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3813,Z7341,(R u100 Z174 100)⟩,⟨(R u90 Z1267 90),Z5099,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u108 108),Z6098,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),Z6746,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R Z7501 u88 88),(R u65 Z434 65)⟩,⟨Z1497,(R Z5288 u84 84),Z1497,Z1497⟩,⟨(R u38 Z2366 38),Z6306,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3227,Z6860,Z3227,Z3227⟩⟩,⟨⟨Z714,Z4812,Z7601,Z714⟩,⟨(R Z1786 u36 36),Z5706,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2623 113),Z6454,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z6992,Z3372,Z3372⟩⟩,⟨⟨Z977,(R (R Z4985 u12 12) u76 76),Z7731,Z977⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5972,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2859,Z6592,Z2859,Z2859⟩,⟨Z3632,Z7107,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z249,Z3861,(R Z7405 u88 88),Z249⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5167,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2238 u108 108),Z6128,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,Z6791,Z3112,Z3112⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4700,(R Z7521 u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨(R u86 Z1534 86),Z5431,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2397,(R Z6356 u88 88),Z2397,Z2397⟩,⟨(R u127 Z3254 127),Z6890,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4886,Z7635,(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5751,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2672 u36 36),Z6486,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3458,Z7024,Z3458,Z3458⟩⟩,⟨⟨(R u86 Z1053 86),(R (R Z5006 u12 12) u76 76),Z7766,(R u86 Z1053 86)⟩,⟨Z2108,Z6000,Z2108,Z2108⟩,⟨Z2912,Z6628,Z2912,Z2912⟩,⟨Z3668,Z7127,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40870 ok40870)
