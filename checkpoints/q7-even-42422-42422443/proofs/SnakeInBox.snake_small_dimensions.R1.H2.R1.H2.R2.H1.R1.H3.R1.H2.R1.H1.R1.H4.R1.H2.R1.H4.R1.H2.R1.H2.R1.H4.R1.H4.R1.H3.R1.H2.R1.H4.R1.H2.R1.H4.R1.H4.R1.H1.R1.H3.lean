import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s30316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318145765392) (lf 7748515314347014651954) (lf 57349)) (node (lf 1400875) (lf 927825091357147160) (lf 1400875) (lf 1400875)) (node (lf 131956429406352) (lf 927851479636213832) (lf 131956429406352) (lf 131956429406352)) (node (lf 8389615707) (lf 1098986074036666436) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140957195) (lf 927848738507571264) (lf 1098987168515031110) (lf 1140957195)) (node (lf 33538930286613) (lf 9150449837458353291292) (lf 33538930286613) (lf 33538930286613)) (node (lf 2072795) (lf 9150666047623862812768) (lf 2072795) (lf 2072795)) (node (lf 17249050873) (lf 882798990016725000) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836931262867980292) (lf 7600761199080276983824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389140541) (lf 9150512897748741242926) (lf 8389140541) (lf 8389140541)) (node (lf 13282196222757368004680) (lf 1004418175020449804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 9002812825677532119052) (lf 3195187) (lf 3195187))) (node (node (lf 86322065875085) (lf 7379400274593406222360) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 8855301946572114755638) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577896691) (lf 945860936517435434) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 8707709960891962720276) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 1116999920173121560) (lf 891816085010481208) (lf 1204363)) (node (lf 7315365901) (lf 9150548914451132366872) (lf 7315365901) (lf 7315365901)) (node (lf 1728661) (lf 9298140907827865796680) (lf 1728661) (lf 1728661)) (node (lf 68727329366077) (lf 1062960569982378058) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154255887) (lf 117660831105100) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 7896134290838605381660) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 105015306240008) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 129749620293640) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 7896017190651223769104) (lf 1237015) (lf 1237015)) (node (lf 864795044787683484) (lf 8855256909476329340980) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15772246187) (lf 81370236256276) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 8855220865286147522584) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 9298276005921082507318) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724936101522781798452) (lf 1062954527366152242) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3178857) (lf 93462246801446) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1613957) (lf 878307492130979886) (lf 129749620686904) (lf 1613957)) (node (lf 16174817455) (lf 783712102170083356) (lf 16174817455) (lf 16174817455)) (node (lf 135804116066455) (lf 1008926169741606988) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 1099008064269221996) (lf 1056863) (lf 1056863))) (node (node (lf 18143082815497) (lf 1080981571400237142) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136281) (lf 7084360467899201519662) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 12818645000) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 111057654333448) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 8855301925681393827856) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268288241696) (lf 900818886621462580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554573168868) (lf 122605479460884) (lf 138554573168868) (lf 138554573168868)) (node (lf 3227975) (lf 1062926485121990668) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 819738700165857304) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 9298167921729048674362) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 14966128696) (lf 2023543) (lf 2023543)) (node (lf 3195253) (lf 909834881834975270) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1138699) (lf 900827140072210486) (lf 1062952873401057340) (lf 1138699)) (node (lf 100617462112403) (lf 7084387479601361141788) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956272712) (lf 9150593980134220103758) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2023647) (lf 846758097832804360) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 7379382255796850196496) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 7379562416274619760686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 860285394758287372) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 8707529812508821061644) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 8265069165716397735952) (lf 10537361547) (lf 10537361547)) (node (lf 97926681079912863791333380) (lf 9150566944242804670516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70926084186217) (lf 122609103093798) (lf 70926084186217) (lf 70926084186217)) (node (lf 3457359) (lf 7748434233061047418900) (lf 3457359) (lf 3457359))) (node (node (lf 12953329817) (lf 864774696439644184) (lf 12953329817) (lf 12953329817)) (node (lf 16040714439) (lf 1080969471202000960) (lf 16040714439) (lf 16040714439)) (node (lf 66528440393833) (lf 1098983325056270396) (lf 66528440393833) (lf 66528440393833)) (node (lf 3359103) (lf 846770195413827626) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548869) (lf 783709902542848024) (lf 7748524321546269409330) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1080947480969445400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618214931) (lf 1080973869248512072) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 945864779774967878) (lf 8255135803) (lf 8255135803))) (node (node (lf 5167521805) (lf 1080971125838446656) (lf 1098989367538286666) (lf 5167521805)) (node (lf 11363716799950966136852) (lf 8043681221830785957916) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1843357) (lf 122605479125012) (lf 1843357) (lf 1843357)) (node (lf 17249018081) (lf 846774590507466760) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876947) (lf 9297861653864642740240) (lf 10268876947) (lf 10268876947)) (node (lf 68723570810909) (lf 9150548926545760272430) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742795) (lf 1062954524816015372) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 945832893065134092) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 8264843990133075312664) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880243) (lf 122606955855914) (lf 16577880243) (lf 16577880243)) (node (lf 3375457) (lf 882786897804951572) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 878307490923020316) (lf 1098981670956531768) (lf 1089541)) (node (lf 1351139265865924620) (lf 9150566928849641881624) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 2007237) (lf 9150666034429723279432) (lf 2007237) (lf 2007237)) (node (lf 14020102025499227553852) (lf 115455701016658) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301985295) (lf 131954482479180) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 9298086840443081441308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843361) (lf 6375800840) (lf 1843361) (lf 1843361)) (node (lf 3211529) (lf 909830483788398600) (lf 3211529) (lf 3211529))) (node (node (lf 3691175943) (lf 9150395787665754980368) (lf 3691175943) (lf 3691175943)) (node (lf 1135012671898681500) (lf 8855274923874838855732) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 62129722712141) (lf 882810540257738772) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473729) (lf 9002893890470824935436) (lf 3473729) (lf 3473729))) (node (node (lf 1319055) (lf 6862999526919656341528) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 8043645209526441345082) (lf 1663051) (lf 1663051)) (node (lf 136905641320629) (lf 122608163455032) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342697) (lf 1098976173398310950) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4765048839) (lf 963877534318641198) (lf 7453367414664683094076) (lf 4765048839)) (node (lf 1974417) (lf 9150368772665060474908) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 1080987063388209228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 909407) (lf 76968364179464) (lf 909407) (lf 909407))) (node (node (lf 1224996691971768328) (lf 1080983770423492698) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023577) (lf 9150395804158429397038) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 129749620613128) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 1098993765584617480) (lf 3375389) (lf 3375389))) (node (node (lf 3825410057) (lf 7896107262643771342864) (lf 3825410057) (lf 3825410057)) (node (lf 1153027620231151776) (lf 9298059832039456702516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584210991) (lf 1098983322371915796) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 846758097832951828) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 8855256894083166552088) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 900825483691229248) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986667575) (lf 134148203995192) (lf 7986667575) (lf 7986667575)) (node (lf 3252619) (lf 134148204068902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 1080971125167358006) (lf 891820485338775620) (lf 9597722763)) (node (lf 133603213631667) (lf 7896044218846057807900) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 9150566962934502342742) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445859000902036996286) (lf 1062930883167813640) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013707411) (lf 8043465042451602014224) (lf 12013707411) (lf 12013707411)) (node (lf 4362575931) (lf 9298023799943902789678) (lf 4362575931) (lf 4362575931)) (node (lf 7047274567) (lf 122604942196748) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 846753699786440716) (lf 3162411) (lf 3162411))) (node (node (lf 12550627467) (lf 9150548910053085855760) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 9150666023434607001652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657395039200723052) (lf 129755190755366) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195219) (lf 882786895388934164) (lf 3195219) (lf 3195219))) (node (node (lf 15101075617) (lf 8265006119719660945432) (lf 15101075617) (lf 15101075617)) (node (lf 16174932169) (lf 8265105220901695832128) (lf 16174932169) (lf 16174932169)) (node (lf 66528306077753) (lf 909834889686761540) (lf 66528306077753) (lf 66528306077753)) (node (lf 3506559) (lf 882798992432857130) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304192119652376) (lf 909824988243640370) (lf 77978150488493595035746308)) (node (lf 102266259726474) (lf 8043708241229526974488) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512451469747699730) (lf 8043708267617806041160) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980598971) (lf 1062972120894373958) (lf 16980598971) (lf 16980598971))) (node (node (lf 702640716170477700) (lf 927851487487967304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170901) (lf 9298059818845317169180) (lf 12148170901) (lf 12148170901)) (node (lf 1826911) (lf 122604941836296) (lf 1826911) (lf 1826911)) (node (lf 9482761497348356702400) (lf 97863514603528) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 99516339658901) (lf 7895990169053459496976) (lf 99516339658901) (lf 99516339658901)) (node (lf 139101174472891) (lf 9298167915131978907694) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235)) (node (lf 3178809) (lf 7231970430594467725324) (lf 3178809) (lf 3178809))) (node (node (lf 6936696433977169445004) (lf 6715398552731947221016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899528773) (lf 1116992771199696950) (lf 4899528773) (lf 4899528773)) (node (lf 9224480056519836713138) (lf 1099000916034355242) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490145) (lf 8707754996888236507156) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 927848736091652124) (lf 1062957271447273528) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 9298167903037351002136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134154513055892) (lf 981897974504865868) (lf 134154513055892) (lf 134154513055892)) (node (lf 17249050861) (lf 1062972121699680338) (lf 17249050861) (lf 17249050861))) (node (node (lf 11745222795) (lf 138551552344140) (lf 11745222795) (lf 11745222795)) (node (lf 135252682399922) (lf 9298122869240100470812) (lf 135252682399922) (lf 135252682399922)) (node (lf 942183) (lf 107764957872136) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 1098981670956531720) (lf 3326221) (lf 3326221))) (node (node (lf 12282175639) (lf 8264961079325340647440) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 864790089602433076) (lf 516143) (lf 516143)) (node (lf 7584194637) (lf 1004411578487455764) (lf 7584194637) (lf 7584194637)) (node (lf 3178821) (lf 9002902897670079692812) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 7896017195049270280216) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 9298023806540972556346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980582645) (lf 108864469516344) (lf 16980582645) (lf 16980582645)) (node (lf 3375473) (lf 6979780646) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13745036271621) (lf 878307492533633076) (lf 9002893916859104002108) (lf 13745036271621)) (node (lf 32439284441139) (lf 810733699934355484) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510272537) (lf 1135039055815114828) (lf 6510272537) (lf 6510272537)) (node (lf 2105583) (lf 882782497342062600) (lf 2105583) (lf 2105583))) (node (node (lf 1187981) (lf 1135030264486920288) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 8264961095818015064110) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 134155384815624) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 666609713215078412) (lf 3522845) (lf 3522845))) (node (node (lf 10268885140) (lf 9150485859658302554128) (lf 10268885140) (lf 10268885140)) (node (lf 680003) (lf 1080962874132234292) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 122607492284454) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 1062930883167961108) (lf 3293515) (lf 3293515))) (node (node (lf 4362346513) (lf 7379535382582227583000) (lf 4362346513) (lf 4362346513)) (node (lf 1495254455082844172) (lf 8265042170506912530496) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16712130743) (lf 1004411581171810364) (lf 16712130743) (lf 16712130743)) (node (lf 3219847) (lf 7231925411090868355114) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476787339) (lf 963877535123947578) (lf 9002920942854914785348) (lf 11476787339)) (node (lf 1089973376486105234) (lf 9297996768450533867548) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14698569931) (lf 9150666042126304673878) (lf 14698569931) (lf 14698569931)) (node (lf 8658067553) (lf 108856349081608) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 9297843639466133225488) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 8855337970971087274030) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 882810539720867852) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 1098955282677284876) (lf 3506477) (lf 3506477))) (node (node (lf 15944730714125) (lf 9150593946049359642640) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 8043618185729653817398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974511) (lf 105014769418282) (lf 1974511) (lf 1974511)) (node (lf 3359063) (lf 81370840236052) (lf 3359063) (lf 3359063))) (node (node (lf 417827) (lf 900803493458673688) (lf 417827) (lf 417827)) (node (lf 16174932113) (lf 8855419045659984740416) (lf 16174932113) (lf 16174932113)) (node (lf 8121032761) (lf 945863680263340100) (lf 8121032761) (lf 8121032761)) (node (lf 878301992559493136) (lf 891810587452309554) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1597573) (lf 963877532842246168) (lf 1062947375842918450) (lf 1597573)) (node (lf 1053944579064422538) (lf 9298086838244058185752) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 16846250171) (lf 111057654505546) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771571798148) (lf 1080973874818842696) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443220149) (lf 1008892084881031196) (lf 16443220149) (lf 16443220149)) (node (lf 778319) (lf 12818104328) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 108856349229064) (lf 3219847) (lf 3219847))) (node (node (lf 12147957909) (lf 6862999522521609830416) (lf 12147957909) (lf 12147957909)) (node (lf 106115557138589) (lf 7084369478396991160372) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040943819) (lf 1004396185324437524) (lf 16040943819) (lf 16040943819)) (node (lf 3326265) (lf 846753702739410956) (lf 3326265) (lf 3326265))) (node (node (lf 778273) (lf 783709903146827800) (lf 778273) (lf 778273)) (node (lf 4899528713) (lf 8265123229802647207990) (lf 4899528713) (lf 4899528713)) (node (lf 13724936103172250681444) (lf 882803389875388466) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3195235) (lf 945837292588253204) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1155205) (lf 1080971123422527516) (lf 1062960569982206008) (lf 1155205)) (node (lf 1071961176664260750) (lf 6641611578635998052380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151127) (lf 1135020364117164108) (lf 5839151127) (lf 5839151127)) (node (lf 16980484285) (lf 129757338239080) (lf 16980484285) (lf 16980484285))) (node (node (lf 13892968591) (lf 1117005970372755534) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 9298167905236374257692) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 111057050353672) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1062957271447273480) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 8264979093723850162192) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 8265006135112823734324) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 945837291984273428) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 9002920912068589207564) (lf 3293509) (lf 3293509))) (node (node (lf 1564823) (lf 9297969744653746339864) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 1135009369000869946) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712114357) (lf 122609103093816) (lf 16712114357) (lf 16712114357)) (node (lf 3506545) (lf 891816085010481190) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79791760533807327459983364) (lf 1116991671687872547) (lf 909830485801779260) (lf 79791760533807327459983364)) (node (lf 92487031319406406334308386) (lf 9297969746852769595420) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120967241) (lf 9150548944137946316878) (lf 8120967241) (lf 8120967241)) (node (lf 2056431) (lf 1062926485121237000) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 6641512492847125954576) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 8264979110216524578862) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 105012756004876) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 7231790286609372577804) (lf 3473695) (lf 3473695))) (node (node (lf 6107144219) (lf 1080943082922934288) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 9150512901047276126260) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 122608163455014) (lf 16040714415) (lf 16040714415)) (node (lf 3457357) (lf 801722101290909716) (lf 3457357) (lf 3457357))) (node (node (lf 10805813393) (lf 8855274908481676066840) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 927847081589702720) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781943) (lf 1004418178241675324) (lf 16577781943) (lf 16577781943)) (node (lf 3441021) (lf 93465468141610) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13624500363) (lf 900827140743299136) (lf 9003074065242245660740) (lf 13624500363)) (node (lf 64325255864371) (lf 7896071240443822080028) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 9150593986731289870426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 134148203528200) (lf 8658034753) (lf 8658034753))) (node (node (lf 29139004497941) (lf 6862891436130552741904) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362575925) (lf 1008901980485681198) (lf 4362575925) (lf 4362575925)) (node (lf 66528037642313) (lf 909804096918732812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457327) (lf 6936777489418304241676) (lf 3457327) (lf 3457327))) (node (node (lf 10478020867438799962132) (lf 6420169582758764707864) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393167559) (lf 7379562420672666271798) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852679251) (lf 882798991828877354) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 7305757411287486660628) (lf 3277145) (lf 3277145))) (node (node (lf 15302295684) (lf 8265042148516679974936) (lf 15302295684) (lf 15302295684)) (node (lf 16175079569) (lf 9298167925027583557696) (lf 16175079569) (lf 16175079569)) (node (lf 140754200477940) (lf 122608700686404) (lf 140754200477940) (lf 140754200477940)) (node (lf 927848735286345744) (lf 8707709977384637136946) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 90117) (lf 702645107102547992) (lf 882803390479368242) (lf 90117)) (node (lf 3959808043) (lf 963853888912982040) (lf 3959808043) (lf 3959808043)) (node (lf 131956429357200) (lf 963880277192048712) (lf 131956429357200) (lf 131956429357200)) (node (lf 8389615675) (lf 1098986069003329604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140957189) (lf 963877535526600768) (lf 945866979402203210) (lf 1140957189)) (node (lf 64325524332597) (lf 9298023790048298139676) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794205) (lf 9298240000213807661152) (lf 1794205) (lf 1794205)) (node (lf 17249050865) (lf 891806189405683720) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931263069331460) (lf 8264843985735028801552) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723839311901) (lf 9298086850338686091310) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044872) (lf 105012756545548) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277107) (lf 846753699786588172) (lf 3277107) (lf 3277107))) (node (node (lf 10537361549) (lf 702645109854011416) (lf 10537361549) (lf 10537361549)) (node (lf 127007486173319) (lf 9150449851752004452406) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846332147) (lf 1004418177033715754) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 9002857866071852417044) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 1135014318682636312) (lf 909830483788398648) (lf 1597579)) (node (lf 164930771042316) (lf 9298122867041077215256) (lf 164930771042316) (lf 164930771042316)) (node (lf 16443400389) (lf 8855446071655795523656) (lf 16443400389) (lf 16443400389)) (node (lf 14020102025499227619436) (lf 1098989367538212938) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301739535) (lf 119859854393420) (lf 5301739535) (lf 5301739535)) (node (lf 31339772698647) (lf 8043708243428550230044) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843297) (lf 122607492284424) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 134148203675656) (lf 3350935) (lf 3350935))) (node (node (lf 3691192343) (lf 8043591143241168617488) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898730676) (lf 9150404814656219037748) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9224444023324234301610) (lf 122605479067668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 7748515293456293724172) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 9150368770466037219352) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028745) (lf 7379562422871689527354) (lf 7047028745) (lf 7047028745)) (node (lf 13724936103172250566708) (lf 1062972119552196658) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3211625) (lf 846770192460890150) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 900827139535339566) (lf 134148204068920) (lf 1105927)) (node (lf 16174669969) (lf 7895990175650529263644) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951430) (lf 1080983764853276748) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 1099008059235991647) (lf 1007727) (lf 1007727))) (node (node (lf 1224988445433233416) (lf 1117010368419266646) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953542169) (lf 810743595539005486) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 6980100104) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1062960569982205960) (lf 3277077) (lf 3277077))) (node (node (lf 31337759285257) (lf 9150449830861283524624) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 7896107282434980642868) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 1062954525352886292) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 1098955282677825548) (lf 3260743) (lf 3260743))) (node (node (lf 2214830105) (lf 7600878297068635340824) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710789) (lf 9150666026733141884986) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147507) (lf 129755190755384) (lf 8121147507) (lf 8121147507)) (node (lf 3277173) (lf 1062957271447273510) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2885787659) (lf 107214598144054) (lf 1098981670956892220) (lf 2885787659)) (node (lf 133602945179827) (lf 7379535384781250838556) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549291054145536024) (lf 9150666037728258162766) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2023615) (lf 882786895388639240) (lf 2023615) (lf 2023615))) (node (node (lf 82814444134824463330082835) (lf 684626313297985552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150619963546) (lf 864786791067549742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2007269) (lf 1004400582834143244) (lf 2007269) (lf 2007269)) (node (lf 3260711) (lf 9002677717688710758412) (lf 3260711) (lf 3260711))) (node (node (lf 12550643867) (lf 9150512881256066826256) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 8855446060660679245876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13577380161132323242088) (lf 122609640030246) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 801722104512135188) (lf 3490127) (lf 3490127))) (node (node (lf 15100813465) (lf 7600923333064909127704) (lf 15100813465) (lf 15100813465)) (node (lf 13893165199) (lf 1116998268757835840) (lf 13893165199) (lf 13893165199)) (node (lf 8121147497) (lf 1099000917242314812) (lf 8121147497) (lf 8121147497)) (node (lf 3383707) (lf 9002857878166480322602) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 878297595049787416) (lf 891810589734125618) (lf 90119)) (node (lf 102816082649227) (lf 1116976278525280280) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026183699) (lf 1117002666804346952) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599027) (lf 108858631249990) (lf 16980599027) (lf 16980599027))) (node (node (lf 5167620109) (lf 1116999922857476160) (lf 9003074068540780544074) (lf 5167620109)) (node (lf 12685058227) (lf 8265042150715703230492) (lf 12685058227) (lf 12685058227)) (node (lf 16980385949) (lf 14965792824) (lf 16980385949) (lf 16980385949)) (node (lf 17249018049) (lf 891810587452260360) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312403) (lf 6641611572038928285712) (lf 10537312403) (lf 10537312403)) (node (lf 8389107741) (lf 9298122879135705120814) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 1062972117002059788) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 76972793724940) (lf 3359031) (lf 3359031))) (node (node (lf 10537312397) (lf 8855139800492854706200) (lf 10537312397) (lf 10537312397)) (node (lf 8486466154191170060422) (lf 9298059833138968330294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846315731) (lf 1062954526829281322) (lf 16846315731) (lf 16846315731)) (node (lf 3408225) (lf 8707745989688981749780) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 900827138327379996) (lf 891820483057057848) (lf 872488965)) (node (lf 164933992415244) (lf 9298140881439586730008) (lf 164933992415244) (lf 164933992415244)) (node (lf 1613973) (lf 9298239987019668127816) (lf 1613973) (lf 1613973)) (node (lf 14020102025498824900668) (lf 122609640210514) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 9731956875) (lf 136347495530531) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 8265105201110486532124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843877) (lf 14965735432) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 945859281344233480) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 9297969740255699828752) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 9150422829054728552500) (lf 532543) (lf 532543)) (node (lf 7584194667) (lf 882786897200971796) (lf 7584194667) (lf 7584194667)) (node (lf 3506497) (lf 7453376395475658784780) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 7084360455804573614104) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 8265006138411358617658) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104664576181) (lf 107764957872184) (lf 139104664576181) (lf 139104664576181)) (node (lf 3244397) (lf 103358120001574) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 981891932828155950) (lf 7748515319844572790844) (lf 13355835527)) (node (lf 16174817425) (lf 9297942725255005323292) (lf 16174817425) (lf 16174817425)) (node (lf 9076798001593970114710) (lf 1117015860944044108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 801717702841434120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956877) (lf 1117012567442522202) (lf 9731956877) (lf 9731956877)) (node (lf 11511056563710617616408) (lf 9297969756748374245422) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990851) (lf 129757338238984) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 129749620686856) (lf 3391773) (lf 3391773))) (node (node (lf 87971199107220) (lf 8043681215233716191248) (lf 87971199107220) (lf 87971199107220)) (node (lf 565315) (lf 963869282075770932) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 1099000914557960212) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 882786895388786708) (lf 3195211) (lf 3195211))) (node (node (lf 2214797329) (lf 9150404799263056248856) (lf 2214797329) (lf 2214797329)) (node (lf 1495237412451287052) (lf 7600959383852160712768) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130803) (lf 134155384815672) (lf 16712130803) (lf 16712130803)) (node (lf 3408249) (lf 1099008059235991590) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10403029131) (lf 1116999922186387510) (lf 8707755023276515573828) (lf 10403029131)) (node (lf 837769598330101906) (lf 8264979100320919928860) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12765570287405265141786) (lf 8855446079352376918102) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105473) (lf 1098959680723648520) (lf 2105473) (lf 2105473))) (node (node (lf 14161191059) (lf 8264825971336519286800) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 900815588086579246) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 860290892316508172) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 882782497342275596) (lf 3326251) (lf 3326251))) (node (node (lf 14698373275) (lf 9298122862643030704144) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723048) (lf 129757338239014) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227987) (lf 891794094777892884) (lf 3227987) (lf 3227987))) (node (node (lf 8265006124671490523280) (lf 8855301930079440338968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893181585) (lf 9150548936441364922432) (lf 13893181585) (lf 13893181585)) (node (lf 8121131065) (lf 909834883244310596) (lf 8121131065) (lf 8121131065)) (node (lf 3539327) (lf 891806191687614506) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 9002920932959310135346) (lf 1106053)) (node (lf 128655344124075) (lf 8265069170114444247064) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470512453668770955282) (lf 9150512912042392404040) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739))) (node (node (lf 79174300680324) (lf 963880284506996808) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443154611) (lf 927827290380402716) (lf 16443154611) (lf 16443154611)) (node (lf 794719) (lf 105013292728328) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 1098976173398310920) (lf 3162371) (lf 3162371))) (node (node (lf 10537345173) (lf 8264925050528321617936) (lf 10537345173) (lf 10537345173)) (node (lf 103916399665309) (lf 9150666020136072118318) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846266603) (lf 105013292875796) (lf 16846266603) (lf 16846266603)) (node (lf 3211577) (lf 7305757406889440149516) (lf 3211577) (lf 3211577))) (node (node (lf 270363) (lf 6862972505321892069400) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 9150512902146787754038) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 105015306289202) (lf 2007157) (lf 2007157)) (node (lf 3514795) (lf 909808495569223700) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 108858631045176) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 9150666008041444212760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 1008919572671742028) (lf 1761367) (lf 1761367)) (node (lf 17249050813) (lf 1098993770618060882) (lf 17249050813) (lf 17249050813))) (node (node (lf 13892706443) (lf 963883583041880142) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161174) (lf 8265123215508996046876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942187) (lf 107758515421192) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 891820483057057800) (lf 3375377) (lf 3375377))) (node (node (lf 14429659287) (lf 9150404794865009737744) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 7600923348458071916596) (lf 1581247) (lf 1581247)) (node (lf 8389501029) (lf 909808494965243924) (lf 8389501029) (lf 8389501029)) (node (lf 3195205) (lf 7748542315054057996300) (lf 3195205) (lf 3195205))) (node (node (lf 1564827) (lf 8264952076524132401176) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 900822185156345914) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028021) (lf 122608834625592) (lf 139104933028021) (lf 139104933028021)) (node (lf 3408241) (lf 129749620293670) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40133315338245) (lf 107214463926324) (lf 7453376421863937851452) (lf 40133315338245)) (node (lf 32439150206995) (lf 8264952078723155656732) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120885321) (lf 1135043453861691468) (lf 8120885321) (lf 8120885321)) (node (lf 2105567) (lf 909804095508938760) (lf 2105567) (lf 2105567))) (node (node (lf 1319057) (lf 1135043458626453624) (lf 1319057) (lf 1319057)) (node (lf 33539064487979) (lf 9150404811357684154414) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 860268902083624972) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 6567707499954620760076) (lf 3359007) (lf 3359007))) (node (node (lf 10738671766) (lf 9298059812248247402512) (lf 10738671766) (lf 10738671766)) (node (lf 1614019) (lf 1116991671688069172) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 12818251814) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 1098959680723795988) (lf 3342667) (lf 3342667))) (node (node (lf 6509830161) (lf 837753098675372056) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 909830485197799484) (lf 16577880279) (lf 16577880279)) (node (lf 3375485) (lf 9002812842170206535722) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624270987) (lf 981891933633462330) (lf 8707809066472044118084) (lf 13624270987)) (node (lf 1089973376620322962) (lf 7379562406379015110684) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14698569883) (lf 9298239994716249522262) (lf 14698569883) (lf 14698569883)) (node (lf 8658067521) (lf 115454224154632) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 6420169578360718196752) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 9150485876150976970798) (lf 4094124061) (lf 4094124061)) (node (lf 135255904018630) (lf 882782499154460684) (lf 135255904018630) (lf 135255904018630)) (node (lf 3359023) (lf 765688906225369100) (lf 3359023) (lf 3359023))) (node (node (lf 33537050976269) (lf 9298167898639304491024) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 8264979114614571089974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974509) (lf 122606955462698) (lf 1974509) (lf 1974509)) (node (lf 3424599) (lf 1062930883168108564) (lf 3424599) (lf 3424599))) (node (node (lf 1482885) (lf 7600959361861928157208) (lf 1482885) (lf 1482885)) (node (lf 16175079625) (lf 9150566950839874437184) (lf 16175079625) (lf 16175079625)) (node (lf 113643749955258445950943288) (lf 1004418178778546244) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 878307490117713936) (lf 1062947375842525234) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1138823) (lf 981891931351760920) (lf 1098976173398753330) (lf 1138823)) (node (lf 4093992973) (lf 8043744270026546003992) (lf 4093992973) (lf 4093992973)) (node (lf 8929206034056095482002) (lf 9298122893429356281928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 122609103339594) (lf 16846119099) (lf 16846119099))) (node (node (lf 1171471) (lf 1135017070347386952) (lf 1171471) (lf 1171471)) (node (lf 16443154581) (lf 1080949679992700956) (lf 16443154581) (lf 16443154581)) (node (lf 1843423) (lf 14965587976) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 111055640920072) (lf 3285391) (lf 3285391))) (node (node (lf 12147990677) (lf 7084360451406527102992) (lf 12147990677) (lf 12147990677)) (node (lf 139101174472885) (lf 7379517383576880857140) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040943787) (lf 1004400583371014164) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 8707709956493916209164) (lf 3359035) (lf 3359035))) (node (node (lf 221207) (lf 7895990173451506008088) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 112434676557187077582389300) (lf 1004410480989077554) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3260771) (lf 1062930883168501780) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221601413) (lf 1116999920441557020) (lf 115455700910136) (lf 13221601413)) (node (lf 1581231) (lf 6862972507520915324956) (lf 1581231) (lf 1581231)) (node (lf 103367511432038389123694614) (lf 981902372551442508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131196) (lf 134153237332072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7600842263877932630150) (lf 1135020368882270286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 9150666010240467468316) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 122609103093768) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1098986069003108360) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 7379562399781945344016) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 131957302051044) (lf 1004418175557320724) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342661) (lf 945832894541742092) (lf 3342661) (lf 3342661))) (node (node (lf 1826967) (lf 6863008534118911098904) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 9298122885732774887482) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104664461493) (lf 115461539381304) (lf 139104664461493) (lf 139104664461493)) (node (lf 3539313) (lf 103361072824358) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205138888510980100) (lf 1116991671687995444) (lf 8707773033276978577468) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 7084369465202851627036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510157849) (lf 8265123242996786741326) (lf 6510157849) (lf 6510157849)) (node (lf 2056415) (lf 1098955282677071880) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 6715299469142098378768) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 8855274920576303972398) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 122604942049292) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 7305577262904345001996) (lf 3490079) (lf 3490079))) (node (node (lf 3959644179) (lf 1116971880478769168) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 8855513644349823500462) (lf 107758515421222) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490125) (lf 6936777493816350752788) (lf 3490125) (lf 3490125))) (node (node (lf 12953329821) (lf 9150422813661565763608) (lf 12953329821) (lf 12953329821)) (node (lf 13893198023) (lf 963875879145537600) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 105015977771068) (lf 16577650871) (lf 16577650871)) (node (lf 3473789) (lf 1062942977796014122) (lf 3473789) (lf 3473789)))) (node (node (node (lf 7453250302387237781643) (lf 105558217064483) (lf 909835983359918150) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 8043645193033766928412) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843419) (lf 9298167939321234718810) (lf 1843419) (lf 1843419)) (node (lf 8657969249) (lf 801734195516096520) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182728842672787832836) (lf 7084252365015470014480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738221977629) (lf 1080959575597350958) (lf 35738221977629) (lf 35738221977629)) (node (lf 108807751488355205487820872) (lf 1004413776973873164) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506479) (lf 7231925394598193938444) (lf 3506479) (lf 3506479))) (node (node (lf 10478020867438799962124) (lf 6641530511643681980440) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113812943986823) (lf 864791189114060854) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679219) (lf 1004410480452206634) (lf 7852679219) (lf 7852679219)) (node (lf 3342681) (lf 7453331363877431509012) (lf 3342681) (lf 3342681))) (node (node (lf 10846928735012479320070) (lf 8855337958876459368472) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131956429406408) (lf 9150666030031676768320) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712122612) (lf 1062957277017636932) (lf 16712122612) (lf 16712122612)) (node (lf 963877532305375248) (lf 9002857882564526833714) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 155653) (lf 878287699444989976) (lf 9002893911361545863218) (lf 155653)) (node (lf 3154468875) (lf 981868287690899480) (lf 3154468875) (lf 3154468875)) (node (lf 1728595) (lf 981894675969966152) (lf 1728595) (lf 1728595)) (node (lf 8255332443) (lf 1099000917779185732) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946296333) (lf 981891934036115520) (lf 8707809069770579001418) (lf 1946296333)) (node (lf 64325255864341) (lf 900805692481929244) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980336797) (lf 9298276029010826690656) (lf 16980336797) (lf 16980336797)) (node (lf 17249050817) (lf 93465468026888) (lf 17249050817) (lf 17249050817))) (node (node (lf 86321931657363) (lf 8855139796094808195088) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074909) (lf 8265105211006091182126) (lf 4094074909) (lf 4094074909)) (node (lf 13282196226605860028488) (lf 76972794044428) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309875) (lf 882782497342423052) (lf 3309875) (lf 3309875))) (node (node (lf 88521223348365) (lf 7600761203478323494936) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 9298023804341949300790) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443662515) (lf 105014769811498) (lf 16443662515) (lf 16443662515)) (node (lf 3539291) (lf 7305793440084505690132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 878300893853155356) (lf 103361072824376) (lf 1597587)) (node (lf 164933992415274) (lf 8265123213309972791320) (lf 164933992415274) (lf 164933992415274)) (node (lf 14161584277) (lf 9150593976835685220424) (lf 14161584277) (lf 14161584277)) (node (lf 114852675792889672658419772) (lf 1099000918181838922) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301723147) (lf 123151745384483) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 8265069172313467502620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922144) (lf 4228317192) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3514795) (lf 882808885621522440) (lf 3514795) (lf 3514795))) (node (node (lf 5838675991) (lf 8264952072126085890064) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730652) (lf 7084387492795500675124) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1941613) (lf 860290892853379092) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 882782499758440460) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 9297942723055982067736) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 864793388137316410) (lf 13490512069) (lf 13490512069)) (node (lf 139104933028083) (lf 1099000916571226162) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260777) (lf 846774590507466790) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617319431) (lf 107214061273134) (lf 1099008059235991608) (lf 2617319431)) (node (lf 1581201) (lf 8264925057125391384604) (lf 1581201) (lf 1581201)) (node (lf 999917328870719638) (lf 1117012562409111628) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007711) (lf 1099008066416705644) (lf 1007711) (lf 1007711))) (node (node (lf 1224996691971784716) (lf 1135024766928781398) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023605) (lf 8264952088618760306734) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 14966128648) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 115455700910088) (lf 3293461) (lf 3293461))) (node (node (lf 1677893641) (lf 9298023783451228373008) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705568800) (lf 8265042163909842763828) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 1062930883168428052) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 9003074034455920082956) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 7896026202248525037592) (lf 2214830097) (lf 2214830097)) (node (lf 42336231399437) (lf 9298239979323086733370) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 129757338239032) (lf 8121147479) (lf 8121147479)) (node (lf 3309941) (lf 1098987168514752550) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5033271307) (lf 963877534855512118) (lf 9003074060844199149628) (lf 5033271307)) (node (lf 102816485367955) (lf 837755297698627612) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549304248956157976) (lf 9298276019115222040654) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 1958111) (lf 891794094777597960) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 7600743184681767469072) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 8265006131814288850990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876165) (lf 105012756152332) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 801717702841647116) (lf 3309863) (lf 3309863))) (node (node (lf 14698127515) (lf 8265105194513416765456) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 9150593965840568942644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577380161132323242088) (lf 12818645030) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539279) (lf 9002812830075578630164) (lf 3539279) (lf 3539279))) (node (node (lf 12953329809) (lf 7896071238244798824472) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 1135012667535753280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 891820484734795844) (lf 70926621122665) (lf 70926621122665)) (node (lf 3408255) (lf 7305793452179133595690) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155655) (lf 878300893584719896) (lf 9002902918560800620594) (lf 155655)) (node (lf 129205167055019) (lf 1134990677303197720) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421186) (lf 1135017065582264392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599019) (lf 122608834904134) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000833945388945089052676) (lf 1135014321366990912) (lf 9003074072938827055186) (lf 81000833945388945089052676)) (node (lf 103915996995733) (lf 8855337961075482624028) (lf 103915996995733) (lf 103915996995733)) (node (lf 2072733) (lf 105012755791880) (lf 2072733) (lf 2072733)) (node (lf 17248952513) (lf 909824986230177800) (lf 17248952513) (lf 17248952513))) (node (node (lf 12147925139) (lf 6862972500923845558288) (lf 12147925139) (lf 12147925139)) (node (lf 106115557187765) (lf 8855446057362144362542) (lf 106115557187765) (lf 106115557187765)) (node (lf 8255266891) (lf 1098983321835044876) (lf 8255266891) (lf 8255266891)) (node (lf 3424567) (lf 1062926485121597452) (lf 3424567) (lf 3424567))) (node (node (lf 12684861589) (lf 9150287705672744402968) (lf 12684861589) (lf 12684861589)) (node (lf 8486466157489704943750) (lf 1008906378532192310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315699) (lf 1062972119015325738) (lf 16846315699) (lf 16846315699)) (node (lf 3440993) (lf 9002893894868871446548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 85767007526940) (lf 909834881834975288) (lf 1409359877)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 2007189) (lf 9298276015816687157320) (lf 2007189) (lf 2007189)) (node (lf 16980599021) (lf 1062964973599031378) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731956871) (lf 136352529055820) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418967) (lf 8855401011470265925660) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 105015977410568) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 103361072824328) (lf 3293449) (lf 3293449))) (node (node (lf 10268893331) (lf 7084369458605781860368) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 9297996781644673400884) (lf 516155) (lf 516155)) (node (lf 68727060930637) (lf 1004410478975811604) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 891789699013197836) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 7379508360984463310872) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 8855301948771138011194) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662517) (lf 107758515421240) (lf 16443662517) (lf 16443662517)) (node (lf 3309933) (lf 107756703383590) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 1008913530592428078) (lf 882808888037507132) (lf 13355901063)) (node (lf 131954281660560) (lf 6862999529118679597084) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510272585) (lf 1135030259721961548) (lf 6510272585) (lf 6510272585)) (node (lf 2105595) (lf 76969572139016) (lf 2105595) (lf 2105595))) (node (node (lf 1187983) (lf 1135026965952036954) (lf 1187983) (lf 1187983)) (node (lf 11511308765289750364184) (lf 6863008546213539004462) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1089999768121016514) (lf 134153237331976) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473693) (lf 134148204068872) (lf 3473693) (lf 3473693))) (node (node (lf 87971199107220) (lf 8265042144118633463824) (lf 87971199107220) (lf 87971199107220)) (node (lf 581699) (lf 981883680853688372) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 105014769303590) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 891794094777745428) (lf 3244363) (lf 3244363))) (node (node (lf 4362346521) (lf 9297978751853001097240) (lf 4362346521) (lf 4362346521)) (node (lf 12249124496039062568972) (lf 7896107289032050409536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130791) (lf 882810542942093372) (lf 16712130791) (lf 16712130791)) (node (lf 3449251) (lf 801734195918815274) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476770955) (lf 1135014320695902262) (lf 7748542345840383574084) (lf 11476770955)) (node (lf 1089973376620331187) (lf 8855274910680699322396) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12765696389844703002650) (lf 9150593984532266614870) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067577) (lf 3758407688) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 8855121781696298680336) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 7896107279136445759534) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 846753702135431180) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 76972793577484) (lf 3391789) (lf 3391789))) (node (node (lf 8043618171440365453450) (lf 8265123208911926280208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 9298276004821570879540) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200706664) (lf 134153237332006) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277139) (lf 909808493555810324) (lf 3277139) (lf 3277139))) (node (node (lf 319523) (lf 9150449835259330035736) (lf 319523) (lf 319523)) (node (lf 16175079631) (lf 9298122889031309770816) (lf 16175079631) (lf 16175079631)) (node (lf 70926621024313) (lf 1004413780731969604) (lf 70926621024313) (lf 70926621024313)) (node (lf 878285499884830736) (lf 9003074050948594499626) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1138821) (lf 107212584878104) (lf 945853785262669874) (lf 1138821)) (node (lf 128654538793098) (lf 8855364980474223640600) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 8043744296414825070664) (lf 14698602707) (lf 14698602707)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771571798154) (lf 981894683016511560) (lf 85771571798154) (lf 85771571798154)) (node (lf 134702322573461) (lf 963856087936237596) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 81370235961352) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 103358120001544) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190661) (lf 9150368766067990708240) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100906021045) (lf 9298239972726016966702) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726091) (lf 122605478920212) (lf 15906726091) (lf 15906726091)) (node (lf 3277113) (lf 7453331359479384997900) (lf 3277113) (lf 3277113))) (node (node (lf 270351) (lf 7084333434206809341976) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727597867123) (lf 122607492333618) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539297) (lf 8707773011286746021908) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 1062958370958917688) (lf 4630683653)) (node (lf 11745452175) (lf 9298239960631389061144) (lf 11745452175) (lf 11745452175)) (node (lf 5839151175) (lf 1080977167783411788) (lf 5839151175) (lf 5839151175)) (node (lf 16980549869) (lf 129755190755432) (lf 16980549869) (lf 16980549869))) (node (node (lf 11745222791) (lf 1008919579315667022) (lf 11745222791) (lf 11745222791)) (node (lf 135252682399894) (lf 8855446047466539712540) (lf 135252682399894) (lf 135252682399894)) (node (lf 942115) (lf 122608700391432) (lf 942115) (lf 942115)) (node (lf 3408145) (lf 909834881834975240) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 7084387473004291375120) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 7896071253637961613364) (lf 1564859) (lf 1564859)) (node (lf 8389501005) (lf 1004413777510744084) (lf 8389501005) (lf 8389501005)) (node (lf 3227973) (lf 909804097522712588) (lf 3227973) (lf 3227973))) (node (node (lf 1826971) (lf 8855247886883911794712) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 9298059835337991585850) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712114405) (lf 111063492804664) (lf 16712114405) (lf 16712114405)) (node (lf 3457393) (lf 134148203675686) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852274697) (lf 963877534721294388) (lf 891816087292264508) (lf 40133852274697)) (node (lf 63225878437907) (lf 8855247889082935050268) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839069209) (lf 8043744299713359953998) (lf 5839069209) (lf 5839069209)) (node (lf 2105535) (lf 945832893064773640) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 5756068777307456864272) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 7084387489496965791790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 666609717040283660) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 666609714423037964) (lf 3408159) (lf 3408159))) (node (node (lf 10738671764) (lf 981863889644388368) (lf 10738671764) (lf 10738671764)) (node (lf 1630403) (lf 1135006070465986612) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 14965735462) (lf 16040911055) (lf 16040911055)) (node (lf 3375437) (lf 765693304271880212) (lf 3375437) (lf 3375437))) (node (node (lf 6510092321) (lf 8043618169236979400728) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339946054) (lf 9150485886046581620800) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880247) (lf 1004413780195098684) (lf 16577880247) (lf 16577880247)) (node (lf 3391869) (lf 846770192461004842) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476885643) (lf 1008913531397734458) (lf 1062957271447568452) (lf 11476885643)) (node (lf 1482805) (lf 864776895462899740) (lf 1482805) (lf 1482805)) (node (lf 16846119115) (lf 9298276023513268551766) (lf 16846119115) (lf 16846119115)) (node (lf 8658034801) (lf 6979633160) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 6641530507245635469328) (lf 14161436819) (lf 14161436819)) (node (lf 8389107771) (lf 9298059828740921819182) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642341) (lf 1004410478438940684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 9002776796880513089548) (lf 3408175) (lf 3408175))) (node (node (lf 85835946946058649289785356) (lf 9150666003643397701648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 9150422830154240180278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2105585) (lf 1004406082405629994) (lf 2105585) (lf 2105585)) (node (lf 3178841) (lf 1098959680723943444) (lf 3178841) (lf 3178841))) (node (node (lf 1876149) (lf 7896107267041817853976) (lf 1876149) (lf 1876149)) (node (lf 15101141137) (lf 8855446067257749012544) (lf 15101141137) (lf 15101141137)) (node (lf 140754200477940) (lf 107764958167108) (lf 140754200477940) (lf 140754200477940)) (node (lf 900827137522073616) (lf 1098976173398360114) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 9003074055346641010738) (lf 1204359)) (node (lf 7315365931) (lf 8265105198911463276568) (lf 7315365931) (lf 7315365931)) (node (lf 1728709) (lf 8265123239698251857992) (lf 1728709) (lf 1728709)) (node (lf 9298289549712696230074) (lf 1062960569982206015) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140973579) (lf 113254932774947) (lf 1140973579) (lf 1140973579)) (node (lf 1098981675319574676) (lf 1116978477548535836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827035) (lf 105014769303560) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 115454224302088) (lf 3293443) (lf 3293443))) (node (node (lf 12147925125) (lf 7379508356586416799760) (lf 12147925125) (lf 12147925125)) (node (lf 139101174472861) (lf 819754093328646196) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846250187) (lf 81368088772628) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 9002857861673805905932) (lf 3391803) (lf 3391803))) (node (node (lf 221199) (lf 8043564126041450856472) (lf 221199) (lf 221199)) (node (lf 7047028805) (lf 9298167919530025418806) (lf 7047028805) (lf 7047028805)) (node (lf 13724936103172250681396) (lf 105015306682418) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3309923) (lf 1098959680724336660) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1220741) (lf 1135014318951071772) (lf 1062964968028782648) (lf 1220741)) (node (lf 1433745) (lf 7084333436405832597532) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 1008923970718318668) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 134148204068959) (lf 1056891) (lf 1056891))) (node (node (lf 1187857) (lf 981902379597906006) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 9298239962830412316700) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 115455096930312) (lf 1990885) (lf 1990885)) (node (lf 3522835) (lf 108858631045128) (lf 3522835) (lf 3522835))) (node (node (lf 14429905047) (lf 864770298393133072) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 9150449850652492824628) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138554573168874) (lf 105013293416468) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162439) (lf 8707809035685718540300) (lf 3162439) (lf 3162439))) (node (node (lf 1564815) (lf 7084369463003828371480) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 8855446063959214129210) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549813) (lf 122609640030264) (lf 16980549813) (lf 16980549813)) (node (lf 3424627) (lf 1062952873400696870) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205143286557491204) (lf 837769590745808950) (lf 945859282820808764) (lf 9740205143286557491204)) (node (lf 92487031319405306755432466) (lf 819740899189112860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967193) (lf 8855419053356566134862) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 765693303332175880) (lf 2056383) (lf 2056383))) (node (node (lf 5570207763) (lf 6862873421732043227152) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 9150422825756193669166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 765688908842614796) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7453151215494289850380) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 1134986279256686608) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512800755778) (lf 8855401024664405458996) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1974385) (lf 122608700391462) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 7305712375291212873748) (lf 3359055) (lf 3359055))) (node (node (lf 15100813469) (lf 9297996766251510611992) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 981890277923455040) (lf 16040714443) (lf 16040714443)) (node (lf 9150697582724241866934) (lf 122608163815484) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3506557) (lf 1098971775351849002) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1155085) (lf 105558217089088) (lf 8707773038774536716358) (lf 1155085)) (node (lf 64325524299827) (lf 8265006121918684200988) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980386011) (lf 9150666044325327929434) (lf 16980386011) (lf 16980386011)) (node (lf 8657969217) (lf 93462246801416) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836931263069331474) (lf 7379400270195359711248) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 68723839311925) (lf 1116988373153185838) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 945860934504169484) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 801717706465624076) (lf 3522863) (lf 3522863))) (node (node (lf 10478020865789331144716) (lf 6715317487938654404632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 7600923349557583544374) (lf 127008023060679) (lf 127008023060679)) (node (lf 7718199347) (lf 891806191083634730) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 7748479269057321205780) (lf 3359067) (lf 3359067))) (node (node (lf 10847144907794593103878) (lf 9150485864056349065240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159128375440) (lf 9298239982621621616704) (lf 123159128375440) (lf 123159128375440)) (node (lf 17181909238) (lf 1062957271447494724) (lf 17181909238) (lf 17181909238)) (node (lf 981891930814890000) (lf 7305793456577180106802) (lf 981891930814890000) (lf 981891930814890000)))))) (node (node (node (node (node (lf 286725) (lf 783709901133471768) (lf 7453376416366379712562) (lf 286725)) (node (lf 7181033515) (lf 1008889885857775640) (lf 7181033515) (lf 7181033515)) (node (lf 63228026216531) (lf 1008916274136842312) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332411) (lf 909835982755938374) (lf 8255332411) (lf 8255332411))) (node (node (lf 42333143965709) (lf 1008913531800387648) (lf 1062960569982451786) (lf 42333143965709)) (node (lf 64325524299797) (lf 7896107269240841109532) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072801) (lf 9298276037806919712880) (lf 2072801) (lf 2072801)) (node (lf 17249018097) (lf 97860293378056) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516071190675) (lf 9150287701274697891856) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107765) (lf 8855401021365870575662) (lf 8389107765) (lf 8389107765)) (node (lf 1925227) (lf 122604942589964) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 909804095509299212) (lf 3326259) (lf 3326259))) (node (node (lf 12684894365) (lf 7895909108658213191704) (lf 12684894365) (lf 12684894365)) (node (lf 7896134315035445444742) (lf 900819986133090358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577880275) (lf 93465468461098) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873778601320824964) (lf 878301993364799516) (lf 1062952873400696888) (lf 873778601320824964)) (node (lf 164933992267788) (lf 8855419023669752184856) (lf 164933992267788) (lf 164933992267788)) (node (lf 16443400341) (lf 9298167929425630068808) (lf 16443400341) (lf 16443400341)) (node (lf 14020102025499227619388) (lf 115461539561554) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5301723143) (lf 123158389325900) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 9150512887853136592924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2105569) (lf 12818251784) (lf 2105569) (lf 2105569)) (node (lf 3178761) (lf 891816085010481160) (lf 3178761) (lf 3178761))) (node (node (lf 3691175955) (lf 8855247882485865283600) (lf 3691175955) (lf 3691175955)) (node (lf 1135011022429913244) (lf 8264979113515059462196) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 68727060930667) (lf 1004406080929234964) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 8707745985290935238668) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 6715425574329711493144) (lf 1319063) (lf 1319063)) (node (lf 13490503876) (lf 7600923351756606799930) (lf 13490503876) (lf 13490503876)) (node (lf 16712114419) (lf 105015977410616) (lf 16712114419) (lf 16712114419)) (node (lf 3309929) (lf 882803388063301670) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764803079) (lf 927848737299611694) (lf 7305793462074738245692) (lf 4764803079)) (node (lf 1974465) (lf 8855220867485170778140) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951382) (lf 1135026961187029068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974959) (lf 666609712007053320) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784712) (lf 1008926176385433690) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279119897) (lf 8855247898978539700270) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 129755190755336) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 1062964968028782600) (lf 3326229) (lf 3326229))) (node (node (lf 3825410069) (lf 900799095412162576) (lf 3825410069) (lf 3825410069)) (node (lf 17248559293) (lf 9150485879449511854132) (lf 17248559293) (lf 17248559293)) (node (lf 7584211023) (lf 1062972117538930708) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 81367618863124) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 8264961083723387158552) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 9298276008120105762874) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 134153237332024) (lf 8121147447) (lf 8121147447)) (node (lf 3342709) (lf 129749620686886) (lf 3342709) (lf 3342709)))) (node (node (node (lf 5033517067) (lf 1008913531129298998) (lf 7453376426261984362564) (lf 5033517067)) (node (lf 133603213615283) (lf 7600896313666168111132) (lf 133603213615283) (lf 133603213615283)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 81370839941128) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 7895891089861657165840) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 9150449847353957941294) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 76972189745164) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 76969572352012) (lf 3326247) (lf 3326247))) (node (node (lf 12550627475) (lf 8855401004873196158992) (lf 12550627475) (lf 12550627475)) (node (lf 13490495621) (lf 9298167918430513791028) (lf 13490495621) (lf 13490495621)) (node (lf 1657386792662171752) (lf 14966128678) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 846758097833099284) (lf 3162451) (lf 3162451))) (node (node (lf 15100813457) (lf 8043645190834743672856) (lf 15100813457) (lf 15100813457)) (node (lf 15101190345) (lf 9150512907644345892928) (lf 15101190345) (lf 15101190345)) (node (lf 8121131113) (lf 1004411581708681284) (lf 8121131113) (lf 8121131113)) (node (lf 3473791) (lf 7453367404769078444074) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 878301993096364056) (lf 7748542335944778924082) (lf 286739)) (node (lf 129204361715851) (lf 7896134288639582126104) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470404365078690807826) (lf 7896134315027861192776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599003) (lf 1062958370959122502) (lf 16980599003) (lf 16980599003))) (node (node (lf 702640716170477700) (lf 109964249628744) (lf 1099008059235991656) (lf 702640716170477700)) (node (lf 134702859460787) (lf 9150485866255372320796) (lf 134702859460787) (lf 134702859460787)) (node (lf 138553499271324) (lf 76972189384712) (lf 138553499271324) (lf 138553499271324)) (node (lf 17248821441) (lf 945853783786012680) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321931657349) (lf 7379481334988652527632) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115557187741) (lf 9150593962542034059310) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 1098955282677432332) (lf 3506487) (lf 3506487))) (node (node (lf 12684861581) (lf 9297861658262689251352) (lf 12684861581) (lf 12684861581)) (node (lf 1646665) (lf 1080963973643862070) (lf 1646665) (lf 1646665)) (node (lf 16309182643) (lf 1098971775352168490) (lf 16309182643) (lf 16309182643)) (node (lf 3473761) (lf 891794097059708948) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630585349) (lf 107212853313564) (lf 107759119401016) (lf 4630585349)) (node (lf 25841409253391) (lf 9150593950447406153752) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 963883575726948428) (lf 16443285653) (lf 16443285653)) (node (lf 16980598973) (lf 1062964968028889170) (lf 16980598973) (lf 16980598973))) (node (node (lf 13892722831) (lf 138546787221539) (lf 13892722831) (lf 13892722831)) (node (lf 104465887019158) (lf 9150548916650155622428) (lf 104465887019158) (lf 104465887019158)) (node (lf 876647) (lf 122608163454984) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 1062952873400696840) (lf 3326217) (lf 3326217))) (node (node (lf 10268893319) (lf 7896026197850478526480) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 7379562419573154644020) (lf 516151) (lf 516151)) (node (lf 8389533805) (lf 891794096455729172) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 8707754992490189996044) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 810731500911099928) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 9150449853951027707962) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104933028069) (lf 122608700391480) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 115454224302118) (lf 3285391) (lf 3285391)))) (node (node (node (lf 108861718642823) (lf 1116999921649516590) (lf 8707746011679214305340) (lf 108861718642823)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 8120967255) (lf 1117024657037197388) (lf 8120967255) (lf 8120967255)) (node (lf 2105591) (lf 846753699786227720) (lf 2105591) (lf 2105591))) (node (node (lf 10805715085) (lf 1117015865977405536) (lf 10805715085) (lf 10805715085)) (node (lf 11511308769138242387992) (lf 7084369475098456277038) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876069) (lf 134148203995144) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1099008059235991560) (lf 3490077) (lf 3490077))) (node (node (lf 87971199107220) (lf 8855337954478412857360) (lf 87971199107220) (lf 87971199107220)) (node (lf 614467) (lf 1008905279020564532) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 105015306240038) (lf 16175194343) (lf 16175194343)) (node (lf 3260747) (lf 81370840088596) (lf 3260747) (lf 3260747))) (node (node (lf 6509830169) (lf 7084387477402337886232) (lf 6509830169) (lf 6509830169)) (node (lf 1495254455082893324) (lf 8043681241621995257920) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16712130775) (lf 882808887433527356) (lf 16712130775) (lf 16712130775)) (node (lf 3187075) (lf 6936777505910978658346) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624254603) (lf 878307492936286266) (lf 909834883848290372) (lf 13624254603)) (node (lf 1089971177462849682) (lf 9150422815860589019164) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12765696389844702937114) (lf 9298167937122211463254) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067569) (lf 103358119854088) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 9150269686876188377104) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 8043681231726390607918) (lf 4094124085) (lf 4094124085)) (node (lf 16040911047) (lf 1004406080392364044) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 1062926485121449996) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 8855446040869469945872) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 7084387493895012302902) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194349) (lf 134155384815654) (lf 16175194349) (lf 16175194349)) (node (lf 3342675) (lf 945837291111645204) (lf 3342675) (lf 3342675))) (node (node (lf 352291) (lf 9298023787849274884120) (lf 352291) (lf 352291)) (node (lf 15101190289) (lf 8265123235300205346880) (lf 15101190289) (lf 15101190289)) (node (lf 8658034745) (lf 945863686705791044) (lf 8658034745) (lf 8658034745)) (node (lf 878287698908119056) (lf 846774590507515954) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1204357) (lf 927848735823216664) (lf 9002956961756329164850) (lf 1204357)) (node (lf 128655344099466) (lf 9150512885654113337368) (lf 128655344099466) (lf 128655344099466)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771370446980) (lf 1008916280780783688) (lf 85771370446980) (lf 85771370446980)) (node (lf 12685058197) (lf 981870486714155036) (lf 12685058197) (lf 12685058197)) (node (lf 778327) (lf 122605478772744) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 107756703383560) (lf 3195139) (lf 3195139))) (node (node (lf 10268876933) (lf 6715425569931664982032) (lf 10268876933) (lf 10268876933)) (node (lf 139100906021021) (lf 9298276001523035996206) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726059) (lf 860280997248581652) (lf 15906726059) (lf 15906726059)) (node (lf 3309881) (lf 7748479264659274694668) (lf 3309881) (lf 3309881))) (node (node (lf 516129) (lf 7379481339386699038744) (lf 516129) (lf 516129)) (node (lf 7047028807) (lf 9298122883533751631926) (lf 7047028807) (lf 7047028807)) (node (lf 68727597867061) (lf 882810542271004722) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162467) (lf 9002920916466635718676) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 1098987168514752568) (lf 10000375941)) (node (lf 16040452267) (lf 9298275989428408090648) (lf 16040452267) (lf 16040452267)) (node (lf 7986667603) (lf 1117005965339246668) (lf 7986667603) (lf 7986667603)) (node (lf 16980549821) (lf 129749620686943) (lf 16980549821) (lf 16980549821))) (node (node (lf 13892706439) (lf 1080977173353726030) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 9150593952646429409308) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 108858027065352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 107759119400968) (lf 3457297) (lf 3457297))) (node (node (lf 14429642899) (lf 837748700628860944) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 8043645206227906461748) (lf 1564855) (lf 1564855)) (node (lf 110016824881924623630630988) (lf 945860935041040404) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260741) (lf 8707773006888699510796) (lf 3260741) (lf 3260741))) (node (node (lf 1237135) (lf 9150395792063801491480) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1008908577555447866) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905641205941) (lf 111057050353720) (lf 136905641205941) (lf 136905641205941)) (node (lf 3482023) (lf 882808885621522470) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 1008913530995081268) (lf 7748542341442337062972) (lf 9739988966106397196292)) (node (lf 92484965266054652776169490) (lf 9150395794262824747036) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120885273) (lf 8265105228598277226574) (lf 8120885273) (lf 8120885273)) (node (lf 2056439) (lf 76972793364488) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 6420151563962208682000) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 837765193303277614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 1004384090159480844) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 6936642381429482881036) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 1008885487811264528) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 8265069185507607035956) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 105015977410598) (lf 16040911023) (lf 16040911023)) (node (lf 3391821) (lf 9002776801278559600660) (lf 3391821) (lf 3391821))) (node (node (lf 10805813401) (lf 8264979098121896673304) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339945998) (lf 9298059838636526469184) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 945860937725395004) (lf 16577781975) (lf 16577781975)) (node (lf 3416479) (lf 882798990016839722) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624369291) (lf 1116999922454822970) (lf 1098986069003403332) (lf 13624369291)) (node (lf 31339638579221) (lf 7600923335263932383260) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698504347) (lf 8855446081551400173658) (lf 14698504347) (lf 14698504347)) (node (lf 8658034785) (lf 129749620146184) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220629) (lf 6715317483540607893520) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 963865983540887598) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227529) (lf 891789698409218060) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440943) (lf 801717703244398604) (lf 3440943) (lf 3440943))) (node (node (lf 10477894764999764770828) (lf 9298275985030361579536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821735768159698950) (lf 9297996782744185028662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990771) (lf 882810541734133802) (lf 1990771) (lf 1990771)) (node (lf 3211609) (lf 7231970434992514236436) (lf 3211609) (lf 3211609))) (node (node (lf 1876101) (lf 8043681219631762702360) (lf 1876101) (lf 1876101)) (node (lf 16174882961) (lf 9150593972437638709312) (lf 16174882961) (lf 16174882961)) (node (lf 140754200477940) (lf 107759119622212) (lf 140754200477940) (lf 140754200477940)) (node (lf 107212048007184) (lf 7231970451485188653106) (lf 107212048007184) (lf 107212048007184))))) (node (node (node (node (lf 1597575) (lf 1080971123154092056) (lf 882808885621522488) (lf 1597575)) (node (lf 7315218445) (lf 8855401009271242670104) (lf 7315218445) (lf 7315218445)) (node (lf 2007251) (lf 8855419050058031251528) (lf 2007251) (lf 2007251)) (node (lf 2072701) (lf 1062960575552520266) (lf 2072701) (lf 2072701))) (node (node (lf 1140973575) (lf 113262784528460) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 1134992876326453276) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 122606955347976) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 6979780616) (lf 3318163) (lf 3318163))) (node (node (lf 6641530511650192507012) (lf 810727102864588816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100905971869) (lf 8264961099116549947444) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846250155) (lf 105013293023252) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 7305793435686459179020) (lf 3506491) (lf 3506491))) (node (node (lf 188431) (lf 8264925054926368129048) (lf 188431) (lf 188431)) (node (lf 4899512329) (lf 9150666024534118629430) (lf 4899512329) (lf 4899512329)) (node (lf 13724918087124272316468) (lf 122607492726834) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342691) (lf 9003074038853966594068) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221666949) (lf 878301994572759086) (lf 1098993765584617528) (lf 13221666949)) (node (lf 1974447) (lf 7379481341585722294300) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 1117010363385823308) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 134155384815720) (lf 1056879) (lf 1056879))) (node (node (lf 9346855575561) (lf 1008923977362178134) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 9298275991627431346204) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 122609640030216) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 1062958370958917640) (lf 3178773) (lf 3178773))) (node (node (lf 7896026202252887867526) (lf 8265006115321614434320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705601592) (lf 9298023803242437673012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138554371817700) (lf 81370840555540) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211591) (lf 9002956940865608237068) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627507527822) (lf 7379517368183718068248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 9150593969139103825978) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9298276040563618513076) (lf 12818645048) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178869) (lf 1098981670956531750) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9740205143287027277828) (lf 878307492667850806) (lf 9002956967253887303740) (lf 9740205143287027277828)) (node (lf 102816619602099) (lf 9150404801462079504412) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120770585) (lf 9298140911126400680014) (lf 8120770585) (lf 8120770585)) (node (lf 2023663) (lf 81367618715656) (lf 2023663) (lf 2023663))) (node (node (lf 3422773267) (lf 7084234350616960499728) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 9297996778346138517550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1941733) (lf 1004396184787566604) (lf 1941733) (lf 1941733)) (node (lf 3162407) (lf 666609717644263436) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 7896134284241535614992) (lf 10537361555) (lf 10537361555)) (node (lf 11953832472922519257092) (lf 9150548929844295155764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856946281) (lf 122608834625574) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408207) (lf 7453286327881157722132) (lf 3408207) (lf 3408207))) (node (node (lf 10805780625) (lf 7379562404179991855128) (lf 10805780625) (lf 10805780625)) (node (lf 13893197967) (lf 1008911876090331200) (lf 13893197967) (lf 13893197967)) (node (lf 2039929) (lf 1062954528037240892) (lf 2039929) (lf 2039929)) (node (lf 3539325) (lf 7231970447087142141994) (lf 3539325) (lf 3539325)))) (node (node (node (lf 15944059559947) (lf 107215269232704) (lf 945864780378947654) (lf 15944059559947)) (node (lf 64324987412501) (lf 8855301932278463594524) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101288605) (lf 9298276025712291807322) (lf 15101288605) (lf 15101288605)) (node (lf 8657838145) (lf 846770192460890120) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182836929063844724740) (lf 702640711807500304) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362575901) (lf 8265069182209072152622) (lf 4362575901) (lf 4362575901)) (node (lf 13282160193960349040712) (lf 945832893937762316) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 8707664920497642422284) (lf 3162419) (lf 3162419))) (node (node (lf 10478020867438799912972) (lf 7084252369413516525592) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 111830139851395719213236274) (lf 909820589593149482) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3391835) (lf 846758100785922068) (lf 3391835) (lf 3391835))) (node (node (lf 10847144912192639614982) (lf 9298059816646293913624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131955221397648) (lf 9298276011418640646208) (lf 131955221397648) (lf 131955221397648)) (node (lf 17181909236) (lf 1062972120760156228) (lf 17181909236) (lf 17181909236)) (node (lf 1080971122617221136) (lf 7453367409167124955186) (lf 1080971122617221136) (lf 1080971122617221136)))))))
set_option maxRecDepth 524288 in
private def p30316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8e73e81451ea92c664de9133226a2c641648b22a26b0af41608b3ca26726f44db89a7057e26aa898c03d023d44be32b864d0bf944b63378626a25704cc223512980660d92893c1a5224b06bc0a6436589b20d9239cc7870e71448e0d281af02a5448627185be8d8b1e1c362511f807207e288ec73b0d8f1c84363461d8982130c30e511b86661a3c0f48348a233152419880a10461445e33786010a5a18a42b487d50fae1eca88ac5490a5e15a2889c67306814446249867b0949443e2bd80db01fe096c886d1050d7d442e1aa84a1093e0e32884c149028a3da2883c14501fd44163e786fe82ab14bc2988c4c82a305440d38154a20703d420d42a7865e0a9a880c02f06c2016487fc6a90e65437e19590dea1fb00bc1b050fb86aa012c05c838ca1f301bc1dd50f7893e1504013815f037d43d63f186f2a1e7124c252817721e31e2c365c7d70d9543be0f090ed8266054a875d0ad0eb90266306860b0999025604a8015013143a603783bca1cf067406250e582b211ba871c06f077d438624981d521be129439587918f261e4286fc1d50689437609881e102a5436e304815d05a9436619a861921af153433450d5893a0cd430d8668807f00fc1b450d38b1e03d413750d184fe036c08050cd89da01241ba46a98fa21aa2865c0d1012517fe30886688bf717fc32785faa187063c04b50c18e7a1cc285bc573213318e429e435d86960d727a5c34b06c91eae3e487aa9db718842d046e99db61ba277dc5db027a0aca3a4c7491db71f3c398498589b600d41b2476d81ba04023adc5db027a111a3a5c3510af203742094701818e1f543eb86b48d871ebc36146e180760da20fdc517099a008c10b408f80da023a073c3570a4201e41de40e585320a2c7b24007800e00143704053823e008402880cf011d014607380e5037d000e04d80bd0146014402980a10e02000c0fd802d0e9600a404c802909ca07e4014835302360da41d2875b0ae6123429e475b9ea243447c8474b805200bc049806d013200b48658d291f16137c2b981f90a7a14ec18f85110472093434281db06911b9e37f87cf0f7d1b7e28086a5a16e1b7a0fdc1fb06a600a42728369074a00ac01686a51db6434476846a5805207ec27281f9005e00ac08d811912f2260c4c283390ab212841f283a9079a1d6c35286f1044e080411c40038142014c05180bd00063bea34fc353074a0f6c1b484bb07791a66250855907c91a5614a9098800700b43738699085600a4272835306d2024c03784d100063d1c1d28f4d09d243042f8869e8007134427590c30dbe1a543d085010be23db428480028d33432c34c46e18af6096a34cc02f005a00a4049806d00de3e1c3b680031e950026098814a80071344004800309d6430c36f86e10d2a1a643d0874b09fe14c41d946e7805a00a4866835309ca1b9c1b48f4f074a43447c746e788564332351c6a30dcd43460048007000213b40fe8373219f1b943a2c7870e894336016802f1f12432e014818b01313bee05080a31df54326325856b0fc242b63f187b09ddb1f3c3a441fb805e00ac77681fa9df7014477d90c900521394015802d03f607e413a842b1dc60a4c7688ed51da617c485650c9805e00ac01680291db23ca4863c29b218b138c0fc4efb80a6014477d473d8d2a1cf2861c007000213ac0fe4efb89ae00a40fd8efb06a613941b4842b005600b40048001074a3b6c76884ed06e6179c34f50bf8e7a42de3e787a09df700bc0158eed9df63baa0fdc1fb1dd91d663db8758a1671f3c374469f8e8a140434f87a68e0305bc05e90b70e013f9e09981be8e331a8c38c476d8a1614247f347138f421efc85e469b8d361db2380c70121661c4c85f50c18012000427483728e2700a427281f904ea0144015802d1da23b9c14d8291052e3bc47728ee909a615ec2f4859f000e001438947a38d321e8a85fc02f00563baa85ec50109621662389c7bf0f821a5434c86ff0e26097417582cea1671c0405e8eed02de42da776c02b1dd91c0e34d8702a1530e94796473f8d321cfa380c0a100a6014405180bd02de42a485b84eb0012000400381fd0dca1a7c3a283730dc21a6438086df0d2a1e8438880291df613940fc84e506a600ac0168029217a42cc76d50bd84ea13ac148829b052e42f478e8f0f1e02001c00282a105960bac12b50bd89a642ee2f385009df7000400384eb03fa1b7c34a87a1005e00ac01680291db23c1485e81f904ea3bec14d90bb215942f626784e30a0242ee2f48f28a1731d343e4876aa15300a404c81fb805600bc0168029000e001400090b9215209d476f829b1e163d0c150857b03f6096c37087d10e013bee76c82911df542e68548efd05223b7a85bc029013142d61a990b3874a0da23a8c69f0ea142c637787b70d9942b6003800105420b3485681faa15f1f3c36f50ad8dbe1f3c38850ab89d61402854c1f909ca3c92853c0c9214b1e3c35bc7b70d6d150609b813b004d14f62a084bb0a79428e09c8135004d4286097812d004d427e05080c6a13b1c6c3f187d286870cac1a149bda136427416382bb1379427684d8b83057227b284dc2c5056e0b0c4e5509981d2425e2c2826ea12b282c6258451187d40b684a9039079240b284ac3c7078a40c2824c3c92091424e2f881491415424632a864d02c60b821afc34b06bd) (ReplayFast.packedGroup 6 0x46148d4878f033a1adc06251a58a8e46928f1c0a307b20e6c2b551e1897a09ba8efc0a123b5477601b8090a3b70d0c8d980c4a3b346f48ebd1970ad14706296866f02b218041d58629238211ba8eac6cb0da9474e31491d18da21f7a8e7c17b230e03128e6c1a9036e05328e5c131056947263388535226744cc25251c78ce60d0a8e2c54707ad470e300846ea3831c843ee51a9839246a28ddc66f237646128c8c6030f9e1524101856d8f6243d438d91910461159e2b6863f0acd46fe0e484a4a37b071c8db51bb8f161e3c8dcc7bd0f6a46d28dbc67d068546d631486430ad146ce35c872aa363075488751af868646b611586ef0e5146ae33f8342a3534614878817aa34f1a4c35f80fea16342c4111510f8cfe443a8d2c0a307ad468e3da856aa343055c0bd519f80de025a8cec17b21e212928cdc5310ad146662a3836d07b1465e39687baa32b1a4c3985193811614c41155191833a0b5a8c7c4a5231b1e443dc50e5a1ca031a8c5c75d0d65462606390e50ad5461e35b86cca2f31a6c39b51618c0211b28a9c1b702a544ce31491298f7a1e2a88ad185214a031a887d10f0685444e1a0910f8e561e4425251078e721b62853c1d30112429c25251018d3a1b62873d0e702f543f60d1879aa1e703142b490e58d761eea870c4db22f1435e0eb9182a1a30de422450bd8c021e1a3f5c0a3018d1fa607a858f04e118ae3de862a80a700dc02947e786ae45823f2c4d321791f8e1cd91528fc307c488747d7839243ca3eac34b22011c4e26987128fa300b488347cf8cde44523e6c32b21c1153e19c854e8f930f2489447c3805e44ca306c60d21ad1ede195911286cb0d2c1b24793869643f23c3c49521c91e0e01a90d081cb0a5c072425783e2095a1a2c32b068908c61988230841307bc10443b7869e0eda252c49309490dbe1a6836e86eb0d341ba42a9865e0aa20ffc1ed03fd07f60f681fc84670cc411943b3869e0eca155c32f055509760f8825c84b307c412c434186560d0219fc32b067d0cf6195833c86c30d2c1b0472f806a0d7a208c35108210dc61a6837086e70d341b94377869a0dda206c3510819103e1a8840e88d71254235446f892a11ba1ebc49907ad1b4e39786d281c71cbc071472d8e5e1cb237ec72f0df91aee39786ba83471e4c0d146cf8f261b3a3b1c7930ec51c863c987828d731e4c35c40118e420042358c7210d611abe39086ae8e0f1c84383469d8f0e1a723dac7b70f691d863db87608df31edc37c46ef8f6e1bba2bfc7cd0afd1c263e687088ee71f343b947bd8fae1f523bfc7d70efd1d5e3eb87568e3b1f5c38e46ed8fae1bb23ccc7e30f311a863f186a08efb1f8c3be47718fc61dc23aec7e30eb91c6e3f1871a8e171f8c38547af8f5e1f0a3bcc7af0ef11c563d787148e9b1f243a647778fa21dda36ec7cf0db91a4e3e786928ecf1f3c3b3464b8fce192a3cfc7eb0c951e763f2864a8f371fa432547998fc2192a2bfc7bd0afd12de3cd84b68f2f1e6425b46dd8f2e12da36dc79f096d1b663ce84b683471b6c0d146d78db2068a369c6dd03451af636b81a28d431b4c0d140e38d7a038a008c6a100211a7634e80108d2f1a5c00846938d26004216ac32d05a90b5e19682d688db1254236443b892e10ea1eac49907a90f6624c83d887630d3c1d843b5869e0ed21d7c34f075d104e1a8841285bf0cd416f515586664552895c49f2255455e19a9156a30b074c88850df8cfe437a87cc35721f1440e2c79102a1c70d5c87149858696261286dc32d21b543a61ab90e8a19b0d34866403f86a600fa370c3530dc108e619c823887cb12841f2436986a60da21e0c35707810eee1ab83ba87730d5c1dc42b1866e0ac215ac33705690b9619a82e485bb0cd416e441b86b2106a1c5c3550715112e24f844a8893127c2244447893e111a157c337055d0ace19b82b2871b0d541c6438986aa0e221c2c35507090e1e1aa8386877b0d5c1de43bf86ae0efa221c49f0885111624f844486930ccc1a44479893a11e23adc49f0eb53bee19b8efaa307044c0a651819dce3ecc10f8fa08dab1b540d1517f806a0d8a8bed11d06c545ee06e91688dff1bfc3e787bf0b3d1c363e6870ca2f3167c1b187390f8945de06d9168a2eb08d40388214a2e71b143e2517183c6054a305c6110c1609ca05ac0b50162009a1b1c34b06c545be19b85d102620aca368c72f0da145b60ef814a85bf184416f454f841a0b7a2a6c54f0a9a13328b5c33702620aba79cc3c307923ce28b4c34b006a03fc88e8362a2cf0d641a98430a2cb456454082e914dd458e4f682e913b545861d383db0719457e44582eb10ed457601b808e85c30cd417046eb8e421baa8adc273004e082c0b482e284b707c412d515985e60bfc5d751578c220b8286bc68321ad45563428348a2a713a4023850122a301748a7c7a70d5b1e1c35650ad8666078418d83488de742b437942e3866a0b8a8a6c3350c220b8a8a5c52100f2085a8a4c48b0805451e33685970c4d4516271829303f1450e26a8500a283155c2a984cca27b251c0428a84a27344e48a0913d08be300c0448948a283115c22a8a8f0116302a89cd1372272114c4f8808911c144fe22f8c16a27b2abc0428968a277115c2288455184944e64c3808511cd44de4c6808511dd44d60a481451da944ce1d084d506c5)) (q (ReplayFast.packedGroup 6 0x5560aa8c830a6a312289dd13b208217ac847513b8bce17c48224c6d98da28bc4fc8453143931b689d913f18d930669358c18a4e3116c22c898ca4d7116c935444b827a112a937c601226530669368c1908ba27d2936c44f08a227f2935c459089a2882079c45d212903be07980ef037d49a62988a34a4cf10542215265823606428fdc6730c0247ea931c33502c606fa930c16305c5497e0ed9154a45b04ac916525d8522482a92dc2d706861c74392485980da216292ccb6506c1216628b8214862f0c5c42c51ab83aa46aa92bc2b71265495687a8723068948ce30492328e3f055c30482d70e3e05ea929c1c50cde021c0b2485b8f32216a873c1c50d721b3c873525181460714927d20d214b4294062524d87160f92125c67b03a6092a925c109022e009a36bc6d70189492620a8446a48f01140ff524581f2070c0bc524383924832920c6010c5148fe09a82aea1cb028487287cea47b1d843c750db84a2436a91dc0e904d548e609e8448a25344a431352378146028458051338ce244ca91ad129094948ce101911923fe0b5a918c203223148b62e482a6a44b1e24252522182a6054408b90a0a43319bc0e2852f010a43ca909c6d30ec948468e8817a8e3f1b3c38f51ff8e3a1bd28e9c1570c06474c0bd51bb8a5e46ea880c04509d64402868c13321a147ae16b846f0e421c7a8cdc7a30f2d2db620a875a82b7056c16a4b698d621cea5b2c50116c31e8c3994b5989e20e2a5a9c40508612cf626f81f8965708041714ac98efe1e2a52bc1d724411eee1a1817b080f1b3c39542ed81460312125c547014643ca0b2c52d2429043e20387bb07f22d94121824b167a075420387bb07f22d949098a571592101c3dd83f916ca19fc252910f0f1243d43ae84070f760fc45ac8b53021e02a490f921b16c20804242816516da0bb49088b2a8f77101c5b491ff07de2d645a9854723d62cf433e87bb24321d743d8919a8f77101c5b491eb167a19f48ff83ef16b2151c5a985310ad21eec39691b705fe0c049128a56a43347ac59e81c714ae06545b4840723fe0fbc5ac854716a60f5c1d5847f16c148160ab9204a3ff2d9420391ff03aa091459e46f38de615a28ffcb5316d22d9433d8407094a1e3c3da853123fe15a20afc15f02c2009a8c7d18f0ad1481617b9204a3d7091420346d78d6e1b5a494c77f0ebd101e203848923d5216e3d88568880f47ac4948b65080e2d4c044921903a6043c05080c50d661adc87a878f094a18fc338823116da08041018b2b10b3058c8a6440792522d945b4922d16a61004201855901720e3c1e98531011219ec0e9885b10b24614853878d0f161e3c3b987570d6e1ed41e783d1018a15a42b383a9005e13540cf809d0c8e150c2a283e506d60de45af843b06c61cc477686dd080e0eda917c74906c548b65b48929159219ec915c1d32453461490bc54901421e243c790f50d6e1ed488c92170189489e3398301235948962458b6ca4471d741eb52218226064290fc3ab243b152c1eb45898b1219a290dc54b0461485e10f8568a41700f40fc51eb9252295c5a991eb24160fb45ac9217243308fc5645217838a021c05180c50d6e1ca4359875d0a960f5c1d58b61048e2cf48e3847d16d9482e8f5920b16a62da4296861f1252295c043810f012a14f41858f1aa42b02842a490f2a38f0c0c8e3518ba31603128f5c92914ae2d4c0e28b6523d62da41238b3d24270bfc88751eb810e07148c2878b0f1e1b2c35b90e723d60bfc59e51eb838a021c8c2878f0d6e031405091eaa423186c171520f81420312906c6710949482e2438b6ca413080488c52078142031435b878f2309481630182d683bb145c109410f83ba09240874fe7893e3f9a5a3c67323f5043e5a3810ea3f70d0c8efc62923731ef439251ad83a202248ed4b478912477a087c929168e2d92082c10f020a009a8ccc20305ad2d1e17381d3240a091c0ee49b78ec61e6a0eed1df23f6122c5b491b9167a19f48d6892916a6477c8fd81dd05ce2db429692070ad21ee43dd87630e5a46dc0ca81cd136e43b45af83f507de2d1c8cc8b58a40f2da48d6892923ff152411e8ac8a37346b41228928a35b2d4c5b491df05ce46e418e8b3d03a214c404491ad236d47b6376822aa3732d4c5b482e716da19bc29691ed167a07448db872523721ca28f6cb6923da2db28fdd1df05ce2d948fd831d23fd480e0898150a3f72d9417391fb048a47fe8d88b3ca3f72db45b48b6505ce24a40e9920523db477c173830f165646448f5c23b1591477e8f68b69049224a411f8ac90142295c1238b3d038e47ac04291ff16ca0b9c8ef80c50c7e1acc3ae8b5323f60fb45ac51ed94ae0b9c8f68929047a09145648b3d16a614c42a491d8a3db295c0e282e724062cf433e8b53010e476c0ce91eca3ff295c17381c923fe2da41238249047e2cf44948ac9010a19fc8ef51ff94ae072417391ff12520914902d10f1679480e8f58a5704760c445648b2b240302148fb51ff94ae47f617391e4a3b319f48ec51fb87ae0eac23e8b60a3f306748ed51f78142080c062911923eb43d435951f38c120eac23751f1a1460ad28f7c0a907b147b68de872b0d9e071c5a9808702f547ae52b8b6d0652091411d824712522b245b481c5010a02842a4866f23d314bc87951e78c3611e28f2c1c9010a) (ReplayFast.packedGroup 6 0xf1c1d94dd78ede36ee36380fe9b6b0f241b0444b8bb6112a6d8c4bb09720f6c1c4801b0779360622f8ab69a9311640874d3788b22ce268bc1c70f75343606880949a130a846e14cfda1fe0172351c6a30e7533ae258825a99a701bc0c580968a530cd419b852904d709ac1368017097a07e2294cd09263e4c6c68989a903da09d41458d0d0a5236ac68f8dbb19ca369c1a580350af203746b48edb1ae21efc3e2850b0ece1b7439c841109ce13b44c28363086636c41e1838f070a0f6c6da45299a1a0a2c13a8d09263e4c6c68989a903da14a46788def1b9a35a41a885791db635dc3df850b0dba13ac6fa452984ea26a40f6834b0a5234dc6698d250af235a43108d170b42142c3df86dd09d634f2294c2750a52389c6758d691b0a08746ed4ceb81ba00d46758edb262e1f12294c275135207b427585e90a5215e467e8dd71ad208746c045298696167c3df87c50f821b7439c87a3130a14a427e4d0d84ea37ec98f931b254a35246e38e331c7633340a191629a1337ec6848d0d1ada39026fdc335066e4c62684d31f2636344c19a86550cc60ccc2c98dfb263a350c6848e2d006a03742bc8dc3050a4c841458ddf0bee456471a5321866a0cdc13684bd223d4c7698f8d6d263a339298fc335066e0a4491d531d866a0ccc98e828b0c720c8a98ec1ab036633ac0c88593066a195433183331a0617dc2f49164a2c70e848b451598bd245642cf9173020137ee2c981b9066a19540d58663066633c46fd84df218a49741458d291b9a36ac6fa85f71962052c2f4814322c54c6e98d84d309b637d298dc335066e4a9426a8e3b26331614149826ca54b093c95282931c014c5e3629292a62b005c0108092a627006c0495311802e4c3e0108090a61b063c04a4e3381aa38ca985c0d119c94c2624b841080af01140a180569db715e476d5307857e0b244c853058bd2167a981c01700420344048530181a24bfe19c833304994bf602d914f09fd4bee2f88500a5f34be4017802b19e14be6658803319194bde27484fea5eb2de41608bd49c67037419a83371a2609cc2c28e32a5e7018c0328d7725ae37a2978c02f06c643fc02d52ef81b6347a976c73d25d71cc41b152e9805e1cec39986af0f4601741609142a5cf177c58c52e58e1a1af2971c55d0a754b8625c84c10a7543a628a90e8a5bf15ec94652dd8caa198c2fb52db808e017296cc4c70b7d4a9619a83371c024a946cb52d7866a0ce410cc52100f2086296ad19b0a014b4e28586dc81e74b3461e80f314054b4628783b2a59f282c964d2c917214b362199095089e115c50352cb89820ef2964c2bd05822f8a963c0db04fe4b1695792c3a2e61f42957c4d304fe4aba960c411257f1a6c3a152bd837206ac0a952bb88ae11744b252b992d223bc2288970a56f134c2f387e2a56b126405481a2a567236c15f88dea563051402e52af8af6353a955d2ab0be217ac71d52ab9b7e179c6e34d6d86720ccc2b980d10499101e20381789acb052402e4d5787b6039a6a9c4e906dd353e2f3859e9a9b2b3c16089949a270cd419b8cd981ea163c1394c9997f60b045c049a999b235a46a68d5313520cd432a83370cc60ccc6b28c991a260a6c14882971ada17dc6a78d570bd245941698b7502222ebc15e9162993333646b48d4d1aa626a40dc833503560cdc19980f725564abc14982991a9e355c1698c990296050c4dd82bf0602458c2d989dca55f03dc6b28cd91ad235346a981b9066a19540d58663067235b42fb85e91932052c0a189a30406276a955c0f719b235a46a68d5303720cd40d58339066632640a58143139e080c4ca4d69866a0ce494e4cd99aa626a40dc86550356198c1998d69052e0a646898d6d19b235942fb85e91932052c0a189ec99b3359466c89a91ad20a5c6898031053235b41458d4f1aa609d426992aa9ad333646ab8221043635a46a692ad866a0ce40ee52ab8af6036c955825b0e0a441436287bf01fe0b242cf52ab857e0af495352a9a2e603fa953c0ff22e6167a59ec4e5223d26a659e8d132552355c95381b9066a06ac1998c990296354c0a189ab05d226a2954cb3d037219540d583370cc60ccc94f814b1aa62c6431b85f6a54f0cd419b828704f635b46a792a58b0a09b2862c4df223d2cf601e90c5167a35a2862d2a5218a35b419b83352476353c32e8655066614949538d570c7609f43108b3f14b20bac59652a7a54a0cd41998320a54b431419b83352476353c01e833903f212ec26f82131ad235340c685251ada197419a86551aae18ec13e862105a62cb2862c03d21894a8e1cf8362a5430e741b1529f866a0ccc191529d80da084294dc3a30a094a661cd84e9008e0dd294bc39309d2450a94ac57d01c21042949c14701fd4a4632a86630bf94a3e58d89ad057a2cba946c7af0b3d4a2e2bd859ea5130bf43db5287865a180c3cc51db8cfa16360e891da8b1316342c452858c0618a290ec0a9243912de34d84b6a50704cc0a65235a46a188a940c7910e4212940c9846ea253180433881c9241a0c24894527f808a00bc02e90ff06bd49f634085b10bf149ee34485f8a4f302ac0568026a4ef46cc1a2527583a60bb28e9c2f723a531d622e845118e949ce851802704c20aca935c5470ad117ce2e382c10be544fe75081451ee51c7e0e4871e85530b0409185c70551))) (q (q (ReplayFast.packedGroup 6 0x30e22f2c06500fa002c24d81ad036a12742f2816f03220b9c6348d2d09aa00cc1e2848d1e96310462387310e763bb435883b5011a14242868df983a644ca634c00b0376194c24d849f035a198424e8c688bcb002c0dd86530936127c0d68661093a17946968c69829a10a46a585f50bce31e463484511451179600580650936127426a8033078a0e741b087311dda0ed42848d470bca1cbc6a545e5878a002c68a8dc11912124464b84d3008a00ac03283a106c21cc439990af1dda1e8c0ff81fd076a0ec428084ff0b8e02a42a4850d0bca26dc1ec4dc189d634526cfc5e70be2372a6b0c4eb1ac1362690983d69a830e8402e44af895e1402683c4eb1ab9338e074827098b3127c24e84a118d231641d58c3e998b138c14c81f88813177c8a1400b8812002c2168d41028e370250cc73d0ece104420784b107560dba3d6c49b093a1cbe31a848e86e7012427683728813002c662872f0f5a37e4662802f08124d2c70d83c51a0e38fc26d800b09361274210818b1c56123c50c85790c3e0d8c39b87af0b32115c22e8ce28fab117462c47ad998a002c215872f828a3502204c4090016126c24f845708ba30f2204c00b0282194c24d849f0cc217d484a4061831a0ca2005cd891c3610240328d0700c2002c6cf93671bf213641e1872f0f5a35040898117143233143ea80908f5b03dc8b944098e5e06ec0d6814d1b12386c6cf850926ce37e41e18e390e623bb41da87ad084238ac204934f005e331271ccd9f26ce37e426c8d891c360f0c50c835c9b3f1cbc0dd81ad029a10b49b08d071c721cbc6cf81192189367e71f93671bf2136c9b08d071c72127c24e8d4126d24dac1ac91031b3e036c50c9168a6d74d9c218536984ea43129b3c42b22e54d869b0842d22e54d9639b835ea6c70f147a55361a2e638fc6c48e1b00ca1eb43298661093a10ac2108df91c5617d41e2803309b63d2c398934f0812311424d849d089e31029a7cd6703da362470d834f0d26011466251738e5e06ec0d6814ca16b127c24e84a107760ee401084c7083536ee6dd873a8fab02f43ea43c1893a128403c8521078128661cf8cc48e5f286430f87ad09361274247816f216a281c9b0844d085210b420f8df91a8238ac01a872f01ba4d5285ac7ad216a4cdc70d9173085237e41e28d07230616e48625183893612749a783ab23054d3e24d84a126c945ce3d68653093619842509172a16b286429a8e389c1b010427290b494331eb424d84a1143238e49b393631bf2107471584351c1a0e941fd934f07f94d9e50c87ad0cb6194c24d8a0d26ce18ec2d892cca6cf28343d6863726c14d8e9a583c31c3528ae31f84a4814b029405386929433127425093371c364d8c5158a19075628329b1d3371c3618d43d6865309361984250936322e717d48b983ab26cb284c2278a16a2e7126c24e8a250f5a194c33085f522e54d8e3d693618ca6126c33085f525994d7e271911ea6bb0b64191535b893e12749a05349893e12742508385070e130400d83c0a5130b641905183944a45ce2278a289bbb03fc61dd1730b41286e1c791688f5b30ec6fc84a1093e1eb4507849d1436280c1d5934b1c3530ee3d68dc10ca6127c33084291c7e17dc5afc5eb14411eb60dd81ad23064d6c6fc8dc10ca6126c330849d091e187c3d686350c7238fc2fb8ddd05062d7a3d6cd891c36126c24f849d094238e428484d9078630f461d8c2f2512341c9a485370f5a034439c83fd071e0d729a4c1bb093612842ae867b08024d248b6528987861364284834b00661f2439d87350d621eac94485369b13127425090f901ce4cdc6838d89043e38e29adc1bb035a10ac0a74b5f9b8206ec24f81ad029e17ac08c8b5ea6b306ec0d68152a51301942a39288a6af02a490d4ce3893e127424d8c670942315c61e90f919c54cf601e90c6a5134cf433d808d03924a242525355a23a03ea9a9c46326a31ddc399534fa69e386c2b98e39078e0344683534f893a12841dc83bb269612ec00a8df907ee0da29a6c18b01294d2e24e84a121f24cdc68383c91c714d26250849d21f2386c9a583ab00fa03dc24f818b26922a529a5c07d01ee127c250818b15424d260ac87d6a68f468c1a2533d8cf64614944d18d0ad546e633e833ea347468c3944ce38756386a648c1d50cfe180417e92892372189a2bbd347085a4d1c68386530cc234442fa85e719c63242075c49f093a15dc2bc8d0101d6106a671c27509aa0a44671857b23f2167c677c7af0f49324664884d5021e47e43d3873906c64cf4677828319d14d1e6838cd7006a324426a83630e661e8c8fc85f119d14d1622b8b5aa68703a4898534186b2440a99fc4df24154cf601a8cd72677137c99cc29724154cde24e84a1266b14541dc51f989aa336c275850119230e8464847bb810e0714337830323f21eea999c61b02d60b8a998c4ab06c54cbe18a9156a21b1a1c2fe45ff8d0617fa12ec0db0af609fc07f910d04b94cb65b084fea5770e7426a92faa5734aec95c532b89a6353a994c04903f94c9e2b9853ca64b09c42638216a647179c23053218a2e14fa98ec5170a754c6e2b9853aa633166429684faa62f14841df52a589d601140fe4e2780ca1424713476d850e3b6c0b987c50d8a1db28b1c6110c75456627592469c6713a41cd85009c5b017c04380fa9c4f) (ReplayFast.packedGroup 6 0xd2c64d87c30e761abc36383a1014e0354016814522d203ec13a84090986170a4facd5d0696326c3e1873b0d8e029c06a802d13ea0a4c2c28409028a03ea204cc9b014e35741a587c30e661e8c2048d5902e64d7c66d440999360e842738637081244824facd6f1936029c4fa8d5d19360e8405380d518d1163e6ae8c9b0742029c06a858f1ade3194634d169050a3552632cc9b014e27d60a18d548b1f164c6ae834b19361f0c39d86c70742029c06a802d01ee06ec24d849f035a12740a683a7028a27d44fc89f722d203ec93685b1225227fa06ac0dd01b603546b1858f1aa1035624f849d01aa037420d8d628cb7037494944e789d6139c6a88d550cb609dc05344e78cb609d427484eb09ce35546328d6f0b0a06ec3308d5f056a442c00e826e98cb196c14280a68f5b1aa4360465b814e13ac6aa85f10cc2194c2fe81bb093e06b424e80f7028e053c410865b01ba036c6b191031aa1196e0dd81ad01ee053c2758d55028e198432985fd0be2126c517849f1442113424e84ab096212848b48d07259a460c6b090f90852336c6b780312552353a2e1c49f09420e14885838f008601722cfd0af0d4d07f602285010d4a07f22bbc06d0429102e3578746875b0eb49a289b2875b113c22e89b08487137437041b58486024a053c0eb0016029c0da83ad1a8e10a469685c309aa107c69d84e31b8200e424e84a121f234d428483c303f20d441498d1b03e215f436c87390f26325a1d6c4291a5a170c26a841f1a760d442718dc1218a18d4149853d0a7e346c2ae850703e215f48cd84fe836b002c07580a70ca619842fb8d4b1a4617a426980390936127c24e84a121f234d41a781b51a8e1424205818f012e01b468c81ef075a34b41e1935921290eb6272841d06d234ec1c783ac8817351c6a5865b0ca612742508d270c7618846328c7f0756314a0dacd4b1a4617a42698dc10072431413a81b5031e0a749ad8d3b0af2123429e855d0783167c67784fc836b196c329849b035a06d424e848f012e18e40368d2706920b8c8b240eb814e00e40058653093606b40da8661093a10840c580eb266e137c215933b218a1eb492e8275091e025c63485f7265e0d2430f801b00da367c8b2840b1bb235d46ea85790b460d440f7850f0f7e1b7427384e922163742075c0a7031600e432d81bb0ca6126c0d6849d091e10b431d8297012e00840a9811e814f029c66b800b0aee342c26884211a020d446748cdb03da13ac2168d110bd203ac2158cf523f21e8436e8c890a12337c1e08cfa8aef15dc2158cf4991307bc26892d298b303a414891e124b91646068808e8a4f046c04a40a7814e4cdc05385270b220f0410f8d188a4f002c2c884d1014e0f0424e84a10856108462c85271af6341c6f981ef0a160d443cb873f07760ee400d84c12216379c1cb8435219a3572293c00b014e164462c8c89078210b464f8d9089f7149c27d4c9f89a200cc1e4839d06c21cdc3d783c1093612742f385990c42187c6ba818d091d322610f859098b310841e08c590af210b410f8d9098b30f0410f8d8296c32d848a14705873a49622c8c00b1a8e164426a84d318b237fa2c8c00b014e351c85a8e31078236342c88705093a12841dc8507097610ac6ff803325d60d440f786dd0afa49746d14c59885e39125b2c5790b3d1c162758d6a8ccb008408f4591871e4d241cb8e108a1b03a408f440ba676378a0fdc3a10f25029e0fd80a7081610842c8842b001631a46ff850d1b8a1cc48578d6b1996456427580450bcb0e84974440b814e108400584d1044217946b08dd5267a0a5c7128db9241617a42728ded1976102c1d08b648bcb0f1c053800b0ca6198401e90c70bee00f486381bb0936127c0d68d9f02a642522c8c42b18b107ee053842b18b2002c2158c690842196c0da86610bca00f499d84df267e431c92e82750a1a164417087310e6e1ccc85787af0f4607ec6e58da51ade3344150915883f7002c2158c691b3e002c0fd86650742450c258859e8ccb32bc10d8c9e83f7002c332849f0cc2128428b81fb042e139c279801b0a020e3c1c345e5885610846f6834f00ca37cc26f925d1b3617946ae8cb503e2038438280450d3931a626a84d3267a381262cc033005632d2358c517042d17966f98d9b01c215f499f82751b5e096c1508d5c8a1b002c9b1840b9c2e37b465d83510f85029e69a80a7081634b400583c507260dac24f850d0bce352c20f8d3b086a0e9c601450d9a5a00cc00584d506c21ccc3d18dc10936128427d855d074e0fea205c00b0ca619842148d4b0bea179c20e8c59086a34ea053cd31014e383469643b38d26102c36e43ad9b8210a46a585790bce4b52053c00b0b8634d41e2803309aa17946e08f4b0e661e8c053861f075a351c31a90bb1a950eb639a87ab0e623bb439c85c3078a135468a81ed069e37042848e270a6e1b64302850c814f029c24e849b035a06d403e8191091d029e69a83c50066002c26a8f4b0e661e8c3988eed0e72170c2f28d1503da01941a78dc1191212441d686d90766181428084ff0cea151c05345c38742325a286cd151b823224248855f0ac2029e39987a30e6242bc28085c30f361d8c1ec80a7015207f21d6c3c50066002c26a8f4b0e761ac42f2806509361274284850d075a123c173849b094205bc0468c331bf2)) (q (ReplayFast.packedGroup 6 0x117c5e853bd88b2277a535c2ff05d229aa9ddc1451ecd4ee62d985f8a76f19f42b453b588ba27c29d9ca8b08ba26029d8c35506a60e9a9d7d389039a071c4c440f581ea10c29d6c60102b211b29d5ca5f057a2632924d249091d4ea66328b9aa74f276c15e8b74a71f4e3c41053a5946e0af45d04d19835e06dc03d90a087bb14641ee83b8833734640cd82d4a33b074c043919ca74701240ff53a18a5a4a129cfd01f204e0f0c811539d8d8e1ea29c8c67927214e5e1849146a69f07340e188fa9c4b16fc71252b3a72e277a92bd2572566250c16388dea5670b0c16288eea4af043c48d82c911b1466e92b919b1285495e92b82c5057e245a92bd257021d497e12f934f05c124ce024925e925b24cc95982c9058224b2499c94311de0af4499539b8ce23452584c45116114e6622e845716094ae60a092b8a72f0b1c59752f787264bda4bec97f057e25f29cac9cf057e26ea9c9c85f057e203a9c8c66d17f14e3e44582bd10d547868208f0b079240ba50fd1e1271e287c516538f88ba115c6354a1f889e287a7c5c3c51f154e362969132a71719dc33c8bf4a57702b402749c993920afc4f54c99a57632629c4c1d50392073c4bf52739aba49ca9c3d387073a0e8c7525387a09a0e7c7565385804209c28b9d17316754e0e2778384a703006c00990a3009d4dfe13d8ff4a6fb40a47b3827f1fdd4c164fc82c9184931b69828a0698333064636485190a2222c2cb888ca6f727a40e18a7ca6f30b2416289ac912f225c9bc844f11254de622c8896a6ef0b145c44aed88b2113c5764897917e114c44b537588b2113c5e65373889a2faa8f9c1c923e52e562e38b949c4b0bf4712537194720c0c5654a4b85f60bf4525536f8b0a44829b6c06b00d206fa9b5c25124594da603a81bea6cf0a2c1725363802607e29b0c25f265e4d3e0d782b2a6971ef436a51478c0205648a3451b8a36084a9a4c52f0a622d52047c039011d217e40982c110bd47463b1872a9acf04640a8479d8932359c304879ca28f05e48e89146a3f30b0c08746bda3f21af2134c6590cbe09a49a2d345056549ee2dc927aa68b06bc172533b86f2110a99bc037023d416e3e986268f3b1dfc3ce4e178a2214ea66fc55519bd099e13382e08f97416c70b904e8be71f2c2f9532d84c60ac22d4c6510cbe16a42fb532986b20d54221530f882e110a889c1d505f6444a982cc0708be312a974cd6725ab24a46b547b78c02056431391d102f118ae3368301039a18ac18082c90f6d4a4e045830525254b4e328865f0be94b3602392990816016a3a2c745247143e687c8c2308be320295dc2c9057a2e7a957c08b255d4ad60918d188d2f1aa434b52af8392468617991a0a55319fc88947cb8f7a1f2a949c0f902f949b622d845d17a918ae3158724a4c340b47868f0507863c1a92fc4ed06ed48f61e18364827b04f415a523989da4ca290fd0871e820f1483a5213838e0c0c3db52118efe1c92903c159242249020bfc17f1d7e0e4475c417f873e0e64835417d82fa064c0bf51f98e1a34628f9d24321e205fa8f1c0db0fa147866408a3308a231c28e3c9f117920b24605519b925a0aec48d5191a322466c46c82bb11b5466e16082c7122d4646499810f057223ba8c1d183021e2c8416089b4a307460c16382bb1391460e5cf82b9146545ce4f582c717f545a68208ea1074240c2894c52f17c9443e2978531181943fe0b582e480bf43fc02f510b88ba23b2881c0451c7d43f627592a50d4b1a9427f50f988b611746144f3787563cda863c5c7024643f285dc3c30f253b6e01b8eda8e8b1b943a290cc9dfb3d0c76f827f1df942d6074826ea15b014408f5095891a0252845d14f00b53c5624484009db70624987811e9c8b03bc20d4e3f805e016c71cd0ff0f2538c60b182e09c571ce40fd4e258b2e0b148144e1b9e2a0f0c7884e17878a3c6a708c06d012537fe83c908b078a3d1204bc2e324c205a404b4ded805e0e8402292a51bcf167c02d4dd98af643826ead32d06c1374606d89f48e0b13543824dc189a64c126d1c03526c536461438eda8edb135c3b64d8d85ea46423f0c27f0fc1360e0e992069af700cc9b145c389aa170a2ffc3350bfd35d627592ba9adf0cc495a4d6b8152487a6b3c15d23e5358e0e8920e9ac30c2c8f24d5f83a6443a6aec1390569356617f91bc9aa30c6492f4d4f838e471a6a5c1e321d9153e30c854e8f930d2c3e447c386961f0a075c0f701d5351e34290ac9a7703546b34d3586460ca40b182e483f713540fd4d3189b64a8a693c471077d346e2ed92389a33171c1534d15894a48f41ec4d11809a0e1a685c04b037d206640c84cc9a0f071c0e881cd11a934060ea81cd145d33ee58780a112e133d62908079090a0efa677c54701461cac39486b90ec61ed48f180c699bf154426647cd8cfe1f3266dc52f0cde15a266bc0a30a8e0f6265dc06d042d32be34085f4993f184412f831505c206bc1574c9b83b60d2263fc5b90bf531a60e4817a98cb0afc15e8a2e93eb15ec12d45c3872645fa25bc5850b7d00060008362881312dc20840d581aa134c6b784d50852357206acc9b014e10240a2804109ca00b406a86c10f46326c1d184e70a0217c46aa40d581aa03fc2c7c27503f110266ae834b19361f0c39b87af014e27d46a88409255e35ba204c58f1aba) (ReplayFast.packedGroup 6 0x4b960f1813102a54ad609192e525694bce0e2808724294b5e15e9196a54f055c17b817aa53f1a2c9044ac983924444564846ca40318e494f51a784ea4d7a669c03719a509ce2c48272a11f022c68b4fe38af203749534fdd88820e320cac531276d032664c8a328187030c0ca80c89c030cbc09186d2829b06ac0dc814c9beb06bc1704def8ce6056468b4de987561294564846e9b9b14bc38e42678c2a099a6d5c66f274108ae04585350455365e26a83a125e135de18391ba9ad346348c24d29843e3f72678d065043e3f8a0cdc2f1033533663458c9a80e308440389368996316cc2fd4bb98ba217f25bac1c524012da643f8026902b20540134acf81c2500a566c9e116f60ae4598408d96d202324c9c52f1885264618082e91771217626c84d509b6423a34ec5310a6a321a2cdc4c9097e14e212cc261055d095e02084e506d1094e4d489931b2e37d46588dab09d6011415081ff0dc61c0c129859b04ae096406d857b1a524cf4700459b8b3636ac4c98d9704ea09e49af8e0084a7166c6b48d77135237d427589931b2e36ac1508cb1008a07fc371870304a60b4c6e693e31c0209e44fa459b935237d427589931b2e36ac1508cb1008a07fc372899103da33c497c92f310ba094c34e834f1bd2080c96b8d7684a726a46fa84eb1326365c6d582a1196201140ff90af0f421b8c3d7899104a6095406d8d29267a38042f484d30b36363427e485d99e24bcc97c89a91bea13ac4c98d971b560a84658804503fe1b940f683350caa0cdc331885d0d3a036c694933d1c0217dc2f48b7493272b346d5499193520cd419b8339066636ac4c98acd1b2e0a8456782e91b9a264414b818d064126466588dab037206ac19b83391a52052c0a18990959b26a419a833719b214a46fd931f1bde4bcc7008d2906a203740188285196207b40228143234d264e6d589a903720cd40d5833706720ccc5668ad505420af46cb8993263e052aa20c4eb09fd50fe0e681d111d550f627582a10a021e84857910503fe003412d543b83de018c34954398f5a0172a1bc27527fd50d621a9298a7df03448ee505b8ce614bc9f781028e1715e4209419b8b2e180c33682510576416c385871b033550ce05086d6a863173c22145a78b6a169c266542fa3ce1892a16c29305c150ae0b5861b05c148260f08348a3cf1f7c3968342a3bf43d49044341a3be0d0230bc16b23cd184e3098617099950a620a8c40a84f4afc1b8541589b65052a12c52d1bf95036a069412a8471054618542180660ec43a4836080cf126424a80670a1e0edaa0fc499092a125c2498c6706f2316aa0ec249012937061428dc0a8371a1c9f554199c5e10846a25323892e124c991541780de024a1d8c499092a0ec28bcd17906c550561b19179282715e424a84970819504624a84970af20d948bc840ca81f125c249814508c6501ca06c7670ee9502e3bc8742875f126424a8509075d354e24c84971aa550263bc8462876301941d8435f806a0d7c8bc9407892a125c06e840ea80b011c1b854038afa096a94dc5f125350ed628483b4a80300ac02d45e589d6011439885e5215e491a9ffc04109ca07e29eec0a927b94aa60ea92a88d7b036406b80db0d79337e2d285af19bd4c5e19b85d10cd13f9603c93169d033f947f4839b1d01162e21a87448b0f162c2c38668a7fb13741b445838386071447145818b06160433453fb838a0c2c042817aa7f3184417250e3a1c6186429082e2a7ef07449fac30106854fce0e882e906854fc62e685cb09994fbe3218624a7db1a2c9f4527783a249da9f5c5cf0be949de93b80c6a7d30c6464d53e78b4a32ba9f2c5cf08914f8e14c935ea7c30e149c1838789e219a2025c04b070d4f7e0e8834299df074433e8cef06854ea633a93a8a7bb152c90e91d70465496e2a393cca40f151c08142d78c060b5a38ec1c50616021490346f58a3a0ee216bc2e9040619f42a482d7046206540ce925a85af1bd487a871d0e460b5c0c991b6a7b74d5c90e91d78ec61bea081c67d23ae0cfa07ec103000a03f29ecc19d07ad4f2633d867117f94a8e01692a280af00b402b4d9189ae36423b6c0310ed915be2b793c8a72319dc9c853898c224e229a7c1cb269d4dbe149936ea71719d49c5534385224d0a996c5d5265904f62e8813ca56b0b0495a530f8ba64c3a8f7c54b23dd34c60178d30a7af176c09e43b386a20eca6c4c4991b1105b6239816ca7ab14641dc53d386f2346a9e8c1cf231d4f3e4f0845117b54f069e08bf6a31f19ec8c75197a32e4f0a5d5c25f05bd156e27783e10ab529ae5358baaa79b465c8db53cb9c9a0e847825197a32e4eda968c06725a14f2626e8e169bb300bc6ec53c7828a4ada9dac02f21c116862bc85a0a6eb4dd45ea53afa76a302a4e1c2bf13854286850815280bf1e4c017805e97572eac53e4a6394c629cc1798ba2a6f74ebc9bd51a38cfa468c8de4bab85e62eaa531c2ff05d2298a9d5c1f3004d2df61608b7ca7130c54171497d92fa4eaa9bdd38926f54f161798ba494db0bfc1748a6c92fb0b244be53a989f215aa632cc6527520b244e3538f90be4e3a9e1c67d06894f065f4845713d12e562e28b94a7270afc16489c090bf4e4c164885e96e305640ab8b70a31b46342b353bf83ea14ea9ded3bd13da49b45fb53bda77e4ef44f453bf88ba)))) (q (q (q (ReplayFast.packedGroup 6 0x4d2a175c2eb01212da635c8d62911b097c15882af0cae37d2445c299052e10c2444c5e503f5221e31b8430910b121c2448328910717448864881897e00640fc487f89b242ea43cc5490a8e2114804889e90df38e402e48518d024ee2420c4ed274520a6011801921951fce2fb83178cae18ea048c851110e222c3f98025003e008c00c887907d62da4048888d062e1204442431790a222044438091111a445442083ab1ad64ba43af875d10de1dfc3c4887f10520c5c10093da90ff1e1c31e91be8fe74454126801f003200940118b6910a2221c3f9888107d2222c43c47f390a2221c3f981d3222a21041ab83590112483c80186b304061d744378d6b20192146048848711190246048853510fd204e21b846c8123187c7908887202222243388091105236ac953878b22c61ef4089811b0c46204c4418850a54f3c844438671094a222c0e9887907ee1fca8b1cf21110e19c46d5835306b21e2c3de86230b2610c2852c1d3214a1292808cf21110e4454420854920224f44409488388a2405444150119e42221c88a88410a9219c404888291b5615a43d987bd0c46044c2c99166a01f15248c74f21812212244144dab86ae0d64301900e8123024479090111b560fc44445011910e0724338887f222a21041ab8359110212943c4878b0eba1b2c3de8d6b243a221430b886f254e0f1c8084f218122221c0e4867110fe05bc30f835706b21fcc252848f0f16185c365916310dd36ae0488887039219c443f816f0c3e0d5c1ac852d22221e2c3de901110de185c247409190fe4454420835706b2024417b886f0c2e36ac44083ed1112494c1f787f29b57221443f911510820eac96a90bc812321fc6d5888907da220443f816f004600641fc87f30122021c79083ab08f622126d5d1151082494c3f98dab07de22026d5d1151082494c3f9852d0a9219bc1ab83592382221430b886f1b561f743ed87630f6a47bc2b183f5072e21e288ac23d22294bee35b878f09494be62a3918ea5b3074c8c7524588ba114445c901511654756091832f23aa4912965c35506b2125c24c8817202e22ca6e6c66f1b994a160d28348a2fb076c18e91549e430d4c1aa83571e563c841f9839110f1458e04392a694571d543ac875d0f1e28ac1eb488b86b2116422d844d1116204c5b08882a22b08fc80493b107fd442e1aa8359202f04cc22250158b9e4ca2808c2f7250940262ac9008a01f21bc300900d8c2e2212805c1d3222940261aa835701720f92803c203200749d48fa93568d3302e434c50018a5a463a7ffc6310c5a19a24d6c9ad08be11644d949ad968a11744d645b78b6e17ea7fece350792340a7f8d3410539387e1e483c51c3d3f460e491328a27144428986689f4f02a42a58d149ec30bfc4844f5f8ba249f27aec4bb25b13bee32f86510bf916962d285af09993a3e3458bb89d1b1a148b14e8b89e2173c1c64e7ba67a17ea716cbdf089e2f6a6d8c03506c13596885896e9a5300cc693c4d509d637523f4c7e91df52d8609984478b9e111a564c15915911e5e298918e8e8f1df40ce846c8d3f15ec13c943c8b1745f407e452187422d840fd4467a08a34a4787441389d64bea07dc0451ac901e607d83c9078e3ffc209807908cd13ee1fe824907f5104e1e480fb078e3ffc2098fa708ce14846ab8d271ffa12d4800822d072e162a25ac0790a42085223ad4090e85119e10f8fd087bf01cc1ef83ba88270f2407d900286eb11d437a40fb84ae0e3c20980fb08563d8c268841d1ec2003c2148f64801f10d4274834d0bce15e4233800f001a0dd43a1873d0e7e1ebc3d0879709f61662209c0fb078e104c1d284b48827104c20484b588563d72209c42b1ebd10266d883db06d2004c00a92cb071103ee1e380fb002a102420984b506d2402c6d89010896b0e948054413878e03ec00a8409082600c42688257074a3a2c80381451d19104e2098369083a40246d8900e882710741d29008881300c420e840904ae104c25a93c71d1d12d61c780dd08cf15e427484d7086a179c20887690ece1e8c3df93188827405402c8e9088131074214901700b23a4a07dc41d082613041e380fb201e102480483a51c5a1a7a204c0fb0812051421490170062119a07dc409082612ec26083c71fe203ec1b4801300b2401c1c483db0852404a02cc14501ba0d4401880470732016207dc14501ba0d44018838f074a401c0238059886a39ec25a84b106ea1d1c36386af002203ec03f8058a00f10a48064ff18812051401884d70af2383412b838f1cf6402c746c5e71fc60a147f84e7b828a03740188047086a104498f876e9c5b004c1ed83888813104c20e84290a0e0f1c7478e8d1d260d4406e80410a42135c2bc869f1cf63a2c0f78e91086a13a42044413882638b420e8e8e9c5b0f1c2098031085210748079017028a0ef41ed900908cf4adc80a441381ba0f1c2148257071e104c1d28e931d1a3a447458579077a13a421a83d325f21042209c257085203741e3846726d215e406e84350826104495f929888cf095c1d28429071e037401883c7200e40341df814508ce1c2c3b786c70d5e38b29b4c04720260efc1de84350732119c1e99427081d4be697c8768a63f1b1c35780fb010e0162209c38f074a40448058d27077a0efc023901507a6119c06e8435284e104a97cc73f06dd) (ReplayFast.packedGroup 6 0x22c423d88a30c0205640f184970866214c3fe84070b2610b46d5800907f21f7a203c48708f6122420347fd90a622c426584bf1c4a22b23fcc7ef003e078c3fb88b10606024434783488fef132425f853f00451fd61a9835911251fb631186030c0221ca36ac6cb27f50db61b691ee8b3719ec2a3884c80470d4c1aa83590046166c3f683c70fea3c8a011c35506b2008c41283c51e7a10d479743f9849e223c2298497091211ec41788ad114622c48b7860110c60cbc2e486d50fee0fe41f788a9113e21e4337836d0c961d843fc46d582560cbc3008159038a1ff444f900907da21144548549014219bc36a47fd838a04ac1978159092e028c1b686d30eca1fe68f787fc8feb10d478f47ed86a60d541ab8359109d166e1e483c3107d008e1a9835506b241cc21a906a803f0d541ab802307da0fe41f9848908f6007c2cd8455100a206c40b87ed06da0eac0438f2a8b37008c1f9801f08f60fe41f68895105622443fa83ab010e20fa011c7f90912121c23d859b003e008c22a889511362264415852d104a0eac448900907de210c92987f48047207c4028823103614b441283ab102e40241f7880b24a61fb200fc025003e008c00c888f08aa20523fcc3f507ce212c0928489090e11ec2cd87f9116220bc45487f70b06228c44f866f0c02056443c80a30daa0cc43fed11510891fe63fe8831116e1fe445d47fd906a1ff43ff8801075614b44124835906a0eac412883f010e20e4296883c907f0d541ab83591e5610d47994835906a233441f88c890970fd41f387ed102e007c00c80250046205440f83570912121c23d88051046166c40d80870a5a3cda423c35526520d5c1ac8445035e195c23c816f108e212c247484d90d61e6a425d10b004a007c0118019102a0f540e183552652197c1ab8359088a06dc1f281af0cae11e41979015115a228c44f88b108be12540ac866d0c02223c1f983f511521fdc43c80a3218d211e243910b004a007c0118019102a4054453845d115920fe929911510951fe63fc9253222a211a407c3552652197c1ab8359088a06dc1f281af0cae11e41ea832f0b82442c80a883f103a2014410881b102e4b2c33b848d0756208c30092810f36152c407483f86aa0d6422281af2652195c1ea9015049e132c25f8353107e117441b848d11a218ac2df8857086209440c682e110e918ae0d381af24ca046c18c91670122164c29a862a907f0d54994865f06ae0d6422281b707ca06bc32b8479202a233c41d88cb117220fc1d587890eba4874426486da21640541f9882b10da117c244880490db122441d482b891220aa1fbc8bf118a19b41ab8359039221b430b88711142055c301919d0ff60fdc899852d1181415e45088c507f223048e083ef11653c5e29a926e90db22fc43688bc82f70c0c0e3867908ba0b2445f921308f61cac39288a1117a1b3c39087bd02b205ec85e83c72481387617e91b09b13132c25f84c9098a230c22e8d6b103135be34583489ad7044c4dbc1d7224a0642412c35506ae0d6441247ef86aa0d5c1ac8489090e11ec4178835107a1fbc402845510560fcc1f388390b3620c429683ab104b421421a907c8fdf20f4300882f0e1e125c1ab88251076114c2e2866d10560fcc41c859b0a5a0fd41f387ef1062028c2a383ab238a38744db482586a60d6494f809105fa2094449c5b9201910e60ac84388e1f1c3c3af83c51025218630084cb097e459c43085930b7e189c13a87dd01fe1c8406e846c90db23140e4867702de0d4c1ac886d086203dc08c9147254d21b646286010b26189c3ee886b8f2246fa434c08706a60d547898f1107e60e444494849a0120fbc1f688490ff6494c46048678606219a3efc863056e1f7a430c35506b22182433d11b012121867bc84351ef9213e836843520cd204e1a9835506b2412c21a90468eff0bfc8d8475f86aa0d6478984351e2d1b5624a81a30daa1e6c3bf88128e1f0d541ab835920a610d482b443987560cc46b5854b01521d7c6c4877f087211aa090d01506aa0d6422281b706ae4ca432f83e5117206bc32b84791196170409083d5054e1c3c3b188ad1ad6213688a884e907f073c246920d11a5209e885845d06aa0d6422281b706ae4ca432f83e5102e06bc32b84791036170409083d5054e1c3c0e481591ade203e88a880a8fe30eac85e43d586aa0d6488590150896203c435845f08ba218443383f307ea122424388690fe2209c431886d24a6445441f42ab85560d541ac8445036e0d5c994865f07ca06bc32b84790896117441b8867118e22d40e18159065e125495a80a9222a2132155c35506b211140db83572652197c1f281af0cae11e409085c1221640542258433004a007c01180191036203c4108817100a207440a81c902b2116433b83ab094a37a43c687890c861c343ae82ab1ad61d141ea4c918ba217e20bcc1c702b205e23efcc91263e1f643ef870d0e5a48b490988bf091220ca98fc6010ce6189a98cc7df0e5a484a96ac5eb24c14a9e0128019023e442c42a4d17810a345a203c35306b220bc45188b10862071c0ac8d4f01ee101a37fc4db0af61bfc56751638ba20ac285dceed20231cc46bd500d823210c2790c32f06560b2a71cc0110ea60eda6fac349271d36ae1fa87f7202a22840f183f307ce0024454889f10c644b4051832f0256)) (q (ReplayFast.packedGroup 6 0xeac1e587550eba1df41eb864308dd2206051921a901f19bc185852f0c511f7e3ef925f056619344074879853250b23eac7d5142e113c50747d588a21f52175c2eb2531174e14281431fc504de2e98137088921de2f3839d06ba21d639b87330f5e1e8c3f2416b82d6186c99982e1096a434c30b48738406028437d872b046218fc9f948718462190c8cc486f8a6a37e2436c085249d21a68d9920e90cf071404291ce90cb19ec9144863882a1112430d187241d217e1c88f2c90b3013468548578cf646fa42ac08721cd214e042858c909f028c0e88089235a0eac062863f24461aca426c3b325d502de05b8026836b01b442c81b52639174e2218d1b0ba609ba1f8c06f0076024c26e851507e214ea307c60f0c751e5e337852d248114160e487968a071414255850289df00b4958438789de0e1a425c3770b4b433c91c4019803216922d3c0190b4d184e00c861282bf00640af484980324fc2423c01923e1211600c8cde90870064850483f8032346241ec019275520ee00c9380907300649394837803249e2082c019020920d600c924a906700648a04831803248822a6c0190a9920be00c915a9057006487b409980320262414c0192145150600c8540804f006401344cd8032133208fc5470a5a19bc300811f0fba188a1d6c3ad021d209e1e383c91f8120962e7910c82cb19bc0b24823878a5082410c4f11fb909660ea943e826b04d412c481f8b964f9a40ec67f2791206e18a8baa88130e9420440b5803202d240cc33b12f9205e1cd92cc902b05749194813811214c487944c98cf61322408c78923091bce2a4867b0de64462407c1a7069120363b191ee901704cc9f248058b6217ea400d3f906411ffe33993f68ffb151c8cb47fb83a24f0a3fcc1b704711fde0e8925a8feb028c91347ef8a8e028c90c43538b8a0d4a3f6c2a11dfd15b62a982388acb080c2a4856d0ac91f7e32b864f061a4a14170479d861e4cca3afc42f084a4232387c5b10cae32ba2bbc2e105ba147c2bb417b82c605ec1714697806a1a5a37fc03501ba1a5e9aa83628d1b0bf454f462b8cfa4d1a29fc53f1d4a0e6c826453f872a0e4c756453989b60d8a265c4d525e113260e99214898b09e437f44bf87423faa225c6890bf9101e2e882b487f70c3c64d43f983c21a14188834887ef00bc43743d582b20bfc84743599bfe3ce483883c71e510d4e196867506a50d5e34b805c86ab07349e143538a8e1e72175d0bf1c650aae0db83e482f7193464d41218d1a4fa208fc7630e420eac9ec91c2812310b42fc4025860637ba00cc829099612fc26484c50032128c1fc8025023e113c22e889710320484419817b118a093c04882ab023216f48b342ab8cee21541629112849f1a14904417b8c3e0c2c1fb41218032047c22785df004a0fe46c4411f804a0064440811f118611446b38820823f31fc440402587f20064265802506aa0d642259329088a405488583d50c9e195c0d781a71bea047c22e817b04de043c170887704a204820bdd3290cae0d5c1ac8355088a06bc23c90150032047c22e88cb0cbe06dc1f2924522160fe4225864f034e37d4251835324ca20ec42383ab091e16f421882910692408c170915e823f0d54994865f06ae0d6422281b707ca405488583f90896193c0d38df50cae06bc23c80191042206c40b8677023e499440288470392209c0ac824f1bd20b843048810823f442c80a882107f20d541ac844b2652193c22281a71bea06bc32b83d50032132c012826f101a0b8440882510336209c411848d1009008e1fd8403003f02bc1f24019803e229c00c801f023e1fdc45f4019803e047c45f835306b2229c01186350862006440e84570bf6233a00cc4bf003204640fc411f803e0d4c1aa835706b24ca4222901522160f5432786570cbe06bc0d381b7119e2074160847907ca231c45a88a7023e0eac468848d106e0aac12788810b7a4cbc2188875052e408c1a482ea823f187c00f83552652197c1ab8359088a06dc1f288b50cae06bc23c88c72216207480a88cf0896132c01284bf114e123c1d5816f0c56203c42b826f0b7e165c809401f8912121c23d801f07f2047c885911b1066231445088bd01220c0c82b87fb10d21eec460411f87f2007c23d84870912132c01284bf0992131400c835702f6047c8b39121202a206441988c5114222f442a884910ce03e445983ab1ef505ee1fc801f08f6121c24484cb097e132426283570e1e446c048853902f6405434485f9103220cc45088bd1092174418188b310ca0eac15e902282f7121c00f835906a60fe488d85390122122425f84c906aa0d5c0bd844b080e4e3c29f92608a7312fc264835306aa0d5c1ac88c5104622c42259015271e14e4469470f87f2007c24384bf09920d4c1aa835706b2164c2dc936f22361c3c46288d3104622c4225885f0a73117c930889b07e614e2387c3f92236024400f847b090e122425f84c906a60d541ab83590ce605ec2259329088a4e3c32b81af05c2101c93085250a721fb498c886c880f211c417417b899612fc26484c5103220cc0bd88c287f30d4c1ac888b1101007e25f8019003e0fe40fc835306b20a6480643f9803e050423d84870fde1fe4409870f0ebe22c4451803302b2446c048867307f204643fa8861115a1b0c229936487f3446c04881c7090e) (ReplayFast.packedGroup 6 0x27ba4bece7b02a1231e0428a748d2f1a5c46348af915e3c62469c1471cc123469dd8e9487e30fc487448cf8b662336340863a919708342cdc1f50b35232632b864d0bed22e646488b914e5232618082ff15211a5e1808f608bc3051495186970e7600342f048c791f60c2c4a248c580763842461d05507423a9a460c1d71fcd1f7e69885e70fbe1cca45fc3e5080121d62f388751a6122e61858bd6916b13546ea48b1808a13ac97e48af8bd23c72456cae1132e0b2457945878b0e024a455c2bb16fd22a615f810e914b26b408748a1803a106a44ec07b004d1f860a387e0819332644e480c891372f9c15e8b928a8315042224899a816118244ac77908c103ae075810e90b30b244f944a1894209ba3f0c2a10fc117e621a80dd0af24b0444c40eb81d611642298b5a8b9717e42e5826e905b113459a47df8f46140a3d5c44116b11e0e15e82c917211d5619b8131037d1c2e083811501691ba612f830d0fbd1b9e05a82388d53134c85546698d5219a483046a9a0c20e8c7574669a7fe19a413a84e50d521e9c3d486ad0e32409c7578149059a3ef402282a109de3fe492e8f808d534ffc81386690d524194269850109d63ef2354c66904ea4cf41498f811ff2051c35487170d5a3abc01680fb1f791aa616682a11f7919a62f890268cc3136c8bf465b8f06447429c465383b6058c18781908c1b443c6048535185517fe2e785fc8ba72ce41888b268017002c42c438780160e1a2dfc00b2159144e00585128b13002c7ff4071801601c2139c00b04e5161e005936c8b03002c2c0450f80164f8227ac00b262d139e00585fe8943002c2c4449f8016498a077c00b01dd126e005860c8567002c86c405180160142029c00b00a50a8e0058668837f002c0df41718016161c72240d981b205c408041bb89aa0d8a0d6c35b16a503ae5a2844f168503560a280ea814f05147f14043979a11444ef400b814e002c0d68dbd09424d6465580d5071e010c016889501ba03fc36086a909de01146aa41ad89424d6400580d5071e372c210935b083a348c6ca8daf112a03ae26d88ac81ab194c24d849f0cc217e460c400b8942002c6cf80a70942198432985f7001606b407593590376139c0a189ed054613d46f1828b056636944e582a101a913d617f8301131a123451b42a3a6b2128433086530bee126c0d680a709ce050c4f68d01145e19fc24f8a21005a002c0dd84d30ba61f8c06a82b513960a8c2e4843b0ee24892273cd3b0016128466884d309ce029c07581f5008607b424e850f06a215e46e083c10f7e1b74283852b25c6332a24ec57b054237443738dc0835b03ac9ac84a10ca606b4330849d06920914186823b048e0b9c00585f7014e13d444a88ef134628a44ed8815146513d62508d9e81d74d6425080430376194c33085bf048e002c2fb80eb056a34ec9ff810f230622a42f484f909ea334470285e506c516fe9ac84a10376194c33085f9056a2c62250c00b083e010c05380eb0b7e10a46d788a9196a37cc0a384a10cb61d54a1c45bf81aa107c2df875507421f0c39d85e18d5e13ba2dfc035008632ac65f8d75273a196a2cdc267099914de2bc8c888a1f127c24e8ca3268232fa205c40b113112861ce889a892313546d14043916a16fc6e580431b520a1c05344698dd20d8a021c8b5093a127c0218d95268236f42df8dcb0af20d4413a84a10016139c26984690922447c67485371ae607bc2cd8dc5266a36e49ff850f1b5e1b74808459b916a16fc6e584d309ce127424f80431b2a4d046de857906a2322439887a10f9236bc0208369071e367c280453785b207e4191801504760842248c8b5093a127c0218d95268236f42df8dcb286e36bc31c8dc508d2002c273857906a209d488f8ce90f921cc46448d7305b207e400a8017264911a62df86610ca617dc45a8dcb0086365445086391b8a187c25d800b093a127c9a08dbd014e13946d7848d01ba134c273857906a2322c24d8491093a12841dc8db90a120f0c4c287310e6a1d9c36e87ab0e16227441688ab114a14dc23485e10b35228625d84df09ca22840c788b519d236bc6e285bf1b96002c26984e70cc2194c2fb849d093e010c6ca93411b7a15e41a884a1077249846dc8d7b0a121ce436c88af0b2e22aa450c49d0936123a2dfc8b5008636542c282750cc206ec15a88b084f705bc2474043808609ec0534043916a36a445c80430015053e1cc88a0808722d413f8dcb083e36f406a8043117a36ca021c8b527c633a401884e3116a18dc07b82750376194c24d849f035a1984250814f0bfa16fc2148c19098636bc1c7838d09aa0d8c6558895008633f245ec397114122ee47588e7089e23ba45cc8b501d6348a45bc8db056e237a45acd3b014e0a140058275116a4ffc70288b319a122d633081bb056a029c13b80eb0016194c0d6814f0bfa26f41a484290c6e4dbc6518d9b116717943e148b184de005c8a248ad84fe45da44bc9850e62441406d857b1ba2136c4c288970e6e0b0494648a9915200d40178c96915334b40168cb4914f09d490548a385422b3a450c43511324afc94a489f85722dfa44dc3a31969162e01a858a913310d48664897930a00d46dd4895828a051c65548938146151c8f44891847e2902447c0d12629222e26384bd0a751d5602280d488df004c98943cb82b2))) (q (q (ReplayFast.packedGroup 6 0x32c0678050a0e708846454fefa03e40a474a8a0f1bb23fba2d1d13b1d4240c42d19044912b1cdc2f38894a0e30344986506d990a115c63745658c0615922d1d3b50af63fca2cec5a3095a1672835d1091d2d1eb63d680fca0cf49ac8758cd6975b2eb4787458d85f21632029c0cb00a5419666b80a32315416e0448f0ca0af14c48c69110a0a7164c7b08b66a0a31ca43da90509363113422d89b0a0930c1c8248cdaa0a314bc2b350498c8644b2078c0f105c535be6b78cd9012935be0f28d6ea0574f0c1a2938b1901408e33c925526ad405641982388adb02d42b6501197ce2b9c5f992e9175d40365ed89e108ae2f8a804c53120110bee17d8b3114a20c0c5aa468d8efa11aa17dc2fb17ca0c2453a42fb85f61a32804c08b04513e1e4f2844f13d911ae0ac846a9f0b06bc7c2488192ae2be44408c3288e711cc2184ed98bf6108ca184d0b866e03b491f4b538cbe342a076c0ed1db129b65368b5297731a245dc4c89877a498261dcc3b19120f1c1e48f868a3b249446c84511241146628c83b888e711cc20d45198a3214727ffc2c923f13fae57b845115f13f766cf830b05fe2cfa19fc33f180d03d607480f49f8710742224fc199ca0f246e14eeb9dd640bc1c890329dd70e5c1ce902a904f3f0c4138eea9f2b190c5a348479726211a7c5cc5317c60c0c54e4f85834e06422f0c39f0bc121d61d088748fbf0e743ef449d850a127244bc27f112d214e17f88529aab07347c2400f872e003a68cc2f91a31196e01a865a81b300c406c422b861608aa410c6751aa901360268820842f0a2c16c84bd09764e1410b4e39869e38e27c4c1c323a93e162a492d6801f134c0074f618602416a35ec32f0d7905ee187817a9a2f0bfc68b4f3d9c5a2f8a79cc4310906106a66fcb41181a302c54289f1180a070c66f4f37a72219c45ff4f33932a4e645734f2f93ce273c4ca92e913c53cae16189fc9e5330b44ff82c917ad2e165c282b726ed3c8e16282bb16f531966258b4f058a2f7a5a1c4eb07922d0a4e6c2c9057e27325adcc6516b5227e44f8f1f9e3e26cc15b89c69e3f0af41618b1e9dbb4a3c15b82c3137d3b6607881be9d873a5c1e48ea0868319cc1a04e85956e114c5554e8396222b445878ac503362b625f4c9e908aa2fa23f8cb31167e1fc459b4d7b8a9a35ea740c1cf13c1394e7408e5307863962740c3c9078a3b0a6d5c67124690cfe19f844d08b6280a19fcdab13e101de03b83ba822b19e419f4107822a041c013480190020ca2734c387197d3996752901f02863dda731c1af00f620a2722cd9f149e0c0452c4e2585e6293a70dc2e905fe299268cc2e905fe29322ebc9df1a3227a21bec5d706f93816026813307191a9627586a522b103be02880ef086137fe260838c9bf3087c7f04df5860246ba147c28f096d37ce779821d1e0537be0c7919e9b571144601451f8a3e084a538cdab14e2298417a8a829bd3011c0228fb89bc739fc10f8e4e9bab40c47828dd1843e3f5a6e5c10f135e11745a74dc59c360f1c82444bf897e088410d8fda897f409c10f8fd482ff217c25f821f02fd370673e821f1d4136f68138f030792407a6ddc85f02fe088429f4db9980e46c45e44db382661772538c2e9060229c26d7c991174a0bd45f24dab85fe0c2c1798bb09b4b36945eb82f5174536a6341863a9b4b0c041748bb49b4727dc4fe89bf057e277a6cfc2f9060a0c1c5414d9b8b9e04fa5c4cc7918c22efc9748b0e93ef4bd415e82c9171126064ff89df130200944fb4783a59e1e0c9c989e08f071e0c9644c97828e052472e4c8b992e322a6cac32526ce0ca26c4d33902a135ee29184cc80eb01d410b4d75933e4e645874d73a75e301a6aac6770cda320a69dc06f07c934b65408a4f0576296a691cc99227d185619a82a305661852685c6571a150e568188ea1072a40d268cc44d13c90b6e28f82da9a17148c5c94cfda1f228cc4fd84591459186e30d90fe85cb0a2c172816902ce20f2674c00b0719337e07c939685b70b6c1094cd18422084c00a84bb03f11fa63f4875a8b0316048904ccb810a295265fc00b071518ce317863290a317444284cb5a6064cda09bd0d3026d227e59c889f13d12fb65f68bf88c2b18542664cab969227fc15c8b8a915722ac5fb49179236236415e891690bf217c78f83971e49217e1ce885e97db27bc2288bec935b26b45ff437d86fa13ca2cfc59f00b92dfe01c8e1096b72dfc5ad8bf69947073c46f401980324b4a046c065011932660a481471cd1325e89a81471c8d18ce31982a2991744d47264bad8bce3c2a3c1c783175932267c58f9498773b6477083c31db92eb61608b7a975714d49344389870e0e221c9c3931f12399c1ca8f8e87272eac1d083931cc92eae731839b1f092e4e2ec85d5099922ee95c88ba8a3b14741514b91885217ea021c04317a12e165bc82bb17a92d6e16089e896b30c2c4f7470b835206dc385814a91a7052446947ab809a1eaa5a9ca7f05e62eb2507ca0f0be217ac8314ad395a60af44d14b43806622d2514c5e920a123f661d8100897f3a0447e84bf1d0523f61c983951d09230e045808911f914fe29f88c3208d28869e58f0a941f40a42f390249397179c7ec469f8bd2134c34f45898bba16224e4d14d04e20aba2cdc2e30c32166a1a6c34d069e414a4d6cb850582) (ReplayFast.packedGroup 6 0xcfc2fd910d1106173c02185b91dba3c7c4d8845b089a0adc4e240438086175c22d8be8867f30649de93d716b624b44df867f08b611644d180a110a649c42468289244e28da0b0c3a707d210fc124823f048e061c1f483a706d60a2419f816105120dac14b811b052202541bf90f9125a206404482ff082d0dfe9bd84a127ae2d6c496808906fe052422e8e491c960a845c1437f93da278c4ca85ef1f4d0586123818705120e9c1b583e9047e09240b0833f9632495c9eb84a1075a0b0c16282f9246e28bc33f91ac82c30fa41d38187048e0cfc0b082e7051646c487c8b5a82c30cfc0f98247030e0a242ba83e9074e08fc124837f117602240b090d9082e0c0420c85bd0c1e3fc42184419944628c42278a36882f3c4478c8ee91166393a0b0cb7f262a02540498e5d003605841c684c309e23ce42de82930aee0ac44ee91b116b50dfe19f81f303ea091c0c385710aea0e9c1be93d706fe105c5ad85a321b246c417f8819091a10644ee45a383e607d41248b7f012a024c72e815f00de166c6bd809913ba46c219fc1f5048e061c14483a706d615c42ba83e9047e0924250837d27ae0cfc4968299011210c49868415087a322c30a8f2e894322ec9e080890faa49d4359875d23de3cca19fc247030e0a242b883e9074e08fc124837d27ae0dfc20b8b5b125a022419f90d913da278c4ca85f120063c6410e8f40867f07cc0fa824916fe02540498e5d02be01bc2cd8d7b0c263cba144c78327ae03ca0c3c247047e09248a08187051217ec886933d0b9e010c19f88690cb50a260c39141048e08fc12493bd1ae6096432d84a1114a0be42d1833d0e4e1cac38486b910d203dc76d828923c2179c4a88af30112358a434d141049215748358d2313960f2401c849a894307cc25089ca8cb7096447089f9132e022443490de8b5b00e4a0b44e7917240a20c3c3a707d2061c21fc4e72219061e1d383e90aea061c32d8249087e00f425081f9097212ec1c6801b0126322221fc187074e0fa42ba865b049222ec04491410aba10fc986849ba3c216b4782443f830e092412383a707d215d432d88bb011227dc1d6843f0936168c1838bec93ef450413a81f3139627dc14c828b261a37624fbc5a322ce2dfc98a80950126006c0b0838d09863ce42de829305ba221e4ee89ef05ea273a32dc0f30bfa139e2fd8e8b18fe138c9b1418787d20e9c1238825030e092427384a1241612ec32d84810772498424691528cb701848b3818b22a5139e99e80f7049215742508dcb0566096417c833d0e5640a43678061090212343e68a9902f23102250d33d228209d414b811b052202546f9449ba2ce168c5bf830105f245bc4dc4187904a15c41d382470936061c21f8887087a139c2468320887f092484a83a72282091c8b389f71b960be4159cbe317be11744f0418789364f5c41285710aea0e9c8a082470aba12841918329066a05bc0c785810862061c21e843f21a6127c15991751baa119c83e865b1cbe1f7c7b844a189360e9c1bf93d7104a15c42ba83e9048e08fc12484a08b47457c01c8dbc894345042d1916700fa02549af80390942057c4e5915f0aee120c8bb45a393ee372c291c30705f22f9224dc57106fa15d41d391410492157413a81f5082e133429185bd013218ec218930d051610f46ec85a3093626a41298b431b7d272e8358d2321560f0c1e48c8b012a024c037816f1eda178474d4523874e450411f82490aba148c14c90e108624c340c38313087e272c0388253194e371c3ef8dbe8a4715c41be81f50492105c26681f3074e0dfc9eb88250aea0fa48a08247047e10648ad915f22ce2dfc049806f0a46184c8b7917793ba3cba8b7cd23043a2c8a8b3d2611aae12fa8afd39f282e36f28adcdaf13ed106630a86570cc610649b788792856057c24749f79d2a407c7d588d124fd26fe4fb89bf057e27f28a8d15109fd40a68149025203e1f7c74a5153a6224cda870c431087e43828a0d141205e0e8c74b5141873a0e7c74f44a18a5203d4250441988620a7420c843d0c2a09ca2d6d0ab21460d8c39987a309fe13ac8a08ee6882f16b420b8430a28f10ac0a84519882a10f428c514187923eca89fc489012944a631a853ca24b42dc88d512181a24d3288ec3e71d1544564f888e31306444e042885ea21f121c29e4df39be63762759c3a31d65381670283a68f571eac1f2434784ea0ca216dc34705b60a8a885c1a922a544261bf804ea1ff0a34944420f841e08e287dd3d7070a344427882b48f2713543c94e2ba54a37b437280891c5543e6158804d055d1e4e2f28792a1ef156484250e98b9e0e2a873c2b10f560aba842c0b9047117669eb81b721f6176415a49cb84ea12fc6ea8467052e0a2c8518dd920fa168c842821f13954386218843d249115b61d383e907190836106856c93bb0c0417489dca1b305240a38d23191608847304e5d8292051c6918e5d043a3982867c4df2639431e15183870bb905b600d801d02da002a85fcb93056142b606888c4a157135426c9040a14700bc01a8e5ea14328242978a0ca11f3dcc846cf55043e3b52842c57b09b64a2c87087c5073e1ce475087c91c9941f67f98fcd043e3bda7f7c52f146d37667858f0f1c9a3c1477b85e71bb137ce7f782210b4512fe25f8df31e19033e4fd852f13fd032e8948be080a3)) (q (ReplayFast.packedGroup 6 0x9ca081c5490205161e200837b07c60f6c44e44f1866250ca273c087018511e676b83c51ef511367db9047209a3fdc45e904a882f0f141e49086838306142c340eb8d5a0172041c61308f1010e041897d0085020e021808301d606340a840eb808603ac6b5808281d7010c041818b02a1020e2b980830492091c075941d008607049eb813105ce217c0a981e3082e3a1422c8439a3624dca20bc085011624f48d889568383020c0e0824701d65074021824902a2217c14b919b011202142788f2314a1020e04180430872070412380eb01061a0ca0e80430492054442f9387267a18ec308841701120ef219fc0851a5907068a080eb8086113409893d722d60cfc0e0824709ce0a2c075456d8d2e2d12075c2e702a6078c075869723624dd2226c33f0382091c2738043072607d46c4433f8ae6020c021833f0873472c32b8da9267a054219fd41d049207041c2824709ce020c02183930c2a0cfa20bc41722c907062b981c0882f22d415f82ff11ed0ef670d93c514e9070604184170c6e18bc173823f0d060fa402183f3048e139ca0e824902a24af4891910b074e4ce414b85710c660e1c25d84bd064201340df81c1089a4f5c2b6801b09020ef443c83590bd610e48d8897118c2213c63c443997d62a045f38ae708722fca43ccc6523623cf2226c0f7233622ac85a91b127f234b41008085216205f220bc23f01061a0c1f4804307e621e40a88417267a0c5c8e54417848e0924273919b01061a0ca0e804302a24cf431d85a30cae184428f8421225611340448359082e17ac8b2444d889a386c79e48799ace010a34bcc25058a2f4230ac6111b524cf4893887889cf020ca0e8043028209242ae84e7070a15cc34b91e10c2a3b0c30f8151267a119c43a8dd120611a5e124941d048e1574021814109ce0e141f988fb0f9a231a273cf0b1e0a393477384d5005e0ff602284eb22a1020e2b98083283a010c124824707fa139c42f938701121a5a1fed41d00860924273815110be4e1c99e84f1044244ea041c24701060ff4a0e80430492139c0a8933d126a02240458697141e241a49acd67082e245e7ee8e448107091c02184e70492010ca0e83fd048e020a47dc957010a2a62041c151267a020c27888c3a276088450744f189e2256a041c0831f1621b62f585f11e85175e2eb8bf9061629f22ebc30105fe2ae2273c8b702a1126e0e9886c87fb091c021855d07fa0fcc0a888b7267a450427343fd848e507412485750ae2175c930849b071e0ff4775449ba83a010c124855d11860e1445c8f03116e126a461c3a71ace0ca48b345d7a2821574a0e80430bae359c2c0832905f640a245bc297065122d649a82f311f522ae2d9810f16720afc58f47f58fea0a1413c8f5a8feb3e0c13b8ffa8f27026431d45b391560adc1628b9a87272e140878b1b057e2cba021c57300850e16461913c86ff0e141bf897e870b0bfc5ac423385822dba041cf111dd23c643c98e4e808734ec0418043046616cc123838f0492220c88685fb0b9a173c99e83ed070a0e4c0a387f510be36ec0448299116e245a3fac38f091244522d9c043010608cc1f983ed1a76091c12488830bf62de42d982990536296c86c89f313e2277c3fa88e08fbf1fe420342339a76020c0218249048e08fc11983ed071e1f7c42f88b527ae122489c48b5811224b242fc85f1cae0e74728485f873e0e8c79247df871e1e0c5f693d721f6217c244900d19120b24278c085153908ce02182471a76020c12483f3137e471c0448232867f298c20b42338faa1224243847b1172260420b82971915020e2b99141008609242ae808307da0fcc69d926101ce08ca041c0430492157404184f107e6122489e40838086020c124855d00fa0fcc4a389f103960fb460080a3018a1adc394824717922dfc3ff833d181a0b9c19f933d1749020e8a0823f0086091c124855d1a7634a41f6808324c212d4119c2330912230a119d1e11e0a39343ef8467267a126a041c2490aba13c45e48aeb128e302c600867903a20d1405080830a961cac391876321ea0f64118823309da080410f8dd5116a410269dc043049244fa694c3f300853226505899913c2260c33c80a110a52fb64ad893d0592238a1fec3db07f92fa62e690e896f34a3c76e89df05722de25d2c8c91b512e0e7a08b439e8a3bbc34f8efe918f231c49e4a5b97ae27fc15e8b8a93f319cca1749f797f20ba45e0437f8602263a19fc37f043a0cfa3eac7d526f23cac08749dd80d234ea2d2c5a506e5272e7618e4c938b4c145e849bf927626c64a882c911c121a604288199032296c4bf82c115011f569598bd489e313c478543bf89063f92039c073077d1c2615882af172606dc28a8e628deb06dc731465b86160bfc4d644f19c9a3c140178ee709d63c2c45a8f04898713c432d84c313d1196e16382c317ed185693083e901cd17be57182031749175e4d482531b7e34a467242e5864a0b9419445a39b52183c37a444d889a105c6f1821f00563f847d18fdf0bca0d922bbc65709e6185213ec27d050e3d62278c10f16720b244d944c3858a28ba250c9ef058e2ffa226d061209e3abc3c98fbc887f195c279410b821606040058026867f3f647eb833f1f410dfe82090311f660cfe8518d26830f071447541618b724d7a021c573049208fc123818702c2) (ReplayFast.packedGroup 6 0x42dc7fd4de788560a7228bc5730a2e4efa2c5c145073e162a6f1cde31d9a0e7475d4de3873e0e8c83b427d84fa4dfc7ba4dd987b60e9a18bc64f062d375e80a824c9b3745f412647ab836e1eaa580c5470a922c026b2cc8524322ada156cbdf011629f2076c2ad01d921266b289748a6f034412693150dcd0d461a885368b6f112c2db884889eb13d46cd4dd1884a0e9a6e2c3ab234936ee48b91b091fb15ec06d88fc9b7319bc296926a9b5343ec68d405180be062c0284d8b856216142664d899b122f7c0e68a069b1307547404d7597be281c1618b4e963b0af41618b1c9ac743ac90e46298ce618a269dc57325fd34461cf8d109a53122c5ac4d19812a452429e4d1187223af25d5c573221d05de0e2808702ed032e06585351755341e9d98a8e99d337e48304ca39f7a38ac827405380be014a644d1ef23ae4d5a632c05b229e38ca5d3cba71366073459c4a778f9a1c8c87a8a7698af15249e64bf397a20bfc5454bb197622ffc1858a80975714c45fe4ba7839e07544d54b9fa40e4f342a48afe96e3092484c4b4b9f0a01c47c2849e964310742214a7798664d5c57c4a6788ba055249cc69d18a614bc62748a980be09245d5805f04924282450c5cf195d10f621e8a6705d229da21ec2f305fe2e9a1c6c431074e10f41c6489d889a051461d485d9bce45621c6c8a1071907fe27581fe887f14fc21f4837a11614022c4c21b0442362a2add1b1166114fe32886590c75131644592e10b1111367298b708873011474a43538542131216ecdd70e95077e7248e4b0d3e396a0b8c08b06a5017e901805e82a721740a9907709ae41d20a9c4d109a641e208bc2b7058a2e7a056c89d021d02ae4548b2080bf034402f81b7015602b441a916c80bf017c0a88119267d0426124910e80bf054421681510232077c8a3805f07d6054490584b91271017e11e824502a2046408481df22461d548a3805f0bf633441309387072612fa02fc5fb02a2046411e81df22461d54084816b048a054c95e90ed228e050405e811705c2455c16e864d0cb212d40b8848f07de344402f810f04de2d2c2298b4084df4b541ac405f9b3e1f2c6cf920b089a14fc267805f07263a5208bd0b5097a4972084c109090e359c12283288213359c12283290c7209141908335047a448c173914703be054408b810924164cf441b84b9097a1d547f3826f100212d421c83eb127110e62fd8cbf0ab649841ac8393115617ac21c455b9b723bac79e91b1115511de23b8076882f105c1e3906e887b10f42ad42118422084c5f6c01b1bfd2c6e11c90f727051f2e6e287ca84c3098458d4bb186020bfc55f459989a61662416c82d165d2ea626e853b1c2e4b849fe8515002649321eaca8b17a20f5460e4b6f96de31225d2c5490a0916662f38598970b1b743894b6f99022fd463b8ab527160f5212cc25916dd24fe12c8b85039624fa0c3c1c3030d05b60b6838c918f231c0874b8584b22dbc4f44b7d839613c221fc63b087e1e4a5b8ceb91d6a0f1c72841379a3604da07ac0f51e710d7626a835c955f11445574b6f83a6328a1a0c30106812d761808b468383025401b81c096b30fcc29e4ae7810a2afa569c6390131278e683897e9387270c4f149219242043a530c493092e126462b4a298be21c124f9c66d0c4527264f98b388eb30f4431487590fb52486492844f1241184e15184f30c2523de59892a9169d232e47b810e913721242fe447988f23dda2c3c5871135224e3378892816f128c05b48bd8d1217fa107c67327e902c6058820e8ff30c4474643c189a60f02332c1c5239d166e465859a8cb71ebc2ce45dd8cb62062131c26317260ad441987f88b0f0b245be42ef95a62b9a136c08514a509861828d1905de29820eec0150cc9053617c82ef060e2ec2078c26f01e209b2086c14d1391026629e84870a7a2d642ee9155034a08ec1308095013210ac08e810d0a7a1a14199888b0b0e2d7437481dc90ef28a482644418116022448143e189a621da130c099023617720d4c441037d026629e848709be14ec28a853d1c2e02645b79155035222f204cc5dd03e64b8429e84df01324c7414e888b16de0ccc8be868522aa02540d283e104c2161a5b7c4df263a385c200908504992d7631683e08bbb4cfc2ee49c9a24e0e9c9418ce887c30e9c20083e106f2431a2eecb590a7a1a1419992e11116137c0fc93ff0a764c7400b851313921774218843d074d27268aa81a5034e27225acc4df263a14f4243840121ee093258dcd191c4a2c92584c08b14f7022447a4a798bd21aa24f9c1d31235161e2c383a6937f04c45c982b48feb1fd49be499b874e0f9c1c64981925a021c40c494783c60f9c49cce0502a50d4e5308a7b14ee29e41a98a7e926b2dc40ac8157057e2ea241fc83f02a523de52782c912f5231e5a7844f169522f645e8402917f0e9468d40b3874a02cc20048bd874a22fa45acc6d08b2116c505410b830a042a351cd75116a1a8c4d148b59aea4e64584489d889e2d723d6c7ad00b9020e0d7808290f3190c8c7419b92e224944b98931033624e2427c6750ad11a8e227845d1335014699b805122a51a5e3519158836306c40d481908c67115461f462f88be114c47340b381660f9230ac7cd2022117479740b7904219c433d8c86816702cc05b455b8a26156c15140ed81da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c2218541088a04dc32786570cbe01ac0368069034e0a2c0764787a28e17ec7b8814916bd053e12b83a51f1e10747cc814f1e9d1c7e27283c70b161b841d2841d005a10a438f907f2102051426b82431fc617ac819471f84861b841c78145008e13bc35586c301fa1bfe0b78d0c8b17095c20e842b071e0e9472b8f3b1dbe3cb401680dd086a051450c86a725b5105e2c58f350a4a105c215858b1e6a149420b8f931d82095c20e83a52106016483d46098ae2100a2c5c0d1012a182483791211f2613640b7818f20b21bfc84482870b163b0237fc6ff083e420a37fcec1073e051437f46098c1210ac7c946099a1a10a420e818f2112420c82c80dd050e36443e286c50fa23b020aec60902b91c4e31a801e80a30b7c028470989aa4bda28bc02f0a2d06d60da80b381a202ca36fc65f0f55096649f84a304b1061e0e481868163154c05846c98492433a333d0df2055042e01b810a8b471a0c2d142db86660b6a30ac32f0cda171c3254177814605641d581770d921d743be83d70c861e1a303c6750cde30b22f7c1c3038a071c46f45cb84060bcc38f455b8b6a17ea262c4c50cee19e45e844c5984a19fc5ea42cf859e19f43398c50859f2f843378be481cb13140728f8d059e3e7c26c8e6b1ea63e742938f74898b03947c6802f1cd510e601c80d1282d0b3e07282cf036a3b8a167cf9d059e03947c68e6b03f613147a942cf89be03947c682cf078a14ec28a8f9681cb39ac7ce84391dc614dc7cf8f7509ba00ac167804103f23d4c1d180fb0d4e42bc8ac82a101ca3e0c10d931d1ead14de7ba8f9d08723b8c268802b1ea6149e1d18413229e03ea283c5f102921f8a21cc43900763e7427281f91eea03446b380b30bf63e7c298909288733e741678f7502a217ec2f8814914650b3e0218e6b059e3b8c2b98f9f0aba4ffc7ce8f531eea13441108f8301ca0a848ac90af0f424a6a167c2cf1eae092446242cf8ae63e7c7ce84d11cd615749ff8d670872095c7a98f7504ea0e3c1f985fb28821ea40a48719145e0b3c10e91b089970a8407544c58bca3dd20dac039264e343426f81b50086385c8be8536887b00e486544398be23dd20dec1bd0cce0f921c0c3812861106e5a082c313e1012e87b804b16350e3688d8402827304e41574367977e0b045b9434d8c2a03ca16fd3010492010c29393fe83cb2f1c1608b7682bb05748f541a98dbe45620adc60704aa056a0c8cb630492249203accbb00ea06420a6c14d03522cfc1748b2c83530bd41808b2482e3156c5a741698d2a172a0b3c1a90545047634281e4804f10e47d5401f8492433c08e8639003e45340d7816702d24aec0138367074d007e122811d0492137c70b853b0a2a007c445848d0902121c292805f071e4dec11e880501a60334068817114d629b497c843c82e3017c9bd82491c2e14ec28a801f0a0e18e4292861f017a0d3416f838d20423c0c74a8fd516de00ac3e688170bde10cc0b89010871b0e3414f93d71a16106c26284cb1d623aac73785e909a615e40f684eb1709132e6f494010d4e1aac35790af0f5e1ea48ac8fbf0bd21f92262cf13115e3ba478e8841215e1c4a1c6cb5b10321e0c8d8808b115e404216fc6391bb641547568fbb1e32011c27694010d4e1cf485790cd248e10cc14f84c4823b121c240848d0c7218c40f2838d267e08f408e85fb085603dc02f8525049202f41c784df0522433c1f580d105be1c249bd84cb16b6032440c87830cf6463c04587d7126a2c02265d37b099632445b7ca6b055a2e7c5b74c918f9a185415944cb9c9a3c2c7738f05008a132a1c6c48d0c7218c431684810bf6079402f824911164b8411e8c9127fe0e3419b833525562c648b28da699230924970829d074a10c4689838c83cb07941a4438d84920fac1c640ed837e0b8c07682a2967b164c2fd48c98cb6082c12f865f0cb24d123d6c4cd106602c237ac637195d07063458c90836f06dc0e091cc8cb7008400a820b0dcd16b64c282850cb61cda2b7c6f516a60ad21f8c43505d5090e13a8b3c816715cc686853d0076090c1f893150ade122c0594517873e03ea0c4c5d1195d014e0c480531db503ae749851701d64ffc80287ad1e0200e4862901d1192406c2d68ff491930f0c6f790128f5b406c7498ff501d64ffc80285171f52010c44483c9213240722d6c8891f51145e28b85ad0d160d240d280eb1ff608ec46482e119a23f4c6b7821b1e0116b60758ff50a2e3a4c88d93ff200a0914123901b1f5222242018099203a01e41e18f010b5a404a28bd01b0a2e08fc7fa80eb1d264ffc80283a109aa00bc28b822d047a3ea402284eb11124a9487e86e5215e1ab43d0805d228605042ef87d5013214c480e451781d64ffc8028ff51d2600bc80d8fa900860e8402284eb049a02f402f805b0d4e1abc85787a922b2450c14f92e681d7406c7fa8e930a2e40740758f0100f23ea444490051bce406c7fa8e930a2e40740758f0100f20a5c2fd8151212503ae06887ad012a37cc14e8319049a3d947fa8b7f1d2600b40a18fa9008a08b487b901b254a0ffc372838f01d51eb66f98f6504ea02540b78ff51d263ea4021802d0286011412b838f0f5937ce08d915d1fa60a5c28b901d043a3fea28bc5171e0237cc14e934d0a2e03447804df38a2e3c045b8cb712619145e28b8fd30436) (ReplayFast.packedGroup 6 0x118c0a48dc8916313646da43af87860eba16dc47b17b901c610982db00e2130426381311b6522be9a48b510a6a2daa44bc0ed243d222e0688d1891131fec8e88cd690e721cc1ce8d1090e721cc1cc83971d6d21ce7599068821b0f9c0864869a0a21ffa422c845054521760eb90ec90830804111483786024f32415c52f231d1e1e8228f731fe63a843c39040893b392472d8e471cae392c24e8e4c8fcb3bdc76a8f0b0f0e3c3a37ac86912590b560ab82d482cf03e4059401f803e059a029c01f00a506de00f81b68363007c0d8416d803e05b2309c01f0c25042e00f810a8a33007c28c40ef803e03ba331c01f1cd1197600f8cbe8b03007c2c04389803e0e2232ac01f1181002e00f800a870f007c1c345bf803e16fa289c01f0a2501c600f807084e7007c139450f803e143a327c01f10550a8e00f82a2837f007c0df4629852e0d22048c085151900262e8868903c6024400445ef839e070c54c45e5847626622ddc23b1585162623f8bdc8b0f07140e389e100be24f2266c5ab0b76133215bc9af056e270223ccb1d159911260f18830886b078c0044339916a35ca19bc5e71fc50cd69b88ac085d700eca0b40b39cc202cc7c08f7f09a20cd47bb82571ece0e947bc85f105d610d420e8f7c866b398419a8f7f01663e0419b8ed707920ce219bc0b31f020cdc7bf8f490bca3d9a19bc87f0c9d0cd61d08f7e8167398419b8ed701660cd219bcf7f066e3ddc26f807d0e3e11e419ccf6711123d2219bc02b1efe4ffc0208f670ae64ff429e83a50b7a05247bc92b701c90cd62b98f7f1eee44a4072853d0c3e21d2199c7e51fda086c7a242198c021c943de852f0c5107965028a091306238c6e68a0c835313ac0d4405b8bd2039200fc01f04ae016a0dec4e50dc106e61d188168367341c9388d81131106ae2c389c3142d007e02d804103563314955929105ce4af433183a50372112419a83390666007c97f83f304b222ec07986a30112483c35a86b70dda1ca41118203175e46ac5df401f80b626a400f81ab09ca01040fc828b198a4ce494892bd0cc60e940dc8449049203441fa80f3143e08642988e351b86350c24e8e40803f007c02d41ab80b606ac00fc4dd0ae614f469d804103f216f400f41ab80b6198c32a85fd257a0e941c7842900b6139402081f90cc606e4224865d066a19540d581b3066e0ce419992ab0c7616242f7888722ca36bc9328489090610e40de8b8920220d34174830103c917be4d48ddb195a378440b8d248b1310ac02d45298bde4d3c4f1421999c201e46d0405b80b6086466044cb879228a2129c4d524b1086602d82190086329c97f805f10ba324c12989a905320a2c666849d1941094e19a83370cc60ccc58c86f50645016e10c825313520cdc199802f008a010c97f80bd00be14a403e858909aa0e8441b805b1c7e177c35386af215e1cec8ac84cb163248047e044cb8516132a2c4d2ff00be02f44d48dbf0b12217469e805710821abc6ce873b1bf6261471d485d866e0ccc14b933d25ba2c62420c9a905420cdc0a18277112e269c14c8e3a8a53086402192ff04a614a442080d11a05210602f80bd13520114017833706660e8441b805b0bbe1a9c35790af0e7645642658b192615132e4d48299052e21042658dc6908319842f48d1e8b1301f484c8ffc85bf2c6402f919a8433086495682df195a327410d8d6d19190b7e129821900864bfc05e92ad069626a40f6802f008a16246df8d711b4e0e846f6821b040a016c2948ce50d4e364c16f92ef0d2516261298219255a010c97f80bd00be26a40228d971bb6361410d85291a060b7c2c44837808a00bc26a84eb074220da2c4c9a9066a0cdc6ed8d851a7a36740a182a105a626ea10cc88b00864bfc05e8253135208642948589198e21040178045074221722c4c4d513520cd419c851b191a32b494e821d1939086626a89a90432088428d8cac84330cd419c8ddf10e6162410c8e1e911738d46ed804325fe03441108d0290e726a466388891b8521064d48d091b41205e02288410bce205a420c3a309dd205e8a786a88fcb08741108ef48fa3198439d86c723c51f162388fe48f570e84693478781b64b1216ec0dd05b9013e027883c8e97137c38fc51526350e6e1cd804718c9193e21c8f7a8b171ce429881fa8a37011401783a1116214c471f41b183622d2a274c20126650b6e28d82da882302245b4887284ff0924389853c84bb13a41cb850082bb10a405380ed04fe0574215825c82bb03b40ae84091d7905760ae80ed0812107483f427f881242020aec76d01da0ea40ae80790812162c82a425d88123e3a0aec0e1005609fc0a281370fa2097435f87670e96087c0ae40a7883a3cec208842b08523b7c7a18efd09ae395c01680a70bd63c2a208c41108523d0c310864e8823095c20890a88c9f3c642c5c28b27fd104620e8f3b085610a476f8f4301ba135c2bc843508221d9c3df85a1050a3c2a2a0c06d218514de20e905c882f036c2bd8ddc81db03b420b83c3078e3c94838904d0a6e2dfc10e8fe88a6f0f0c1e380d11e49053e14b9130826f037414392c31b2103b620b83c70b1610a4076842b083a095c1c783a51cce3b147668ebd01ba10d450c87bf1b2241c475640ed8856105c1e3858b007610a438f8d3d0a6e095c20e83a51f323e3c21a814f1ec6)) (q (ReplayFast.packedGroup 6 0xdc39a8495050e0d7469f8e29005a051412182dc86bb00dc39a83a309660e940de4287997a1cd4a0987670f7e1cd42bc80371986090c995425d880a0e8c259418f8932125ca024051885600de24a849709260d7401b80511a56063c02f8cb3028a097451284151439097602f8499092a0fbc23d8a10831f063c04a825c80cf01bc036898480a3108401bc735050e0d746fe84d704ba37c4a0987670f7e12bc69580371b9e18842d0827500a24d3201bc25d06ba12bc69580370e6a37c4a09876b0e9a15046bc806719a637aa257c73506ba37c4a0987670f7e0a1c6fe84d7095e2d942f58dac895f0d7439a82851b59063e143835d1bfa09740c78dcf043a35e412e83af81a22dfa1aec25d0e6a0d741d78037031610848cf8cb91c2a00bc38f43af875e0ec6017803519290ebe39a84970926225425785390e6e1de423085eb075e0ec469043af875e3252257c39f19850ebe39a84970926198439b877908c217ac654435d8e6a0a1c1ae802f073e0ec41d7941528310d7639a828719920f0c1ae8cc284bb00fc39a8cf304ba335401a88951a090ec624b84931a6205141cf9352875f0ebc3a4923c84bb00fc39a8421137633fa01fc735007e133c01983c9282209741ae8e2884bb133c39a803f09ae0f241d8825d095e16642108d328b3312542388599180a0f6c21083911a5d12be39a803f099e1d041e485990f8211ec25747c1892a124c62083ed13251d061e4849509261d042388c47090e31023a0c03309ae0f247a583b10e6e1ebc3e087410b391f061428db68e8317ac6db44cf899e097412b44cf899e1cd412e8deb0f8237c4a0987690e7e1d0427d83db1bca10246ad474188f600fc2678deb1fca1d023e0c4cf1bd600fc3e28740899f1cd401f83c70932389c3a7825d04ae1a6ca098df10b320f1c24a84af090e11ec1f68993188d12be24a8497092650a461e44098932125c499403f850e3324143803f1c1e1cd424c849709260e6402383710e861de423085e71c6d00fe14387c11bfa10247108cc9050e1f046fe825d050e00fc1d18e36807f019414387350932125424b8493007e133c71b85e708c21dd43bc8eed0f4a12bc1db403f850e00fc20e8e2e807f0a1ca07803f1a891f0614387350066225471b471f873e5052259c499092e12cc3a1871f127e382a38fc4970926179c6a98461281a3822259c49709261a6c3bc941308c2179c714425d89660e3c14387350e3e37f41d28e0f1c6e354c26985e70e7a1e8412e471f89660e3c39a8499092e1c7c3e08df71c16330c02383710e861a6ca09841d1c511f061d28df68e3f1c7c1d287350966179c1c78499092e124c23087751dda389c6f58d570e83087c6bc471f8e6a12cc2f3838f092e124c38f8de508c21dd43b39413083a382238fc5e7071e125c249889889671cd4019889509660a1c38f83c91c6d1c7e24b84930b320fac1f483e7118a105461e45998932125424b9423185d12ce1c787350066505444a8e28850f1cd445a8287096615cc1c78ce7092e124c26f90cf0a7633742f5851508c233e43ba8eed00cd12ce14384b309ba145426f853a89bb1264249824907d20fcc619808912c112ce2b987350966228426d8287071e208c4d344b389ba0a1c1c788b50e6a0e94259871f135112ce1d284dd071e126424a849709261d0467b8e0b00ca179c23087750eee3bb43e08067076e35f425993210c3e16623a0c499092e1d046a9893f86e2011c66147418e861d043bc874d00ce4c8c49f8d869353125c2498e191c0e179c44cc8991aa526166bc80671bd5228645a8cf3050e1cd424c8df70bce22841f38d290bf62a9c0458c369143124c45085fb12e2022462548a1850e1264249824907d614f453088a118c10d7624b84930bce0e74230935106b90a1e26f89a9050e095c45a8735138610844c28df128261dac3a68067135e35e24c2c735116a095c14389a9138610844c289c119fd270e695898519a9270639a88b51377504c34d87371a62323a4d4c2570e9622d439a8cf91bd600cc44a8e18934f42648678dd3043635fa143c2570e9622d439a89a7050e00c44d48deb112b125c249889493531cd445a874b04ae0a1c4d3893f135126be2b9931c9353134c1d890b71af2086c6e74287934e33cc01a84d3050e1cdc95042878ae61ebc29e861f213233b414385e70b39269e6828e191bee261626d83b1878a42ec1d84935a182354a44ac39d112a14e245ac0d10ae601f42928d0d0a7a192424a819903421904249848b090a31dc879896c8e6b1cd472188b5126a343c445c573111524d649a8e230e6a1d2c721493f8ae6433a49ac8b5126a095c7014935999e0f141d88eed0e6207ec71e48b58e6a390c2498573036a343c45a83e707d614f4462848511f61cd47218573116a0fac29e84df0e3e388c0da8d0f078a380c5c88ad2918b192424a8199034219042498c4112da204c63b48b58e6a390c0da8d0f0ae6126424a88b516b2122c4628c3101162a8a462c7351c8615cc0da8d0f116a11f45ac48b5893212542498c5b186614f4045848515491cd645a87351c4610e46878d57043e363a39ac8c5126a380c26c882307860ebc687874d0e6a36c4068934d01c924d670688b4918b38f41d18cce916b384c45a83971c79230601988b0916b333c24c8497008e0dc43a187790926) (ReplayFast.packedGroup 6 0x42e0009286820b000436b40e18002068a041c0010d4101ae00086d280d30004325405180021e7a01fc0010f3500de0008798806b087c7fc400590a6067468b4001806e00140008035007e125c2498051073e051423187790e6e0d8c26c81b51c6d01466618037800a00dc0a28147195100de0028001006a125c249839d26a606ea000c005000200fc01b80511bca1384370838f196e108c259405180a232cc0288df700a20e8c01b8005281e107c6f84051807e01a401b4005800200fc01b800500a234ac697806989c2019e1d286e080a3001401f8051030a019c085805f0129019e01f8185006e038401f818500be4772028c00500a200fc041806700d20604005810480d30014041805f007e4774033c03f006e01a403587550d2a109c21480671be214e46cc4083807e020c0c5810b806e0a6c0ee4083806e020c070c42f006e109c0858df104ea0a546cc8dad01c215f416e876f0e0e096c1508d5a821732d401f408380a2042c01f4051800212bc01b4005800a107c01b400586ba34e41d88c95073e00140a48d20800b125c2498463092a125c3ba87790ece1cdc20684ad06c500061b58001000a0144439818f0e7a1cc40418cbd0f8638a2041c47500a20ec4002836b10e6063c39e873106c6135469f8243198501460028037000237c46598427048634aa002c037000210bc21180828003000400287690e7e10246ad80050ed21cfc01f803709c21b841c7818e800b126424a8497280e103c206800d09620ddc3a18779000a0e5c1ae8d3e800b125c249846106ba34fc2f88d208003126424a849707220004207840d000a0972000c499092e1da434d873f0e6e0dbc1b884ab000100fe086803f03420a1c02880330932125424b83910332103c206825d801a12b497683708333014401f81a107220a1c0198499092e1da434d873f0e6e4cc41b7410d807e068401b841f06ba020e69c8243197900fe01b8199007e12a420f84a706ba01441ad828709320f6c23b837500160e1c1c4810d07e644a40418d39197a38bc0a283c91401020e01b803f03320f6c1ba84a7095211dc005838907e644a41ae8051050e09746a283c908f6020a12ec037007e06641ed8375094e12a423b800b07120fcc894838f00a20a1c1af940f079233220d0c037083e0d741438051006634bc704825d1c15066601f847b050e014404183c50792388401f80370c6a2d6424483810b85020e01f8051050e192424c8495033206843208c3109120fb41f383ef0b86310c4aa839d073e462201fc03f05ee0b5201fc495092600fc0418ab30932316c14383eb09ba310217bc083007e1cbc01b42d5892a124c24c80830be6316a041c03f050e126424984471866020c1f588fa8107124c2238497187a020c01f8287006e164c32486450c82301c238841f0c2e1d6c5db8b8d0902313417b86270fa61f6c38d87b505aa09445a785b918964ea42a08c4888e3124c22384991866125c61e803f050e11c41ed94310ac6100c02f8c6c8ac7124c2a0c24911f5111e041808b050d0e061ce8e18810700fc01b8499092e124c5558aa50a82240c02f83eb13122a2c20f845f156e16d4a18844707020f6c0414541850e124c01f8089153100fe2cc8037007e18d42a08037007e18d429280510b26192432284950c82124c2418c41183a31ec31187db0f6a1c7c63b839d0ac51c7e2498495050e0924044896c807f166401f84830be51c062ba82a28be7014414384950926310460e83c5079238841ed83911c1d00fe1ae8051050e125424984831882507c1e48d451c1e1234a0f8493092a125c633838f006e164c322864118f6107c3ad9431202e188c01f8b9918f217cc512459989321254249848318b515061f4853c8a7342e416e44dd810e25b2028c05109ba32cc1d18df689bb00dc028853909ba0fa48948dfd050e01441ae85390b321c0438f84dd07d2150424a84930906123463d852d18ed150624a84930906310226ec71f050e14e42a084dd080115061ae805109261c7c24c8d2b00be1504509471f850e0d7402885390b321c0424c849507ce0fcc2458b591bfa11fc62e8c310a5a317a380cd2b0932125438083e707ea1c7c23d8c308e3f1264045808912011c0624c849509261c0462d84151be2503c6594701806e164c32281990342190424983eb06f2379438f8957153205cc6e78637189a189c12187008e3f0fac24984408b3314e414384970926166438f8aab14c20fac61e808712c91c7e24c849707ea0f9c5508c2f010e257a2ccc53900a2126424a84970b320f9c23f8c548b33125424b849318ce298424283e9187a31bc29e942518d514e61438499092a125c2498539182a305c60783ef18062524043847f150d14e629c82870b32170e24c849508f62a246088c0507de021c4a5459986ba01446958495092e124c60e84151be2501c3b4877708c615060a38dac8a731254249848909063072267c29927fd12cea078e08895f10bc6f2418f9aa6063c6614475884e00da143c28719aa0d76216803685bb15f4070930883770e740dd428780a233cc01a8037083e341467f825d873a13548bc940680a310a401b403f926a170a01bc03f00a200dc12e841d19fd097601b8257007e014468280370e6a0e9412e8c8e80a300dc20e80508487125c2498145073211d40c7405180a2))) (q (q (ReplayFast.packedGroup 6 0x4649ff438d807a0542118c5490142427c8fa8230800f05242f582a1059a1c4438b91050d5a001c07d403f8ec600fa1c5c73b0d5e145a138c6970f8504760118573090e100a057c0210cb609c204cc159010a0412011c6350bf6121c1c6851504921c4c31885130a22131c260805f012a123431c811d0c5a18d404c85db09f6008c05786df07162ea400e82af01a64d0c2398662871b137c124853a813308f402f937b0492149423140958ae612cc31c86350bf6123404c83d5070a02545d68f03151e0bfc1c68bd487ab026424686350bf612cc31c805f023a121c24084c506724ef40d9877f07a9026631a85fb0ae618e4389809889c32d5c3fe8b6289bb29ec12044b3890e15cc1c784030c72047402f84b3071e0ce49de848d03660bfc0458d0d1e0512ce31a85fa89633b641d3428185060a0407244af8ae60dc2256c10d0d2512ae11588550de112666298c45189e30dc4ad93ad1252335a03bc4890481007e1ba807727aa0f7c00f4497883e1d6a0f2c2410b06079424b8b5516a22d346e6891e892f03e41828497188e30e44ae81590931125e24b81590f6e19bc4ac8c350933028c43344979886255461880851125125633c8673190d124e5198c2900aa25d223ac1471d0d102e0248399081613ba10ac22d042911c6177881901922e945ad446385de03248078b5a870f0e1c1d3437184fe44a42fd837088c3121c5ac443d806200b472743718a7a44a4569423384660dc2217cb5305611036150814301b603fc35f90af220a33ac9234409946e268c6c689da8723179c076913a808f086c12b838f074a410c7519037008e13bc353873d286a107481f438188520392153c5732132095c21485fb04fe026210dcf7104363da420e825708520e941c080e484370e4476a82a71ee6102486790991eaa086c7b34409854e15cc7b94391854e3dcc2b982a71ee62dc4068888b225217ec04c42a7854e3b541c8806d1eaa0344986821d1ecd0e46153843d1da90a9e72f8f71079200cc26c834b1a3a0e840fd87310e7642bc3578391018202fc7a381ed09d61eac0229159254a148402e81230b8e08b42048201096a44647b686f70df6019438680e10d26037c153440980fa42321d8c6fd00a100ee01d90ca8723440c7a343819cbe3dac2f384d307e23dba1bbc67f0b1908ce9ca82c904650dc69d38bae85d30c0417482c9178d0dbe9ff8042868b46c40d142ef85de4c1c6a6434182ae080c43842bf8a5e09042c389e106162d1c32191d8848309041b78a95057e113c54c42bf84820dbc54a82bf07e6114c54242bf857e0dc453a82410cf20d044c1805f11fe07441a287290f6a1c943de8a9b090e359c54f8a510b2e41221a0c24106de2a542298a8508f6121c1f98a97153e2a6c300834086e309041b78a950bbe10341b842bf84820dbc54a82bf06e3115c4c142bf857e0dc453a42bf84820b244c18377057e2a621bbc36f152a113c120436f84820dbc54283810482352c4c1836f08be2a121b8c2410bbe10321b7c24106de2a641b8837708ba260a1b8c2410bbe0dc4206898286e309041b7845d15310dbe24383b1153d09062048a7506e2260c1b78a9b04820e4452e82bd06aa1cac3c884a30bde4442204ca9d0d160dc44c1824108a217fc54a43918482128c1b889830bde0dbc54d8a9d08a2116c54a8a851a361d6c5b693d31ebe0dac2028a9715262a7c3008547241a4e6c3a3878886e325f454e436f953a090434385ff152a11444be898284832a7454c836f049223fc1f98a8507da2a4c1b8898300aa072c3f586b30eba028c2438a9f072229d41208a4106da10221c8c371130619cc1c84409917a2a521b7ca99153a2a6c1b88983081229d45dc8a5d057a201454f853d18fe0bec73d836f028a14bc7504391a4ee0af45dc8a5c86e31a241c88a7506e211841f983ed221a2a1432b85fb0a1e10a4439404d80be0ffc22581510bf645c4217804d074d118654d805f11fe0e4453a81d1090e2a7c223c52f081f0ef4180864327990e4602f88ff253e091c11d82e7153629041c88a9f062211f45328815152d1036207840d1531103e54e81e121da113c54a440d848e2a6c204c391090e2a7a15fc2bf25ca29721dec52f16b90d060e682c90a5e0d021d8c3b107e62a6a1d8c3e715260e4453a83771306151c29781cd106d0e4688d823b1482152466d87b30f7a14bc173866f248211ec54b438188b22a621bbca7506ee2a741b8cb6106e2506c213815086ef29d41bb82bf27ae29721bbc6790bbe017c47f81d1068a1cac3b1838106d60de41bb8a9319ae2a6a1c0d0171ba205421bbca9d0cf2017c47f81d1068a1cac3b1836b06f22a4c8f7889086e32a6c1b88a9907021e54396805f11fe202c1b583771526173c33e833b27be0ef41c886810c2221149f5439183a2083c54f438180be23fc8c28a9886ef074433e80a30a8e34521b8c1e316c21084941436f86523d9a1b1c36b0d310d7e0b085fa86bb123468642f785ee0e7c1ce8eca85ef41d41d18eb885bb0e3c12b804285ab1f9424e4295852a117c31942959416114c50142878c5e23bc22a896884bb197c8e5425b931a25fc162897a8487017c6cd41a3a7823e1c228845d17d500060008614834300045be4199800213c20c7c00110b5062e0008f88830b0004864418180023802086c0010d79) (ReplayFast.packedGroup 6 0x10ac1d2843f05ce0a2c18a8097096a04849eb8092824308cc1f189810722011a04bc42b0d06095c1f4806318fe01bc12480970856095c63f8275074a10fc1458315024208ce11982d48243260404a409787d201bc124881b27ae15bc2d182e701271a8c45d81a3068a02242088c8b13ad01bea0e848d036a092401c809300de38441b7835f283a048403e85710aea010c1ad84e500ce018c89f8d67047e27741398341012e08cc5a993d7085e184c14988bb04b20d345c4913b141e14d44fb434d898e12943c5878f0eae1adc1e89275241e14d4581434186260a2c217823284e7010c12b838f06de018c1248039012601bca0e816f04ea4d342ae821b04e64f8c14580470f0e135c1c880ed0a061e9c3d286c50f5e03f4945834084e70dbc02182490072024c2b884e500ce277411f8d670aea44fc031806f1c224c541af941d02424d341a68273012f15dc04b427384e613be214829c869b2d4c9eb888d0c261a8c45d81a3069a02842089227178108ce1778b5b046624b480381aa898f19fc79b400d84f2003209dc13b221106de02f81b684fb0a0413e406d802a01b224ac67d09290a3e31b828e8387070c2c344c1852e0a64072434d89460d32151c4f5054512b619d86668937156c44d446788ce0c44042893688f302144ac852f12b911d6044808b11e6241447c89090a5a19bc2b24467810a256c2cb895c88c3021448f43e38112022c48343db9f2a4f321dcc49b2486067436a878a87134abc8788856857f05648ce42898712283414489e106020a244f082bf2362281a144c5e5057e281c1c48a0d0512282412288e3070f14bc2a492d886570c2c0e4852f1056190c7e842bf8912090415f89f1071228341448a0907ea0f9c47187ef14010afe1c48a0d051228241958489057d0cae19588e3051228241c48a0d0cde122412085830a5e021490a85e486570e1c03b83b906560cec1448a0907de28042a38389141a19bc2c38d4f23461c8c27c8a0b0d1211ec5028601098e00dc2c985c10be90ee61c4830114190e262438a07051228241c489e10cfa12341208d5910d61caa1cbc41f062d0e2612288e3072e0e245034397851245f4120824511c6282488d83110476274c5ba89988713074c1448a09100a282c33a823b245226621c3c24513c10da618291e48513091c1b48387051231fc4418206870f0da450389e121be1cac3c889e106d2281c33f824911c60744252437d8b9e506c343870f103e16bc2a682a286d30da412488e3014627841be8a0b0cf2214c03b437d9722010a1b4c3ed14010cf62a481cd06aa18ac395839710190bae0a2821a80c70bac9ff9147070e091c7068b9101e60acc03182e705fe090408d8f851f85018e12b8e0d228e0e1c5c88369047e091c1f480f305d6346c3c1806304020acc6c48249067a1c8c87a87cd11010bae12482eb00820e1c12b8e0d0ae23844272914717220da4079930f06fa35ec32b8b20870f0fcc12b43698ae6443c25784290ae6100c02f85fb067101b6010806d0dcd002e1ed84fb08ee0dd425484a700160e221a8cfff146e0b144dc4341828a11d215bd1731ffe26d41628a32854b07440e589ea822f45ac2ea8ce2815702ac5c08b3b05762fea055c117015508be1f18872840f2b3423c82b6840b26341618a8083f718741c341f18972130485f41a1a5a615442aa85a6821b43d438d834081bf0ee45f683ba81ab0ffc2308400812b018c040c573012a14f2031c4bf00c6020478293ff099e09d4145829705a902060318e4d0102018c78684d906963bcc28581ef005e0e8406a908f267a119c8c084eb008a146c0fd8271040e4a9477b82050af60a9436e91010d4e037c0d0805c81ab02041d0802f00c63c3426c834b1de607bc25f810d01aa119c6628017230201140f88ef701b609c495282050d261cc41174271874200bc26c86e5215e1ce4117c7a106c214c4a2041fb874213648ac86a50b161b920f8c63726de425c2ef829f035103560318081074204347798f0d0cc21cc406a8ef706a24602086c4bf04ea0a6414584670fa23bda040cf0b00c712fc0318467099e0a64662933d1baa005c014821b230242ac6e080811fb2087c8204081869601141d0810d215e456414f90970102087ca1d80db1fe5043635384ee81030e8402281ed06963f6c7e6851b1162036c040919480c712fc2c980631baa4ffc272804104ea0a2c14b918106d2086c1c78787043e39f440b8fd880c707c40fd8ea12082018c8478c59053e09c48c0406383f63f6c03181ef06b645a48208ea100660d2c33087310e761ccc85786af0f464604715804522b21aa411786932802030408641fb83e20f2410f8e7d1fb207ec39890af040e086c1e481fb0e661e8c39890af0742136c019834b230207b428d804522b21aa40608081017e12b2103cc59053e45648c041f189b600cc1a582070792087c73e8fcd03e215ec7ec81fb0e62460427587ab0a561b72103cff30af63f6c0f78ea109b600cc1ad834b208245a48c08e2b008a13ac10386db0dba1abc277c731280202241b04351a15e13ac8ac8351053e434c78444c78ce6479c98f44b3889a0e8c44b44738af20f02231c4631c9e02cc7818f1909a600b42938ee888c73c6413a8f0305223be472783a3000e3ba2006d105215e0a844fa800d03fd0e2e1c58d3087ab)) (q (ReplayFast.packedGroup 6 0xeec1ee83df037e006c01082a28223017c1448249062a044461f8be3189e30dc0e6867d068647441b643158592114c5ed430984922af417f8bfc85d3109410d42e18aea1a420c8cb390322315c56242cd94fa03e459c42cb81a612a4201400b871e40b4005839484b70dc420142059196096c1638204857b03cc2988a1e84fb14b46b44247896e3d741234279860246c2139c0d124c109be30c82e084a723c44b9845d12ed091e85f8b18846710a42f38ea2845f0224114411d8c220c5408e88ce83ff18f4321856a83f713ac12941e984c2184448b41678612059a0f2c6810fe505ce0b983331e39077e891865c8377078441f4175880618243804173866633c20b6cd8d13ad001e2b9800682bb19f40e880851ab20bfc429872b033a1b3c0ba80f702a1053e6ac87250dda0bfc8c9412191a6234208bcc2905922f4a088caf708a62bf2085c023062d03fe02f824919f903f602f824908e21e0a07dd2fb09cd03be2e7868b0bf903962e7933a81b313745848460817709f43fa40739fde28ca00fc10b0f61007688d824703d244948388245003a0544243838d198a122499c842b106212e487691230036266c32e8873070a18347938e591e1a3d141c58eee803b09140f4868f223641c4892823b003e06340a7933d267218a42158021003a03bc2fd84bb090e11ec05d822f00e60f9c66f80c1889a4984137814913f9007e122911b20e24494123801f04ae030406b8487091218341c28eef1e4e396478688b31e81035e439800b0965030624384892236007c12b824520e2449412382891916090423c8385193245a200fc23b048a446c8389125048e0b9c00f84cf27fe0e9420e8487091209d4186828b01820a241208c8b08f232643c340c18bf60304072804701ae11d42f883e281af396c79f8ef108163cc2060c5fb01ae322c16a85eb0181035e1f185e708e9007e06b83a707ce0e3c0f4868f048a446c8389125048e128c243847b0912007c06c8289089a30ec44b9261005a17c4232877b0ef21abc39b80fb0376209a06ccc8b113a079459e80d8803f007c06f40d9864e0b440f2824108ce118206bc3a706d60f9c11d824503d21a3c88d9071224a091c18c831b061a0a642fd847b086207ec202816d0a32035c44e8c8b0482126423c913a81af17ec144826f0183102451940a79a9e484485e4097a1b642743cb409391720dfc22f8bb08107080487b4035850609e47e780351df101be08b82b480af118c78e400780de1574123804306de07cc0498097000e015c041829705320a2c060838f03be035c26880a701b21a7c9638ed08183127463f8d67191617c41d189fc8107015c12b827503e601bc2ae838f18fe030472c8e491c9e1344a2087a10f4a44143d780ff1cb6020c07e40ffa28a108c72588a31ca903f67238e4f1cb6364420e8e5481830e3c0fa81f30182035c268842901fe1a9407e814305820af407280b30c422ffa07ec4d107fa00b407280b30bd2188407e40ff9de23ba476885e90c42050c07ecbb1136e28da06ccee51da6050c01683fc81af3b847778143005a011402e83fd0d4e134c8578f4503fe45143f640c1853649745a184d1014e020c05fcee90d3e3be2041c5e90c42020c5ff82e9057a22345d040a79de203ac15086a4810717a43108bb1022228da02bc06f014e3d02003c09701260dbc13a823f0086091c02b80830056001c7e380bf052e0a2c7cd840d203102fe015906104ae3f1c13a838f029203ec6b386ab06fe1b0c0b7811b01fa3e6a003c429010600ac13a842b017e0a2c06080d71e9e3d8c12b838f000d035e14580d700f2018a06bc1430056135c13a80630a6a105a060cfc901d6103407240bf844233a425a80ed00c5020e7658e7508523b342158e670062020c14587e11d21020e7338ead0eda1074762405780860dbc04b8057085209d42ae8083017e3b3c26880c101d617c415084eb09fa1e843d491050e320b345678ec9084a051c07240c19d9e0a2c1108eb0817f09d404184eb0aba17a426984fd0f4a1ebc03183c10b3a15e420e85351d8d020e73b8e7904ae0e940318e71001e10747394057812e0dbc021802b00ae020c05f82991f96134412b83a50a0e3f1205fc0bf018210ac1c040c181ee13ba05fc2931f9608847df4083812e0dbc0218083028603dc2f4824918fe0544031808911dd020e269809700ae00ac1b7804301060a5c12b83a50a0e3d32041c04308563d4411080b280af00ac04b805709a6149a02bc09706de09d404182990516130407582a100ad020e021836f03ea025c01581210aba020c12b8045071e326402e86af0f5217c4281408380860dbc0fa80970056048421480e50aba010c1b7827509a2020c36087a305ba5102041c143005603fc07e80dd02e6107482f4057828600ac8ac86e50dc61b14356871500ae3c8416682cb018202fc2f680ff01b203f406b808302e61c8c9ef412184ea0a6c92e80eb054245643718703159e1d7c2688526812f0dbc0218097085209d4037855d083a10ac0908e9f1d463a7473684eb0bce11ca090c21b006205140908fb11f663ebc7da84d1066d048610d80470372410481d840b02ba018a04bc04300de3c2c7738e4d08523c3c21581b90435024e1b7823f0086091c0fa81f304ae16f424683f31ace1a0c12b83e900c631fc13a806f0492) (ReplayFast.packedGroup 6 0x23602f808d0512017c122808d049227ac05e897f01be141205ec48d0015023604681cf048a0924936845d07d62fec5f18be70a624be2046c8050017002c12280410042017c04680bd018235d41228249019a0104010805f1b122cc429180cb24de120c5ee40cd848a2f92060c08d0016010406082c316aa023400582450082008402f82791ae90306005805f051102f6122804100be0084046800b1aea02f402082451b7502f6046800b048a0104010805f049235d406580cd17c1023600582450042017c124808d1b1202f43e680cb17ca2f8443c9132817b2f7c62687cd189205541ed408d811a002c1228522811b002c122804100420232054c4e11671023647b8b3106022d52005c0410492002c45782450042017c5d3808d16ce2dac11e900f159502360058041049222bc11e8041048a008402f8ba7049202f40468b3916762b042a4882a811b0c048d88190801709140118041006202340058535060e409c068827306520efc04a400b811a09140118031049202a406580d104e63c3404a800b01ce0fac5eb40a9811a008412480a90f9a320a054c2f9011a14c48dc872501a21bb404a820104490236010805f011a02a416182f9236228c2054c05f048a008412480cb17f22ff44f781cf231e09245fe8549018102361228021049202a4161808d17ea035c05482c304920914010808d17ea19bc1838535222e15a45f787b90d9e120c9498a7c811b02a416183070a6a091412481cf011a472493786431056120c5f840a9848a008402f8249015227a404689eb01a6037e2a4823d1329034e18391170906279a054c3070a6a0914010805f049246c451680a9222e4f34512848326f502a602f8549047a267a046c249048a032c01180410652245c0688f1b0116033453f407988ba26aa020c0a9048a0104010805f00f2080404693bd01fe06cc17f91bd0e4a1bb4804833880f3023403c823d01a20104010824501fa025203cc07910a202a4010805f27ae3062054c08d03e608f40688245006201e413f81f507d6010401083a7015203f464f93d7042215bc24080de8153034404a823d048a0fac13f80310042017c1248201096a09cc14480a9056629dc1aa408d996201e612280210082017c9bd808d00f209246418ab517ea083c39286ed004209241158c4880f30084020808d0bae01e402f937b01a62fe4156866f01ae15a48f687b281af152411e8ae481a700849e68c570c8608f41de8b10811b010403c808d019a1dfc020805f00424dec03c808d019a103c4c7845d18fe2afa066c249103a017c010937b094a463c3c586430a921ef4060880f047a28f2060c23d15d102361248041011a29fc5fe92430f162f84376822a811b09e418491b080830924246853d0082123403cc02100f10106020808d02363262020c48d048a03440ec8041019a0302020c48d01a2076402080cd8626058c9324041848a017c1248887236208f402089ea8183008402f8249145a28c44f489d7047a0b5c4cf408d811a034404a408d8d9205bc01880bd01a208f425a9261018240c48208f0d22d240e401984d5011a0d82060c23d01a207640608021063e01e663f80788183046c0d8407b982621645e54041932a27bc6c689ce806302f412b827f074a10a4018913b008241047509035208a134c1f8839b207a00b4174404184ae09fc2148031227617ec1f5802100be092412280d1019a034c11e80c1117e06ac0648b5b01fa0bbc2a3867b0ad21ee43d8876321ea04ec90e93570082057c1d4820100f6193a060c02100be09240798a1f03461a8c6808c5705ce0be418083ad0126123418b847126c24592018cb91004200c403cc2491152299c49c40318852095c06088bf17220e94010805f0c3e0914068823d083a1234215844301fa086c085804727fe09d414582d500620a241598241028a1dfc74f8233189500c6215821b0062135c03c808b11f903065c8802100be092415e4093883231d4836402187ea095c0848093004203441fa80d6812700841fa83ef01821a245c880928183091402f80c10f060a24010823d07de0474164819502220bfc18082410916314a0cac0c100be0fbc122878307ea36a208ecbe327ae0c52060c05f0512008411e80d1048a0fbc1248095040202a422f8afd186e0cf45f140a997c22bec61a8c4f039a408a049c8bd10e644bc2874021848a0fd4068823d00422bac1f78c010a9602a4049824918122f2402f860d091609046ac82ff0e4643d408693571766080404a91c7023a106a049c24918122f2402f8289039a35548cb93cd170e471c20d82e7111a21444c8402182120082011c249004614f2010c09300420fd4122805f177231fc5bc40218126129c1fa825701a2079c1f7805f24c211ec010409387ea095c12280d107de017c0498da30329024e1fa83ef053e095c06880c10126065693080e70129024e12483f504ae08f4068824507de017c45681a90752039c1ba8477032a017c12485f1090e12243068d95012641820d4c359037e0a8c44b40c187ea095c068805f0b2606a41d480c0835309241fa8257047a034412283ef00be06a44e588ad0bd606565ea8c2918262c046b1819483530fd412b859302a608f406883ef00be0ccc8f085e70352304c9ee8af2866705242f589fc854717c44fe41bf885a2272010c37508ee)))) (q (q (q (ReplayFast.packedGroup 6 0xa1e00582868707002c37a4381801614a21bac00b1e290dc60058d9a86df002c6eb4259801609620c3c00b030d0db6005892086c3002c4e44359801623ea1aac00b08dd0d4e005851c869b002c45d408f8016023a1a2c00b25710d060059256867b002c49643398016464219bc00b19f50cd600591488667002c89b424d801609320f5c00b03d50c5600588ec8627002c486430980162462177c00b12550ba6005891a85af002c48e42d580162492166c00b11b10af600588dc8563002c47942ad8016242a153c00b12250a8e005896284ff002c4724273801623c2124c00b12e109160058952847b002c470423380162532115c00b12c90896005892e8423002c4a4420d8016259a0ffc00b12dd07a6005894083cf002c4ad41d98016249a0e3c00b126106fe0058950836b002c48841b38016235a0d8c00b122906a6005891e832b002c47a4191801623aa0c4c00b11cd05e600588da82bf002c4774147801625da09dc00b11a904e60058906823b002c4ba41178016237a088c00b1285042e00583fe8213002c2004103801624f207fc00b12e503f6005896a81db002c4a240e18016248a06ac00b11d1030648b800c80cf0e0c41e40539b1a2efa021c27501f2014c10d4041861e42441fd400f865a0102006c00d1d4a003c1538eae801f0034752800f08560302007c00d1d4a016412b83a508521074007400d9d2a019c7278059008639fc10f8eaf09be1d2c754800d1d560354059925d267a3a247588e6f0bd20d4a06ac0671c9e0f142b98059001612443988eed25a20f4c06a400d80ce393c0218e7f043e3abc3a58ea9078a15cc74a80e10e62003489480b300b23ac42f485ad0c3e4c9a006c4df00b2109c92e8eb11d12003473740e180ce393c3a58ea9078a00cc02c84d51e95010e74a80671c9e00cc02c8e6f09d6010c2658eae80870d6c02190ce80cf0384005934d00ce03060a880c080cf10e4754805907863a94272841d00ce10a4007ceab1d4e003c75840e1836a3aba012c0070049037e1a59107118103060908288815313441ad938711821ccc3d180a91d2a104c73740a986b64e1c0a0815111821ccc3d183c909a20fdc0228fab253614bc99e88751f7d029e0e980c109122f42012c0250123002c20140258152307c2448a8d090e3024615802501222f4a012c1c7004a029c18183c723f502a623d80a9090230aa054c0a91846120c1dc8a8c81af04d441e40d189a200ac2934059a04a034402c904d01ae0f2478c843901d9035e02c904d20c2034406b8f19078a1d2c82c40d181be02cc0a381510511016612b8ead074a415406f81510166050c14480d11e32016429b40d181be02cc756814301a20a2206fc42d20c610ac8268ead204a0e2c7dd40d7836a4182068c1b5087203b4830407183c201c2067c08705d9024604880a98016253a048c15902de07149fd80910d9a1adc907823b15e1007e005893a802b0344996822d00be007c0fa81f3137e20cc42380151389007e06881350162007c03dc83d052204e200fc0d10162154c09a81f3015220f407986e7041a04e43588293062e007c06b407583ea0a4485f401f81a203f4446822d00ea037c11e93d7000e3ca400f80e113fa277c47089fb13a2033c0e888690c0617a44fc401f800e045c3038f2901a22234070852f0166050c00f807b21ee1ac4757401f803e1fdc4d8401f8a8e2f545e68ba3109e171400f40fd81a204d4116807501e720f4145813880eb034402f80af265a00540fa8832802b12a406880df1192005409a86e7229601b4058800701e60ac4148828b00ea298c8e38257219e1f2a079c1f51725037e8b58291086902be06887d5239645ac32f85d5015e11242b6405f81be017a073d1e514e50386173888d1b49037e25180d7847a001c201405f8946131400380d115e222b45708af300be243c06f93df0e52035c2f887b50eb621740ff8405082a28fc5648aee81bf04c486b8ae105fe28fa06bcaed15e503460688da281a7022492740d19ace0e4a060c1c503a229ca05ec28b26b902a60f98838811b332c493404182ae0382018c8791b55008e525833480430b344f4400b804602343e6800b091a008c046805f00620a24124802118920d5439586cf00822d3c17c800b048203e40bc84811881008e054808d0016091401180410042017c24680c1017a46c40c4889e817b0b9c0f488cc806302a401880bd0862008c01880d124c21f1404a40bd817a017c0208cb5004600c4930823d096a0252054c00b0b6202a41248021011a030402f82451b1212b4395876301a60fac01887cd18660e9c1b591ef047a2be2054c0c1011a02a43e68249018202340058023008200c40108b6319020be408a872b0d9e035c068809519ea09ca06bc021049201045b1805f145a4a4c55a40a98182034c1f5808d0042035c0548531240e040c11e8afe8153035c06080d307d6023412280410042017c124853105f22e9c05440d781821f3404640c1811a002c12280410042017c24684c3018246c2069c021011a002c011804100be0ce407f88a50a620be4069909b0c6e409a069c4971831030617f8204811b0914010805f011a27a402080bd059a09245fa802317be0ab429880c100420914046824917ea2f7c29880bd055a017c4f48041004632d472c80cd82923c32060c0d11dc1) (ReplayFast.packedGroup 6 0x884006403fa67a086c271836b1d2e32941478e8701b600fc6ab8e9a807f3bb401984d9069601942848e27076a037c0528605007e0f62031ce6d1d3e13ac39987a31d2e13641ce84fe80a339f410f8e4c809b10ac10d841d0852095c74e8ea3071e0e942fc8e98808f0134215841d0852086c023813703723eba026c00d1f5610ac214821b0372011a000c063090e00045ed804d17c601ac02883f300c50146031805100ed01ae2298bc880a34c9c0b78be5009a00040818d0d01960c2c0428f1b0652359c806404d809a01445e4806307e60932026c00117b601445e4806317722dec2e4812b065e040c11f8be100d62f6402680a30a8e0a240e5807917ca0b3c0659219031e0904300858880f3018c081848b08fa090404c8bdc80d70f9c031405180c6014400081e3071e1a2403581df091209045c881031a1a444a035c5cd0bf901460008bdb08aa0a22000c00100c61d6c20280cf0482040c23d848717ba2f940ac93ad0f0a1b449fd400180c61224031848700c611ec5ee805117c20fcc5e4813d15c60fb45ec854b0482070c08180a116f62f94035860117c6000435b8761018e0e648f7405180a2121c031405184820144093806b84822f740ac85cf00c61a24081813d15c602845bd927b00420bec0c5828916c2107c9f5405180c62f8c16d8b7b0b8e15741678be5027a2b8c2a4832f00c618040c2800100a213e435b806b010e2f22035c10301460cbc43d887d038605643f580c500d60604015807f025201e209ec0cf0482018c11f8be10206049c5ee84871b9a2f92093c47b00c5033e2448062810f0f9c5ec4063810e2f7c0318be3019e20949e740cf80c6049c5f140638bbe0acc716813321ae09045ef8677010e08fc57191bf0122021c1f48bd90f121d748f7836b00c60e9a043c091019e021c5718bdf17c219ec08181d3027a3cf4099885d048204241bc90170d32218c252840507522f743468788827b049c067cbdf17c219ec08181d3056604f4252900b0f2a0674067413d851205145ef93cf0b9e024493e8be1019604f41b584b0827b173c5ef867b0122096c081906717b20de499d83a7084a3e42093c10317be17ec90185b104820ee45f24091800e0242067c289010e2b8c0818bdf03a60acc9e7845b0b9e2f2406780a317b20de434c92671fca43da067c181027a2dea043c22d049901e6093835680430ba40678a4f00f20f4c0108b3b01462cc40eb808708f62ce433d90a4819f01e41e980210906075a03ccb3300f2033c1f383dd16620ba40448021167614c41b08b390c3e44440b2878b23761bb4173814d09d2089a067c021167620140bb80cf07de2014010847b02c905de1be802108f60fd203cc10f00f22cbc0bb845f135506b623d8fe482ef05dc59a8b2f021e352c69b4177821e114c5974079966605dc0878b3300f206b459a8379202e10840a841ad821e0f9c2278b3882ef0f9c59c40cf891206b2010c0cf02ee008459983e906f9008601082dd091a2cfa16ec2e901462cc40bb8b3905d2033c4d581cb01a500860bb8b3907560b7401043ab82ee2ce452780cf07c50df61f88b2e82ef033c4d583f3165e115459a88bd019e26ac1f98b2f08be043a067c37d019e0fb459940cf85d20df42448a4f02ee2cc406786b30efa11ec3f8437d82ee2cfc1748b39035a0ee45274177890e2ce41be8b2f07d605da1becb39100a35220bbc4a3035a293c17483e916622ccc04380a3214900865978481071e0ba45988a4f010e071459b802107d22ccc05183ab02ee0f2c515837d079e050426c917b08d61e043be87610f120f5c31f91be8043293c59b81590946096c1748b31010e2cec0eb867b23521f5c17381e5021e00841fe8397a1a204cc1bc839708890ff62278b348043008452743f5890e05960eb8b31166e2cec59f816515820ba46e68a4f011214b487b820107ea074c888878b0dda089a1fac489167105961748dcd149e02240b29203039626aa0ebcb3105d22cec59b8b331b8a1d743d881d71b722cfa0ebc2e9166e2cec5988b331b8a1d743c4918516721d9435d848b019e293a0d6c48d07ea01f40eb8b2f02262ce41b082e9167e48343c786b724ea2ccc1f48b3b019600c42c98b3906c248343c587570f121df41748483166e2cc40698535033a0f440d6916087eb2ce41b08d6b05ce123459f8483166e3c5c59841d796720e3c08981d7250620b21f8cb3908b626aa1f7ca4f16720ba46b08b3e87d719dc338810f07bb201459f437d93561174228810f06fa2cd2010c4a307d6008459d89ab07ba0b9c0f2845d021d0fae01083e301f2045c1dc89ee87c726ac1748b3f010a35849288b3b08b62ccc1f48b2e87bf190c56443dd87b61dfc8f282e887b70b5459c83c98cfa00120f2c5b1077607921e3d1552232069459542f1810a19ec1c9409785e2025a1e2cc971645033e0e280ce8607136c2d042198ce2429a053c1d1014d05a6181821881d303a40b4426384c642fa086c2f302190f065c98d8a8647123419143bf890e27ba1ded123022620021ddcbab04b50e6e4368bac84b715cc12d438b8716090404281e6872b302c04481be87271f5c0ce90a480b7016c10d400b80161102046c00b01190e46005884884b7002c12d42538016094a0bac00b02e9066e005819a8717002c1f140d9801603621c2c00b0925)) (q (ReplayFast.packedGroup 6 0x8220c1c1b9021a008418091ba821b14bc0dc810d00420754207410d8372001c1958195021a0b3494f836d036e060c6b541b794ae06dc32a410d837214bc0a081cf08ba0d4c018810f0b261a2c9f540df85e64792003c1b905ce037c003832b021a4794177410d821a06a41228311021a0c2400380df071206e2086c1b901be0b9c8f2800781be06e4122823b05b60764050816f000e07241dc920f02ca1acc188810d05f5037e15481d903720914191917d02ca0b9c18782fb0c0621bc06f42a9848a0ab4154819522fa0bba154c2ad037219ec16a8245055245f411d922915950aa612282ad14b20c4452682d501b247dc15442ad85ce06e48dd8245032a0c3c15642d5848a06e40e981d9032a45f418782ef055b0e7411d82ac855308ec51c424585ce06e48d8802083730aa45b38245037212341ed8a5285530aa412282d5004207440dc867d10d20c04297820f279a1c9432187bd0c4a164c2f485fb021d09161e18245075a2d9c0dc82d50a9202843e78d8d24321ec45938a5321ea326c0b191190c9a2caa122c1b9075a2d9c297866f05aa0f1c593830f14a609140e2921507850f1e0dc83ad16ce36341e143ad875a0f0e11d8ac4875b0b548be8a53038a091419d81b9241e47dc3598b270ba643d430883c685530aa41d643b58a5e0c0481342a9876a26cc154823b1cf60b5456280a1076a26cc0e581b90786031435990f522420f2688c820101290f0e08781b90786008412d933d048a45f45b3852f22750f0e1da89b306760aa21dac3b50042044c52981b9029e2d3a1dac11314a608ec0dc82d5158a15240508b7524322c9c1fc8b66875b086c0198151028a26ca154c3c3071e00840a081b905aa093411683b5163e227c3fd87270e1a0f2408783ad0552115c1eb874511110f5e116838f0372096c5ab83790b4a2d3c298903487930b540dc87fb0e4a1ef42fd880520a50ed61da93d7079205041d681450bf60f2e99e821a879305241da43c3804206e416a81cb168a117c0878805088e2d9a1dac02103720b540e581410066130c1da86b70e5246dc17381e50ffe2d9a1dac2d5018602245a7400f838a003a1d5c01d04990e766c68308820f006c0834045a54a01142cf439985fe09021c8c48117fe044423d8bf709060ee45404327935a27349d2430d958a267c15c8ad08593040c042811c84db097c042826c81970dd416480ca84db263c297818a84bf09cc2978314848b09b416a419981922d6c40c91e5067900260128245011a309c2448a9100120f245eb401b8026006c421404d845a0932004c245011a309c11d8af5014200942a48489152202140e2839d048a0234613804d13fe122454881c5001222f45c58c1b02560eac0cc404d811a309c0a08399009a097c88d830d169232ac1638bb91859097e026839902822f5c7948a5b05862d2412f9162809b0e640a0808d184e01345eb8f2914b60b0c2e8927b169101361c8808d184e446c193823b009a2bd21d5c15908f630821cec607102630321ccc08d184e09141cc911b077641c4606835720b50e66122802517ae1fec39586b9181a4c9c1ab80891e1a030c0a2912104350e460468489184d01360468c27048a028488d830d06320132046c4a30121001e003808c8597001c1654385800e0e42039c00700e50a9600382a4856f001c15b40ab800e02aa1bec00709290dd6003893886e7001c1c24243800e090a1b8c007115d0dbe003837486cb001c1b84361800e0dba056c007015902de00380b68197001c0654359800e2082064c00701910d5e003860c8697001c34e4335800e287a0aac00702a90cb60038334849b001c1264315800e0c52191c00714a90bee0038b2885d3001c4ec42dd800e2f0a16dc007158d0b3e00389a08567001c631428f800e2852146c007146508fe0038ab4841b001c51641ff800e2c1a0fdc007041907b600381fe83d3001c0f441d9800e07620efc00714fd075e00389b48387001c5fd41b9800e2d8a0c5c007131506160038b12823b001c08e4181800e2e3a0bbc00715b505960038b6a829b001c638413d800e2ef209bc007161904a60038a46824f001c5134125800e31f2091c0071901042e00389ea8213001c5564105800e2af2081c00715750406003810a81db001c62740df800e2d4206dc0071891033e0038a34818f001c5fe40c1800e31ca052c00718a102660038c82810f001c5e24081800e2c5203fc007190d01e6573814680ef001c084406b90520aba034c1eb0b7d019607680851505002e005835880c70ca40604051a1fe0b641468322809b072c5488bb5010a0cb40ab8105024a048c60d93d7171500be7868f0500662884783887f0e761abc930802f1e163b9c0fd80450736350499e9134807f09d484b403380663a5c0268e6c806700cc0408ea080670d6c74f8e970066448485184391d360f0c1b2873b0d8e00fc751805120e20032028c3c30c420f8201fd121043600e49f1935f228a003413a8e8701b608740808e7d02de1642019ce971d3e39b47268051040214944e584eb03da136465287c90e621ccc39e90af1dda1e8c0198e991dd643341b98709252e48e42e285470ac24d5c9ed86f900ca14241da80690c0a037a019ce971c9a1f243988e9f1cda00cc0288525139613ac0f680630abe15841ce87050bc6177c2f38ea3007e) (ReplayFast.packedGroup 6 0x22c0678021006e083412d818b0efe042c062805d03ca0a342408677057e049a02ec003004200dc106877f0216022c067808906220ba40ab805d0cc9031618282f3000e0ba4056c5bd0ff1022e0108003006e08340e9808904f2493c085805d814208ec16740378006121c06785350042022400e824d054a042c10783010e561c9435c86ed05da08a4041828e8007008401b805d0a62022c001897f13d2027c1df4003806e000c298802100ba00745178989013e2014518409f8cde0c2c046c8550f721f748da408b8a6201740108089067619f4045848706fe07448d7408b8cfa008402e8037000a2622001c53100ba00dc0458003090e053c4c440038a62022c19d805d1a1a0084044932706fe3c6c0018324811719d4010805d006e022c046898925e602b2046c05d1a1a00840448487264e3c342f88f40811719d402e8021006e25fc4f4848713de1c7423d89e680bb00dc045848d09120232001c2d1049a08b433a85df0042017439487b50ad2159c2a184f9000501769ef87ff0ff60b9c193888d06a1000e0e8872b0e4a1ae437680c3018a000c04e809f00ba1a9c8598182811b14c412c89e9081e28c2045c489011600dc04640979aa2001a045c037011611fc04b80ad8476267a04bc0211b1a1f3c4eb87b123be1e72045c36f006e022c512868f047626746c683fb13a9022e04586750a62008404480370c0208ec04b80ad0f2e445c3ac87dd0fb6152435c87b50186159c1d083e7132d02b6173911a812f180433a8531133e0cc42a48d8d222e063c4eb83070b8e001c37489c6811700dc0458489011b1234518408b891200dc045808d05ce14c412c89e923f6120c512408d84760c74187801d146205b44cf408b806e022c66c911b145d022e2988021011200dc04584890cde09646fa89e8811700dc04581e5091228c2045ca37090e28ba01bc0210112008429884c9011600dc126808d091a2692046c0210a621324404880703a648346bb80d3105600c43c590572376001c04e85450a86134c37682f527da06dc4d185950db5022e25180770a62022c04683790d320ea401091850f161d5c1e6835b074d022e01b808b012e1234511409784f208ec4f2408b8042023404587711021022e010838f0a62092c0e9867b230a415c85390a525b21e2c0cf809d013e000c32385450a861bb43ab80e307a20f3c26a81c907520d8c21d40378a6200840448021006e35848f28305002100de251809100ee0084264897910060e3c1e981d30cf6461482b90a725b242943c6878b0c8e15142a1819f013a027c00187730eae0f441e784d50752072434c836b06f210ec4c34021862a00dc09d809701aa056414480210322061c33d91110f161b2c3ab808b0a62067482b87d718d20f4426a80dd060a286c0484021890e09cc0108315022e00dc04b80d5027605a46a74021890e09cc12f83150cde00dc09d830b012e035492087db0f6a008204bc47b012e12041394097806e04ec0c8832b062900de086823b027e04343458037090a09cc18a81b307f6363415e403781c2187c12f80d50c0202b401b8593027e036400381c102f21a2c18a8289012e0fec15e40ad8912064406c8007022e096417e9132806f12240c886011b56064c18a867b0c461f743909161080a09640cb87d3027e043c144811f04fe03940c48437015a00da09fc10f062a12240c8867b01b2001c0af848d04e6165c144852d09060354300811f1b5627cc13f81930fba1c84940916107520d3420283792676111432f82aa821f122404840218f9e0082086c117091a09cc244819101b2387400340d98912064406c831f063209cc13c811681b30364070c48d04e5036608d83150512064433d853104f2045c0ed93ed02be116411e80d905ea0af437481630ca605e4241888f06aa0cbc2e380d521c618040c785470a9209fc0d9869901720de409f849e81b3064418a8279022e120c06a9117015b1524010c23b0365001e00380ad003a0082056c007090e4c9c19d80ad000e121c48b832906e203646868f1a815b1224003c1b9000e03840568021021a117408781e504f20592086c0e103ae02b401080e103721dfc9018322815b03840dc810d021e117405690ef03ad043607081d90372001c0f2868b02ca326c1dc832281c305c4003810d03ca03842988dca82e305c4003810d03ca0384298825b168201dc1cb88c682e3001c08681e5021e11640dc410da69203860dc8195230a074c33d921701c204345aa85bb004205c42468398832b06a4070c1b9021a004400382ef03ca043c22c82d701c2101422e836d059a405c0adc37900ed038608681b900220bbc0ad80e1033a12340ca419d87be14120adc10d0372004424082ee802319ec0e9918525b235a404490a70f1a1e243c58795242e191c32185470a8a150c852871b0efa1bb43ab819d033e027404f8003079e0f441a783a109aa038c0e4846d076e38e43a98751036e1b6412a815b002215fa0e4c84d245e0eda071c1ef044d004626a83a1069e07240db822703de0b4c00881d5076e1d3c77687af0e620c0c33080e283ab11b41d987bf060507263a987c7076e0c0c23641b78dd6060e1048226821b06e433d852f021a074c0c1918523764b646b480310f16485c17a854309a61bb43ab85bb0112086406983d1013a000c1d0822708d2))) (q (q (ReplayFast.packedGroup 6 0x314419802904c616a405340299066006403e8001071e08b400381f900c60ca448b920b00520164059803b028609dc2c280451f49031600c807d046e194432f802500020e3c11683bb09c607dc0fa85f7000e0ca448b80d9007605cc8d88035019e472c286401980fa154c2ab865f0776121c00c80c509c607d429f82e701b246c406791cb068208148f282b681b3001c26191cb0b6503162ab85530032121c03e82371066031400380d901cf22ac16f80cf05f2357a06cc651077609a41e083210f25033e00388ab05be02ac1b48d2c818b121c2ab8553003201f411b86510776098c266879305ce359c0cc40a79ace029a057c2370ab2196432f8d95116e0b948938d5d014f0e041c180d880fb08dc033c025012900ee1408059001a02cc0168143050a01147df4025a242054401280398066086c0a28036804b448401293ff007231fc11d81510776019a01cc02527fe1394996883300da00ea012c039004a4514271935f02c201f40f8806b265a1eb203ec001074e0dac11d912102a201f4064833d0096023c1c090f720ca06aa025c3bb0095009611d912102a20eec2fd802500cf3434025c03700be3262012d0712242013c9eb8025223e12f407a8d0c804b00041d385d9047607d499683af06c10056145801e800300948388001002a00cc1cf83a304ae40ba00ac23b004a012c14593ff02b20052025c23b004a01242ef80010776012c14b81f50532054400f913b0736017c1c1404b8092177c00393ff058a21cc42f90e7137a0b7c901833e804b00940248001009644840a8845f006d017e064848d0a5e0c9a025c42900cd009600080490776283c89d821d04420e6c0128033073e0e8c7ec90ad205d00960248a0f077644ec110839b000217ac0de8de2803f04d407980b1217d005604a8001077605fc02590f7047601242ef84fb090e352c06240098636001a000c23b0092177c00a8001003e0c040048487065a1f345f9401f8002055c45c801f08fe024200fc00100be007c0ab88b9091200245e78601014e00940248bd11b56179c6b44001803e00940578001090e2f4419680e6800302bc00f8025001200048dd8bd0800302bc06787db0012009423d8bcf0f2e0002067c04900be02bc00f80250cea1bbc3da926b179643dc100822f179102be0578157001102be02f80250092177c00a80ce803f017c02485df002a009400f80af0466121c00480cf8602045439487b50e4a1ef42b385e71ec102be00f80490bbe00543e6405f82ae0d5a00ac22d00be005405740bb94e222342ee405584e24a92024c05527fe31fc024405580aa0124085912f0bf621cc662801317d2112c0ba407381fe14bc0f6405580aa01240858b9100cf0eec42f938704420bda02ac35f0091013e05d80ce8093055c087804f0092047c085815102320ca41ea9386809f012408f804f24062ec2027c48d023e01540e1848717ee19ec08882e7009209348b2814f1502001c04283930e16327c85280f700e6028c8938be722ae4e24132820b0b36019c027405585ce012408f824d05f2001c02a848d22ca327c03981190596052a039c611035e04b4097915704ce07cc417405585f20c045d8807f028e122464283750022314a024c11f021601cc0ab8049017201540888301028d02e64f68301146d0126024805902160e8c039c049023e042c0068073090e02e4019848d029e001c64f8b5b1032116c075c2ff13d902e6039811f00920034196916480e70dd40198049001a047c5d883bb00e64cf476782830107046c00340738776326401b4049820201cc041811f049a08b41e980b908660124048848706e901261dd8ebf1cee0124276884a8173047c1268083021602e41c880eb050d02e687b855901723f941f240eb821603ac01b8455029903ae0e8807305ce042c8db872b0d72030c044829480e7047c08582e706e603ac0af811100420a8c0e68547279a01cc22d84870491057e02a89ed19de285a075c11f049a020c0858559017243dc1f280eb0042116c0d6824881d7015401b4083823e0934075811f049a020c0af803306e608b408583bb02c6055c039904122d23fcc7d984f7254a4ffc26786e304ea4b7c82240738a5e01cc02a814682c70a2c16c826a82bf4f5c873804b1832121c05e4083823e093404193d70096439c1458159817a1234944408386d60b9c08f810b067a020c044878281070cf4064824d0106030c02a89ed0cfa0744677834303561c9487b86ed1081020e19e80c9049a1acc35a875d0dda335c1118083035503161b590fb01920c9c19e80c50355055e2438090829f0be41828a80827f04e42a4850503cd04ee8fe824e824f022c329411f803a0242029c0531909045e06980ec8217024400e8091090e042c24488b88217024424383570776042c00680591f7a039426a8669209d042e0128091090e00243378357021606fc5ea80a7072a46ba085c10b053217ea086c3bb1f660394820410b910a0242075d0f702010396126822d09d607f2071d33d0d4e1abc85787a922b229e414f82a118b203aa070cb17157e2f1c5ba814681bb322c01b40d9867a06ac0648893064d03560a48036819f0a7400340c58cde14bc833408b81160c3c686408b9a1a058c1fd864d075e0b8a02ec021060a47945188dcd144900de14480038006022c067848d0006) (ReplayFast.packedGroup 6 0x3a413740cf825235dc15840ad810201e463f8022813b020403c8023253e093203cc06f049a02040218079253e02364d280ef01f5010e04080d3008502060798ae500220a9c09b808105ce0c3c1888a45011a2c42040c0cf01e62b94008808b054e096c04e8a45010a3c6c182830b000e04040568080819f04dc2988af8813b03cc57280110116096c093811b091a10ac241800702f62be47f28b11060e1f2a021cb0f013a010a040c043162101be008824c8087036407a40118022033c021848722fa02046a381e1000e25f406f82a7148a2c3c042806f15a20aec1288151224248ec77b406f826201bc0a540df81a60272040d17d090e0084167899f01be25e2021c0110086480c01b4043803a00440218021059e267c4d28d6112f1010e00e804312fa03d45874043803a033c2ef80d301022c441538137148a0714042852f23a50046078801100860074588404381e200440808487161e45f4522804302160c6c00382c701f20f2a085c0cf0022121c8be8a4505e60a9c04280f102022c3c02c85f106ba3c0a083c4bf006644840624043819e0044243917d148a0bcc0788101161e283c0088487054e45f4522808501e2040458781410636001c16380430735040600e8805162100460a0810101a6004407a4101900a03bc07880fb88a22c2a078c0cf0c06007407882f501f6008c0e7938d01de3faa07dc0cf05ea00740788603028203ec07785fb1d1e2c142c98ad1225a1f643868101148a4fb4003830d26d5040615382f5011903ee00e82a7019e0bd407880fb148a02360468af881f7187c00e8b0f019e0bd4078852f04b6050407d8319204e1a8c16093d715a103ee58793990fd23a0a078c137004603bc22881fe819f033c56e80f101b203ec56c40f1819e2b7424380f115b1033e08080cf15bd040656b817701f62b6418985df0111033e06783651475033e0f282e701f62b64067831281f700742438adf01f6122451d40fb95aa05dc18987bb15ad03d60118b16813b09340c28011013a480c12791fd149100460788011091a2922008c09d13460614008800701f20bc2008c0f104ea027430f818515fa14c400840f386760932078c0d30499036601180d315d2027422e89a5089e2c2c6b38133000e435c5258d5e81a7008c06980d908ba269206cc0d30046113c8778b0a81ab0c6400340d388ba034c01b824321de113c52140d3813a00dc09d844f21de07fa067d1e502ed008e011809d83620934227845d036a43bc01040238046061457e808980920e3c29781d304fa4004888808901a646ec01885430a8a1e2c04e82f509a6140437681b70f51008e011920308ba00da011c3b91492008c22e844f12f243bc5214023947a11744bc861f1ace008c8d840cb98fe001a040c6750cda0202062c14905d502ee1ac837d016e2fda059c4d107ed02be14d80068003000412640a78232001a046c66f0a5a023203ec1d301f500d60658036801b0eec02c800d006a3c6a02dcf0b1dce3c3c26980e4808b093401280291e0500b61dd80331e1e3c2c773802d09ae3c32016c24d045a0394022802d00b501ee08182c905ba06142e5812480f30c440f240658a920cc43378603076248c202bc24903ca03fa02acb9309e500ae8f2802080530094000838f045a0eec02c800d005200ac02b8fbd006a011402a93fe80af00340128059005200ac000838f045a134402b80651c5603940228877267a3992032c057004a01640068029043e00540f284871f6e3e8c11a80650282050c02a81eb070602cc685913080cb02a42f8833280af01642688025001a00a40158001071e08b49ff8055008a015c3f183a51f71015e2f8805880ab009402c800d005200540f281410286015c1c1402980020e3c1dd8f1b1dd213442f880e4802b009411683bb002a4ffc0318329122e01640148f1b1dd20154788402980520054194891700b2018c9ff8007045a00d4297806505860b14136897d00f100d61dd8ca280530054194891700b2018c0038025005200d40f4807b010a077a03dc001071e08b41dd8f1b1dd214cc87e403580b20094000838f045a0b0c16280370a0625f43d082c9215e4a947744029818e0b0c162803712fa01fa00acd67006a005463f80ba802b00d400a80591ace31fc03e802900af01d4059403b8056011201ac1f50516007c99c8299002a05442fd802990320cf406483271ac22d6a00ac02900ae00ec00a8057007601d45dc8029006a02ec02c807d016501d609a8075016201ea03ec00d004a00041c7822d077610f40a1804500fa3ef201dc00100ae2ee40148035071e08b400383292416091c01d4057805200d4000805727fe07e458c801308961a242ff85cd1335015e0148035004a00041c783bb00ae0a6414585fb07060324193852f1705015e0f98029006a009402b85fb0b6e45142a78a7101aa003203ec26d1dd1015e1dd838301920c9c05d852f1e3500d600c802502a225f40f1933d2672482c083865b14e2015c507838a805300041c7822d0972138c0fb81f509ca17ec0038329007600a44a38b1880534b949a181dd00d500660128001071e08b41dd865f0cb208dc03e8019018a112c0578029097a138c0fb81f502e6001c01a803b0a1a4b9407840298cbe0314225801900fa08dc2a985590052098c05340c5803201f411b85530ab2)) (q (ReplayFast.packedGroup 6 0x3c246800b006d00b612d80070002007c02680cb04b6009400a842b04b6009400a8083074e0dac016809304a60de40018aa915062224082402d874e056c12d81a3076a0cd200ac38f004600b400a8221227602e2003c0cb04b60004026801f00d200f400380770062123401a804b03e2028c035403180ee4cf42c9804d004a09640088f85055e032402f8b5b00620c9a003c0cb009a009412d8001003e001c24680290096022c8b2913b04420e6a003c0cb009a096c00880070192017c5ad833d064e44ec0448782800f0134012825b0002007c045800700aa0e9403ac075006e41cc0904075801a32644434055807a021c046806900fa029441d80b5013a01540514047a09e034478840279f7a3edc0548ee8802b00cc02c8027008e409a008c015002100960128010800f004403a8006803708b400d402980520042031c27500c502d606b8006816709d41a840b184ea0ada056c275040902ae13a8260814b20cc00840a38f5a004204fc27503b902760588010813709d42c0408f845a09d4668408d816a0042045c88d000d021e09a8006810b4fa4003408184ea0d0203ed32d000d01ee13a833880f3351c00340778526001a036c291000d01a60fa800680c308dc008405b845a084a028c297000d00f60f98006806b16ac0034027806601648138dbd203e009c059402f9e06016481380a9203d007e0178487100a007c01e8035091a0d040018204806b001c0a89203267212f401a805122d6039a01ec01f005e0934243805b00c208d401c803d031a01a2033d0ab0bc10186033824c80b74ffc1d3824d02a2480c99c8321097a00d4105883506f601da01dcf05205e00ec7d64035a216054412683bd0472097485a401f805e20141268487063e07d414b828b003e054401a804b867a000c40c403582a200e2017c04b04ea0ca412693ff24060e9c01a85fb267a33149af8017005e02f48b1803904ea480c01b8d57113a081a017cefb0bf600bc3ef9096809f44742254035809609d4194920300c200dc01180351931012e003824d051607d400f8299052e17ec0a89071006e013c0258022809f322c1c180238046086a005c38b08ba002a017c805225e34d2015c4a705c1006611d802a801f0e6c02d40058476003a001c077000a08ec00280850dfe000c00c81c502de0044050920f0a921acc90c800f00da43d40a0933d2686446401785fb0736080430d80e0800b006404286ff00da4cf42fd80bb01ee000c178800502aa2fe404f8bde805f006413d400382de343400c808504b607140b7802f0772029402780c300fa1ad433580b7091e1b2c0d091a1010e43542e780c108a225f4001404f87720214052877f018e013c11d800f08ba44d473d834a809f08ec066800e805f006404c80db061612aa00cc045009e093403c8085004a17ec1cd806d052e001c00c802f0566070c09180a306ed00be00c8091009e0114042807905ce0934012806d052e4ffc1d3836b007a0e6c2fd81c502de41945f391db02ba026c03440198122013c022808500f20b9c126802500da0a5c9ff816f00320c8432d9339007a17ec12d90f71bb2085c017806b11564794055406d82a20372022c04f00f202140f2806d049a05bc01280450736322c0a880ea80db05bc12d808500f2013c29f81e5049a03dc036804507360bfc0e182f117ed01b603693ee809f013c18d8007012208ec00d80f900220b9c04281c510c205f2027c04f049e00da027c0790d0a096c31d87f901220e3c042816f009e01640a08121047644849a1851f02e602fc25f404f80f2096c342863b062e183c0f287f9010a05bc17983490476069c008851f056a041c02783670736360c03d40798122021412d816f267a01e411d801b1916023c9f183c5020e048410e8c9880f34cf40a88085049a009406e40718b7a001a037c23b0021013e89093030c16013a015c24d003700dc007824f12fa0fe40388d4721de07840a8801b22420e349ff920b037612e43f3400f806e25f4007920321de0074015823f0206113c084402b801e43bc015806f00fe113c060406f82a203dc901830b00de0b248f9406fa1de0ee422781fa8057003c0a8933d224200740f68123010a0e6a007c01d001e022c015806f00f22ae407f8c85010a054499e839a80f301bc008854902a24cf403c8249066e359203cc52f04b644ea037c113024d00ae00e8011005643bc86e8151267a480c297825b070e359c0038065089e165c11282bb208901961958138805719ec877922b01fa113c0a3400f80220074007802b002243bc032920300de113c070406f95622dd407e4065978e113c5dd402b80220074007802b21de480c1958a6f089e29a2015cd8d0021003e86e90ef04b6003c0158bbf0a5e0544021d33d227500ae007804300562e6c5ca806480bb359c003402b84060194901802b0b8e2ada021cd670335003e07f8c6f173a2f04050812b24621bec901800f157100ae88c91ff240900461d58010804705140194011849a008c040801100860c44015897d011900ae021897d00ba008c008830f05ce02044bc802b059d01760088023061e010c04080ef08a207fc5218d610369008e040807900460174747824c80bb027404080790c3e01bc01180ad000e09343458cd9069205ac0d280cf01a6017416740d3800e01bc01181670936) (q (ReplayFast.packedGroup 5 0x902004c00b0012003e0a0800d80320002004c0010016001c037801b00120a7c15c80232242316445384bb012a085402d8041013d0026000800b00de006c0018005001200348be8ab714be4f5c557400d990a2e849eb8c7480130004005806f003600140778e8f100a2e5c2288b9c800b000400e861f000e00142cb8009006e11740aa800c800b187c004800100de001401b81cb077602840078d23267a17ec08b8122801f001c01b853501da17ec007933d0572008a007c0011d1e0602006c3bb000e0b1c822933d00450016000806f0a5e187c1dd80050396348c89087cf21ca1ec40a490f50791002e08f800080130504002c0050001001e000801d000201bc00380090016201404b807900420e1422e813e8017000403780070012002c22e844f08b2008400d821103c2029c941400b8002002412d804900360504005800d0a5e348c99e85fb01060192006c0cb04a5002e065811c8013000412d800b0c3e002402b807111860d741cd400b8002096c03980cb049244ec005823300360d149eb81c7058202bc011400b8002117c229802121de08aa003c00100de000c06580910036072c006845d000e025c4328102800f000400d800d08ba072c001825b001e03540038083004604840628c9900160874118400f88ba072c0818abf0a5e439437980c5029208040288106801b000400d81cb0142000c0068097047e2adc2a4867510260902006c0010036003406a8007001e026409e808305ea0482007c001001a001c00780850cd6072c050825b0a92204c62681cb0a5e439489d80af0189003e0298122801b072c001825b047e2ae455b90e50a5e010c062400b80fe0bd416e40078002049c03680408003002c00380010912121c6cf834707760544a1b93870019000612d804d0016001c000838f003e448c9018151286e4cf4890800d062e472c62c9157015600a4017400da242002ca1b80071b3e018c02c802f004e011c071851680170174003c04d000e0eeca1b801100020e3c00f8025001600cc04a8061001a4cf410d80c5001e008401d8487008a019a007c02b013500360a9800f11860434110805901ca3eaa005c0810162002c2978307001900460039437077601342fd8805225e469c99e84e30b1e004c000838f003e0e9c02780110066086c01180210076000c033401189c6163c00b933d234e50dc0088f85080e01d401f8e308017002c243848d008a02b2005c0b30941001e0058001009a001c25780cb003e00b40128033095e121c1c78015001e230c041838a80170134003848709120042003c007001600b699e80388017001c000804d004a032c019838f005a) (ReplayFast.packedGroup 3 0x1003a00040058009000a0034011933d2242001c22e806f00060eec89d809500e61fe4047400580160014003400980020074000800b0006001c004806f001a008c890933d0bf60d14a1b83a7012a0dac1bc820119120a8a004c00b001e000c00380210572002400080070006008415c8451002201ec07782248023000400193d71d1e0d12004c0010006092474781c68007000400e8002800b0b1c0064003800a002c00180110012004c22e800c8027000404c917d047d004600080090cea000c002800b00de00340508549039611744098c4d22fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30316 : (runProg 6 (evenMask 217) (s30316,get4 s30316 0) p30316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h92 h102 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,Z7591,(R u1 Z3 1)⟩,⟨Z1023,(R Z5021 u102 102),Z1023,Z1023⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5753 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3127 63),Z6566,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u22 Z250 22),Z4524,(R Z7795 u116 116),(R u22 Z250 22)⟩,⟨Z1300,Z5146,Z1300,Z1300⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5869,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3291 127),(R Z6783 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4760,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u22 Z1515 22),Z5486,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2671 u20 20),Z6080,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,Z6970,Z3555,Z3555⟩⟩,⟨⟨Z702,Z4911,Z702,Z702⟩,⟨Z1808,Z5605,Z1808,Z1808⟩,⟨(R u113 Z2940 113),Z6326,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3738,Z7126,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R Z7634 u92 92),(R u65 Z28 65)⟩,⟨(R u22 Z1096 22),Z5045,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5782,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3195,Z6623,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z308 15),(R Z4600 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5166,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R (R Z6827 u68 68) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z512,Z4820,Z512,Z512⟩,⟨(R Z1547 u86 86),Z5518,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2745 113),(R Z6123 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,Z6993,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z739 15),Z4963,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,Z5652,Z1834,Z1834⟩,⟨(R Z2990 u42 42),Z6442,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3793,(R (R Z7295 u83 83) u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4328,(R (R Z7685 u92 92) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1217 88),(R Z5093 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2235,(R Z5807 u102 102),Z2235,Z2235⟩,⟨(R u63 Z3235 63),Z6710,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z364,Z4684,Z364,Z364⟩,⟨Z1404,Z5420,Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,(R (R Z6860 u68 68) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z565,Z4856,Z565,Z565⟩,⟨Z1629,(R Z5542 u102 102),Z1629,Z1629⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6160 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3645,(R Z7034 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z758,(R Z4982 u102 102),Z758,Z758⟩,⟨Z1923,Z5704,Z1923,Z1923⟩,⟨Z3018,(R (R Z6484 u92 92) u116 116),Z3018,Z3018⟩,⟨Z3843,(R Z7354 u83 83),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z194,Z4432,(R Z7730 u116 116),Z194⟩,⟨Z1264,Z5127,Z1264,Z1264⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5833,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3258 127),(R Z6737 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4741,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z5454,Z1496,Z1496⟩,⟨(R u113 Z2575 113),Z6050,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z6899,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),Z4879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨Z2870,(R Z6264 u83 83),Z2870,Z2870⟩,⟨Z3684,Z7101,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z790 79),(R Z5003 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2009 104),(R Z5722 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3073,Z6530,Z3073,Z3073⟩,⟨Z3880,(R Z7441 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4063,Z7599,(R u1 Z7 1)⟩,⟨Z1049,(R Z5026 u102 102),Z1049,Z1049⟩,⟨Z2096,(R Z5758 u102 102),Z2096,Z2096⟩,⟨(R u63 Z3140 63),Z6579,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u22 Z263 22),Z4544,(R Z7816 u116 116),(R u22 Z263 22)⟩,⟨(R Z1314 u18 18),Z5152,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5882,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3296 127),(R Z6807 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4767,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1519,Z5497,Z1519,Z1519⟩,⟨(R u49 Z2706 49),Z6094,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z6976 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z714,Z4917,Z714,Z714⟩,⟨Z1814,Z5615,Z1814,Z1814⟩,⟨(R u113 Z2953 113),(R Z6340 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3758,(R Z7134 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,Z4148,(R Z7642 u92 92),Z35⟩,⟨(R (R u22 Z1100 22) u24 24),Z5049,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5786,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3201 u46 46),(R Z6663 u116 116),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4612 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z5171,Z1366,Z1366⟩,⟨(R u110 (R u104 Z2495 104) 110),(R (R Z5983 u68 68) u92 92),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3352,(R Z6831 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z529 15),Z4824,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1552 u86 86),Z5529,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2756,Z6130,Z2756,Z2756⟩,⟨Z3617,Z7000,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z744 79),Z4967,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨Z2995,(R Z6452 u92 92),Z2995,Z2995⟩,⟨Z3800,(R Z7331 u83 83),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4348,Z7689,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5100,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2240 u108 108),(R Z5811 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3244 63),(R (R Z6715 u68 68) u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4700,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1413,Z5429,Z1413,Z1413⟩,⟨(R u113 Z2535 113),(R Z6023 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z6873 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u44 Z585 44),Z4862,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1655 u92 92),Z5550,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u63 Z2815 63),Z6166,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7057 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),Z4988,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,(R Z5708 u102 102),Z1943,Z1943⟩,⟨(R u63 Z3037 63),(R Z6491 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3854,(R (R Z7396 u83 83) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4460,(R Z7738 u116 116),(R u65 Z221 65)⟩,⟨Z1274,Z5132,Z1274,Z1274⟩,⟨Z2312,Z5855,Z2312,Z2312⟩,⟨(R u127 Z3263 127),(R Z6746 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4746,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1502 22),Z5463,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2597 49),(R Z6056 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R Z6921 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z658 79),Z4892,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1761 u102 102),Z5584,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6286 u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3699,(R Z7108 u92 92),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z794 79),Z5008,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2062 104),Z5739,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3086,Z6538,Z3086,Z3086⟩,⟨Z3885,(R Z7450 u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R Z7609 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5031,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2107 u42 42),Z5763,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3154 127),Z6596,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4560,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u82 Z1322 82),Z5156,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2401,(R Z5956 u68 68),Z2401,Z2401⟩,⟨Z3316,(R (R Z6815 u68 68) u116 116),Z3316,Z3316⟩⟩,⟨⟨Z497,Z4807,Z497,Z497⟩,⟨Z1530,Z5505,Z1530,Z1530⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3581,Z6982,Z3581,Z3581⟩⟩,⟨⟨Z718,Z4953,Z718,Z718⟩,⟨(R u44 Z1820 44),(R Z5623 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2961,Z6348,Z2961,Z2961⟩,⟨Z3762,Z7143,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4160,(R Z7650 u92 92),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),Z5053,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5791 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u110 Z3217 110),Z6668,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4620 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5182,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2515 49),(R Z5990 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R Z6838 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z544 79),Z4834,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5533 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u22 Z2769 22),Z6136,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3632,Z7008,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),Z4973,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,Z5662,Z1893,Z1893⟩,⟨(R u106 Z3003 106),(R Z6458 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3826,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z152,Z4380,Z7696,Z152⟩,⟨Z1236,(R Z5106 u102 102),Z1236,Z1236⟩,⟨(R u44 Z2249 44),(R Z5815 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3250 127),(R Z6721 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4720,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1447,Z5439,Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6028 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R Z6885 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4866,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5556 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),(R Z6244 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7066 u83 83),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z766 15),Z4992,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5713,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z3051 127),Z6500,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3868,Z7413,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4492,Z7747,(R u65 Z232 65)⟩,⟨(R Z1286 u81 81),Z5137,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u110 Z2326 110),Z5860,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3267 63),(R (R Z6770 u68 68) u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4750,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z5470,Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6062,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3533,(R Z6931 u83 83),Z3533,Z3533⟩⟩,⟨⟨Z676,Z4899,Z676,Z676⟩,⟨Z1787,Z5593,Z1787,Z1787⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6302 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3716,(R (R Z7115 u92 92) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5012 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),Z5744,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u44 Z3091 44),Z6547,(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨Z4000,(R Z7569 u92 92),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R Z7630 u116 116),(R u65 Z23 65)⟩,⟨(R Z1075 u81 81),Z5035,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2113 106),Z5777,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3165 127),(R Z6619 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4580,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u82 Z1332 82),(R Z5161 u102 102),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5966 u68 68) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R Z6820 u68 68) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z501 106),Z4814,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1538,Z5510,Z1538,Z1538⟩,⟨(R u113 Z2738 113),Z6112,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3587,(R Z6989 u116 116),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z730 15),(R Z4957 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1827 44),Z5643,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2986 u42 42),Z6411,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3767,(R Z7160 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4180,(R Z7665 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1181 u83 83),Z5088,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u44 Z2193 44),(R Z5795 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u110 Z3223 110),(R Z6704 u116 116),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z346 79),Z4644,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,Z5189,Z1397,Z1397⟩,⟨(R u113 Z2525 113),(R Z5999 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z6846 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z555 79),Z4845,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5538,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),Z6147,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3639,Z7015,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z752 79),Z4978,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z5679 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z3007 106),(R Z6464 u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3831,(R Z7344 u83 83),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z163,Z4413,(R Z7709 u116 116),Z163⟩,⟨Z1257,Z5114,Z1257,Z1257⟩,⟨(R u44 Z2259 44),Z5826,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3254 127),(R Z6729 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4737,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1478,Z5450,Z1478,Z1478⟩,⟨(R u49 Z2547 49),(R Z6038 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,Z6891,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z622 15),(R Z4873 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6252 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3675,(R Z7095 u92 92),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z786 79),Z4999,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),(R Z5717 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3062 127),Z6512,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3876,(R (R Z7431 u92 92) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4516,Z7768,(R u65 Z239 65)⟩,⟨Z1292,Z5142,Z1292,Z1292⟩,⟨Z2347,Z5864,Z2347,Z2347⟩,⟨(R u63 Z3271 63),(R (R Z6778 u68 68) u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z471,Z4756,Z471,Z471⟩,⟨(R u22 Z1511 22),(R Z5477 u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2664,Z6071,Z2664,Z2664⟩,⟨Z3540,Z6960,Z3540,Z3540⟩⟩,⟨⟨(R Z694 u46 46),Z4906,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1796,Z5598,Z1796,Z1796⟩,⟨(R u49 Z2920 49),Z6311,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,Z7119,Z3729,Z3729⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5017,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u104 Z2076 104),Z5749,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6560 u116 116),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,⟨Z4020,Z7586,Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4049,(R Z7594 u116 116),(R u1 Z4 1)⟩,⟨(R u22 Z1025 22),(R Z5023 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5755 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3128 63),Z6567,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u22 Z259 22),Z4532,(R Z7805 u116 116),(R u22 Z259 22)⟩,⟨Z1301,Z5147,Z1301,Z1301⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5870,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3292 127),(R Z6784 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4764,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1516,Z5487,Z1516,Z1516⟩,⟨(R Z2672 u20 20),(R Z6090 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3559,(R Z6971 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u110 Z706 110),(R Z4912 u102 102),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1810,Z5606,Z1810,Z1810⟩,⟨(R u113 Z2943 113),Z6328,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,Z7127,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R Z7635 u92 92),(R u65 Z30 65)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z5046,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R u106 Z2170 106),Z5783,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3198 u46 46),Z6627,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4604 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1349,Z5167,Z1349,Z1349⟩,⟨Z2454,(R Z5980 u68 68),Z2454,Z2454⟩,⟨Z3328,(R (R Z6828 u68 68) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z518 15),Z4821,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1548 u86 86),Z5519,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2750,(R Z6124 u92 92),Z2750,Z2750⟩,⟨Z3614,Z6995,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),Z4964,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z1838 44),Z5653,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2991 u42 42),Z6444,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3794,(R Z7296 u83 83),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,Z4332,(R (R Z7686 u92 92) u116 116),Z88⟩,⟨(R u88 Z1218 88),Z5096,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2236 u108 108),(R Z5808 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),Z6711,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4688,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1406,(R Z5422 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2531 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z6861 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z579,Z4857,Z579,Z579⟩,⟨(R Z1630 u24 24),Z5545,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2808 63),Z6162,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R Z7035 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z759 15),Z4983,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1930,Z5705,Z1930,Z1930⟩,⟨(R u63 Z3019 63),(R Z6486 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3847,(R Z7360 u83 83),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4436 u102 102),(R Z7731 u116 116),(R u1 Z200 1)⟩,⟨Z1265,Z5128,Z1265,Z1265⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5835,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3259 127),(R Z6738 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z429,(R Z4742 u102 102),Z429,Z429⟩,⟨Z1497,(R Z5455 u102 102),Z1497,Z1497⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6052,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z647 79),Z4881,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u42 42),Z5581,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2880 u40 40),(R Z6272 u83 83),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3686,(R Z7104 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z791 79),Z5004,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2010 104),(R Z5723 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u44 Z3079 44),Z6532,(R u44 Z3079 44),(R u44 Z3079 44)⟩,⟨Z3881,Z7443,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4064,(R Z7602 u116 116),(R u1 Z8 1)⟩,⟨Z1063,(R Z5027 u102 102),Z1063,Z1063⟩,⟨Z2102,(R Z5759 u102 102),Z2102,Z2102⟩,⟨(R u127 Z3151 127),(R Z6591 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4548,Z7817,(R u22 Z267 22)⟩,⟨(R u82 Z1319 82),Z5153,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u110 Z2390 110),(R Z5906 u92 92),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3297 127),(R Z6809 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4799,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u22 Z1520 22),Z5498,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2707 49),Z6096,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R (R Z6979 u92 92) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u110 Z715 110),Z4918,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1815,Z5616,Z1815,Z1815⟩,⟨(R u113 Z2955 113),Z6342,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3759,Z7135,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R Z7643 u92 92),(R u1 Z36 1)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5050,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5787,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z3203 u46 46),(R Z6664 u116 116),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4613 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1367,Z5179,Z1367,Z1367⟩,⟨(R u49 Z2509 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,(R Z6833 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),Z4825,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5530,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u22 Z2757 22),Z6131,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3618,Z7001,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),Z4968,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,Z5659,Z1873,Z1873⟩,⟨Z2998,(R Z6454 u92 92),Z2998,Z2998⟩,⟨Z3813,(R (R Z7332 u83 83) u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,Z7691,(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),Z5101,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2241,(R Z5812 u102 102),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z6718 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4704,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1415 u20 20),Z5430,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2537 113),(R Z6024 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z6881 u68 68) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4863,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),Z6168,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,(R Z7058 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z763 15),Z4989,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5709,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u127 Z3045 127),(R Z6492 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3859,(R Z7397 u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4464,Z7739,(R u65 Z225 65)⟩,⟨(R Z1282 u81 81),Z5134,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2317 u46 46),Z5857,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3264,(R Z6747 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z441 65),Z4747,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R Z5464 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6058,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z6922 u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z660 79),Z4893,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6288 u83 83),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3701,(R Z7109 u92 92),Z3701,Z3701⟩⟩,⟨⟨Z810,Z5009,Z810,Z810⟩,⟨(R u104 Z2063 104),Z5741,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u44 Z3087 44),Z6539,(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨Z3886,(R Z7458 u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,Z7611,(R u65 Z19 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5032,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),Z5766,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4568,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u82 Z1323 82),(R Z5157 u102 102),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5958 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z6817 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z498 106),Z4809,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1532,Z5506,Z1532,Z1532⟩,⟨(R u113 Z2731 113),(R Z6106 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3582,Z6983,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z726 15),Z4954,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z5630,Z1821,Z1821⟩,⟨Z2965,(R Z6402 u92 92),Z2965,Z2965⟩,⟨Z3763,(R Z7149 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R (R Z7657 u92 92) u116 116),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),Z5054,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z5792 u102 102),Z2189,Z2189⟩,⟨(R u110 Z3219 110),Z6670,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z341 79),Z4628,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u92 92),Z5183,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2518 49),(R Z5991 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z6839 u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z545 79),Z4836,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5534,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u22 Z2771 22),Z6139,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3633,Z7010,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z749 79),Z4975,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,(R Z5663 u102 102),Z1894,Z1894⟩,⟨Z3004,(R Z6460 u92 92),Z3004,Z3004⟩,⟨Z3827,(R (R Z7341 u83 83) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z154,(R Z4388 u102 102),Z7697,Z154⟩,⟨Z1241,Z5111,Z1241,Z1241⟩,⟨(R u44 Z2250 44),(R Z5816 u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3251 127),(R Z6723 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4732,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1452,Z5441,Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6030,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z6888,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4867,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5557 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2847 127),(R (R Z6246 u83 83) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,(R Z7067 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z767 15),(R Z4993 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z6503,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3873,Z7422,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4496,Z7757,(R u65 Z233 65)⟩,⟨(R Z1287 u81 81),Z5138,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u110 Z2328 110),Z5861,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3268 63),(R (R Z6773 u68 68) u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4753,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1508 22),Z5471,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6063,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3536,(R Z6934 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z688,Z4900,Z688,Z688⟩,⟨Z1788,Z5594,Z1788,Z1788⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6304 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3719,(R Z7116 u92 92),Z3719,Z3719⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z5013,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u104 Z2073 104),Z5745,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3093,Z6548,Z3093,Z3093⟩,⟨Z4008,(R Z7576 u92 92),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R Z7631 u116 116),(R u65 Z24 65)⟩,⟨(R u22 Z1084 22),Z5042,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2135,Z5778,Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R Z6620 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨(R u82 Z1334 82),(R Z5162 u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5968 u68 68) u83 83),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R Z6821 u68 68) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z504 106),Z4815,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1539,Z5511,Z1539,Z1539⟩,⟨(R u113 Z2739 113),Z6120,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z6990,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z731 15),Z4960,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,Z5648,Z1828,Z1828⟩,⟨Z2987,Z6412,Z2987,Z2987⟩,⟨Z3771,(R Z7170 u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,(R (R Z7675 u92 92) u116 116),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5090,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2215,(R Z5802 u102 102),Z2215,Z2215⟩,⟨Z3225,(R Z6706 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z349,Z4648,Z349,Z349⟩,⟨Z1398,Z5190,Z1398,Z1398⟩,⟨(R u113 Z2526 113),(R Z6000 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6847 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z556 79),Z4849,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,Z5539,Z1606,Z1606⟩,⟨(R (R Z2802 u86 86) u102 102),Z6148,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3641,(R Z7024 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z753 79),Z4979,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),Z5697,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3009,(R Z6470 u92 92),Z3009,Z3009⟩,⟨Z3832,(R (R Z7350 u83 83) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4415,Z7710,(R Z164 u20 20)⟩,⟨Z1259,Z5116,Z1259,Z1259⟩,⟨(R u44 Z2260 44),Z5828,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3255 127),(R Z6730 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4738,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1482,Z5451,Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R Z6040 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z6892,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z630 15),(R Z4874 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨Z2855,(R Z6255 u83 83),Z2855,Z2855⟩,⟨Z3677,Z7096,Z3677,Z3677⟩⟩,⟨⟨(R u79 Z787 79),Z5000,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2004 104),(R Z5719 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3063 127),(R Z6522 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3877,(R Z7432 u92 92),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z244,(R Z4517 u102 102),(R Z7773 u116 116),Z244⟩,⟨Z1294,Z5143,Z1294,Z1294⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5865,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3272 63),(R Z6780 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4757,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1512,(R Z5478 u102 102),Z1512,Z1512⟩,⟨Z2668,Z6072,Z2668,Z2668⟩,⟨Z3542,Z6961,Z3542,Z3542⟩⟩,⟨⟨(R Z695 u46 46),Z4907,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1798,(R Z5599 u102 102),Z1798,Z1798⟩,⟨(R u49 Z2921 49),Z6312,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3732,Z7120,Z3732,Z3732⟩⟩,⟨⟨(R Z938 u20 20),Z5018,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5750,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6562,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,⟨Z4028,Z7587,Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,Z7596,(R u1 Z5 1)⟩,⟨(R u22 Z1026 22),(R Z5024 u102 102),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2083,(R Z5756 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3136 63),Z6568,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4536,Z7806,(R u22 Z261 22)⟩,⟨Z1304,(R Z5148 u102 102),Z1304,Z1304⟩,⟨(R u110 Z2384 110),Z5871,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3294 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z486,Z4765,Z486,Z486⟩,⟨(R u22 Z1517 22),Z5495,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2673 u20 20),(R Z6091 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3560,(R Z6972 u92 92),Z3560,Z3560⟩⟩,⟨⟨Z708,Z4913,Z708,Z708⟩,⟨Z1812,Z5607,Z1812,Z1812⟩,⟨(R u113 Z2947 113),(R Z6338 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3741,Z7128,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4136,(R (R Z7640 u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z5047,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R u106 Z2171 106),Z5784,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3199,Z6628,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z315 15),(R Z4605 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,Z5168,Z1355,Z1355⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5981 u68 68) u92 92),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3337,(R Z6829 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z519 15),Z4822,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1550 u86 86),Z5521,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2753,Z6126,Z2753,Z2753⟩,⟨Z3615,(R Z6998 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),Z4965,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1845 104),(R Z5654 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2992,Z6448,Z2992,Z2992⟩,⟨Z3797,(R Z7321 u83 83),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4336 u102 102),(R Z7687 u92 92),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5098,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2237 u108 108),(R Z5809 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3239 63),Z6712,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4692,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1407,Z5427,Z1407,Z1407⟩,⟨(R u113 Z2532 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R (R Z6871 u68 68) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u44 Z580 44),Z4858,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1631 u24 24),Z5547,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2811 63),Z6163,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,Z7036,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),Z4985,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1931,Z5706,Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R Z6488 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3848,(R Z7369 u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4448,Z7732,(R u1 Z201 1)⟩,⟨Z1267,(R Z5129 u102 102),Z1267,Z1267⟩,⟨(R u44 (R Z2268 u42 42) 44),Z5837,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨(R u127 Z3260 127),(R Z6739 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4743,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,Z5460,Z1499,Z1499⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6054 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3505,(R Z6919 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z648 79),Z4890,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u42 42),Z5582,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2881 u24 24),(R (R Z6282 u83 83) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3688,Z7106,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z792 79),Z5006,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,(R Z5724 u102 102),Z2029,Z2029⟩,⟨Z3082,Z6535,Z3082,Z3082⟩,⟨Z3882,Z7444,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4068,Z7604,(R u1 Z9 1)⟩,⟨Z1064,(R Z5028 u102 102),Z1064,Z1064⟩,⟨(R Z2104 u42 42),(R Z5760 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3152 127),(R Z6592 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z269,Z4552,Z7842,Z269⟩,⟨Z1320,Z5154,Z1320,Z1320⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5954 u68 68),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3299 127),(R Z6810 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4801,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1527,Z5503,Z1527,Z1527⟩,⟨(R u49 Z2717 49),Z6098,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3575,(R Z6980 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u110 Z716 110),Z4919,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1817,(R Z5621 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2956 113),Z6344,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3760,Z7136,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4153 u102 102),(R Z7644 u92 92),(R u1 Z37 1)⟩,⟨Z1129,Z5051,Z1129,Z1129⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5788,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u110 Z3211 110),Z6666,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4616 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1383,Z5180,Z1383,Z1383⟩,⟨(R u49 Z2511 49),(R Z5986 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R (R Z6836 u68 68) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z539 79),Z4827,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5531,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2767,Z6132,Z2767,Z2767⟩,⟨Z3619,(R Z7006 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),Z4969,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨(R u106 Z3001 106),(R Z6455 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3816,(R (R Z7333 u83 83) u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4356,(R Z7694 u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5103,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2247 44),(R Z5813 u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3248 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4708,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1418 u20 20),Z5431,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6026 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3455,(R (R Z6882 u68 68) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4864,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5554 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6234 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,(R Z7059 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z764 15),Z4990,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1947 u40 40),Z5711,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z3049 127),Z6494,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3861,(R Z7411 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4468,Z7742,(R u65 Z226 65)⟩,⟨(R Z1283 u81 81),Z5135,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2318 u46 46),Z5858,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3265 63),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4748,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z5467,Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6059,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,(R (R Z6929 u83 83) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z669,Z4894,Z669,Z669⟩,⟨Z1770,Z5586,Z1770,Z1770⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6290 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3703,(R Z7110 u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5010,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2064 104),Z5742,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3089,Z6540,Z3089,Z3089⟩,⟨Z3976,Z7488,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4088 u102 102),(R Z7620 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5033,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2110 106),Z5774,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4572,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1324,(R Z5159 u102 102),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5959 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z6818 u68 68) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨Z1533,Z5507,Z1533,Z1533⟩,⟨(R u113 Z2732 113),(R Z6108 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3585,Z6984,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z728 15),Z4955,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,Z5639,Z1822,Z1822⟩,⟨Z2966,(R Z6404 u92 92),Z2966,Z2966⟩,⟨Z3764,Z7150,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R Z7658 u92 92),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),Z5055,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2191 44),(R Z5793 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u110 Z3220 110),(R Z6702 u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z343 79),Z4636,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5187,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2522 49),(R Z5992 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3393,(R Z6840 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z550 79),Z4838,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5536,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u22 Z2773 22),Z6140,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3635,(R Z7013 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z750 79),Z4976,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z5671,Z1896,Z1896⟩,⟨(R u106 Z3005 106),(R Z6462 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3829,(R (R Z7342 u83 83) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z159,Z4400,(R Z7702 u116 116),Z159⟩,⟨Z1254,Z5112,Z1254,Z1254⟩,⟨(R u44 Z2251 44),Z5823,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3252 127),(R Z6725 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,Z4733,Z406,Z406⟩,⟨Z1470,Z5443,Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6031,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R Z6889 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4871 u102 102),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5558 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z6248 u83 83) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3671,(R Z7070 u92 92),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z768 15),Z4997,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1998 u40 40),Z5715,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3057 127),Z6504,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3874,(R Z7423 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4500,(R Z7766 u116 116),(R u65 Z237 65)⟩,⟨Z1288,(R Z5139 u102 102),Z1288,Z1288⟩,⟨(R u110 Z2329 110),Z5862,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3269 63),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4754,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1509 22),Z5472,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2658,Z6064,Z2658,Z2658⟩,⟨Z3538,Z6945,Z3538,Z3538⟩⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6308,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3725,(R Z7117 u92 92),Z3725,Z3725⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z5015,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u104 Z2074 104),Z5747,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6558 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,⟨Z4012,(R Z7577 u92 92),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,Z7632,(R u65 Z25 65)⟩,⟨(R u22 Z1085 22),Z5043,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5779,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3175,Z6621,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z302 15),(R Z4589 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1337 u92 92),(R Z5163 u102 102),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5970 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R (R Z6823 u68 68) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z505 106),Z4816,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1542,(R Z5512 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2743 113),(R Z6121 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z6991,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z732 15),Z4961,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1832 44),Z5649,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2988 u42 42),(R Z6438 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3773,(R Z7171 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4188,(R Z7676 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5091,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R Z5803 u102 102),Z2229,Z2229⟩,⟨(R u63 Z3232 63),(R Z6707 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1400,Z5191,Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R Z6007 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3410,(R (R Z6853 u68 68) u116 116),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z557 79),(R Z4850 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),Z5540,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6158 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3642,Z7025,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z754 79),Z4980,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),Z5702,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3010 106),(R Z6472 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3837,(R Z7351 u83 83),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4423,(R Z7720 u116 116),(R Z165 u20 20)⟩,⟨Z1260,(R Z5118 u102 102),Z1260,Z1260⟩,⟨(R u44 Z2261 44),Z5829,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),(R Z6733 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4739,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z5452,Z1494,Z1494⟩,⟨(R u113 Z2573 113),Z6043,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,Z6893,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),(R Z4875 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u42 42),Z5574,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2859,(R Z6256 u83 83),Z2859,Z2859⟩,⟨Z3680,Z7098,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z788 79),Z5001,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),(R Z5720 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3068,(R Z6524 u116 116),Z3068,Z3068⟩,⟨Z3878,(R Z7433 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z247,(R Z4519 u102 102),Z7774,Z247⟩,⟨Z1295,Z5144,Z1295,Z1295⟩,⟨(R u110 Z2377 110),Z5866,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3273 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4758,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1513,(R Z5479 u102 102),Z1513,Z1513⟩,⟨(R Z2669 u20 20),Z6078,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,(R Z6968 u116 116),Z3543,Z3543⟩⟩,⟨⟨(R Z696 u46 46),Z4908,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1799,Z5600,Z1799,Z1799⟩,⟨(R u49 Z2932 49),Z6315,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,Z7122,Z3733,Z3733⟩⟩,⟨⟨(R Z940 u20 20),Z5019,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5751,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z6563,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,⟨Z4032,Z7588,Z4032,Z4032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4061,Z7597,(R u1 Z6 1)⟩,⟨(R u22 Z1027 22),(R Z5025 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2095,(R Z5757 u102 102),Z2095,Z2095⟩,⟨(R u63 Z3137 63),Z6571,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z262,Z4540,(R Z7815 u116 116),Z262⟩,⟨Z1307,Z5151,Z1307,Z1307⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5872,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3295 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z488,Z4766,Z488,Z488⟩,⟨(R u22 Z1518 22),Z5496,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2700,(R Z6092 u116 116),Z2700,Z2700⟩,⟨Z3561,(R Z6974 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u110 Z713 110),Z4915,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1813,(R Z5608 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2952 113),(R Z6339 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,Z7129,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4140,(R Z7641 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5048,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R u106 Z2172 106),Z5785,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3200 u46 46),(R Z6662 u116 116),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4608 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨(R u110 (R u104 Z2494 104) 110),(R (R Z5982 u68 68) u92 92),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3351,(R Z6830 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z524 15),Z4823,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1551 u86 86),Z5528,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2755,Z6128,Z2755,Z2755⟩,⟨Z3616,Z6999,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),Z4966,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5655,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u106 Z2994 106),(R Z6450 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3799,(R Z7322 u83 83),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4340,Z7688,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5099,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2238 u108 108),(R Z5810 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3241 63),(R Z6713 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4696,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1410,Z5428,Z1410,Z1410⟩,⟨(R u113 Z2534 113),(R Z6022 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z6872 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u44 Z581 44),(R Z4859 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u88 Z1647 88),Z5549,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 Z2814 63),Z6164,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R (R Z7056 u83 83) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),Z4987,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,Z5707,Z1934,Z1934⟩,⟨(R u63 Z3025 63),(R Z6490 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3849,(R (R Z7395 u83 83) u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4456,Z7733,(R u1 Z213 1)⟩,⟨Z1268,Z5130,Z1268,Z1268⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨(R u127 Z3261 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4745,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨Z2594,(R Z6055 u92 92),Z2594,Z2594⟩,⟨Z3506,(R (R Z6920 u83 83) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z656 79),Z4891,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1753 106),Z5583,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6284 u83 83) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,(R Z7107 u92 92),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z793 79),Z5007,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2061 104),Z5730,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u44 Z3085 44),Z6536,(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨Z3884,Z7445,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,Z7606,(R u1 Z15 1)⟩,⟨Z1065,Z5030,Z1065,Z1065⟩,⟨(R Z2105 u42 42),Z5762,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3153 127),Z6595,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4556 u102 102),(R Z7852 u116 116),(R Z294 u86 86)⟩,⟨Z1321,Z5155,Z1321,Z1321⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z5955 u68 68),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3300 127),(R Z6812 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z496,Z4803,Z496,Z496⟩,⟨Z1529,Z5504,Z1529,Z1529⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,(R Z6981 u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u110 Z717 110),Z4920,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1818,(R Z5622 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2958 113),Z6347,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3761,(R Z7142 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u102 102),(R (R Z7649 u92 92) u116 116),(R u1 Z39 1)⟩,⟨Z1141,Z5052,Z1141,Z1141⟩,⟨(R u106 Z2182 106),(R Z5790 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u110 Z3213 110),Z6667,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4617 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5181,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2514 49),(R Z5988 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R Z6837 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z543 79),Z4832,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5532,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u22 Z2768 22),Z6135,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3620,Z7007,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),(R Z4970 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,Z5661,Z1892,Z1892⟩,⟨Z3002,(R Z6456 u92 92),Z3002,Z3002⟩,⟨Z3823,(R (R Z7337 u83 83) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4364,Z7695,(R (R Z139 u68 68) u83 83)⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨(R u44 Z2248 44),(R Z5814 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3249 127),(R Z6720 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4716,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1420 u20 20),Z5432,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2541,(R Z6027 u68 68),Z2541,Z2541⟩,⟨Z3456,(R Z6883 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4865,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5555 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6242 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3666,(R (R Z7065 u83 83) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z765 15),Z4991,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5712,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z3050 127),Z6495,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3866,Z7412,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4472,(R Z7745 u116 116),(R u65 Z227 65)⟩,⟨(R Z1285 u81 81),Z5136,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2319 u46 46),Z5859,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3266 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4749,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1505 22),Z5468,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2632 113),Z6060,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3531,(R Z6930 u83 83),Z3531,Z3531⟩⟩,⟨⟨Z671,Z4898,Z671,Z671⟩,⟨Z1786,Z5587,Z1786,Z1786⟩,⟨(R u104 Z2888 104),(R Z6292 u83 83),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3706,(R Z7112 u92 92),Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5011,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2065 104),Z5743,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u44 Z3090 44),Z6546,(R u44 Z3090 44),(R u44 Z3090 44)⟩,⟨Z3980,(R Z7567 u92 92),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,Z7622,(R u65 Z21 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5034,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2112 106),Z5775,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4576,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u82 Z1331 82),(R Z5160 u102 102),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R (R Z6819 u68 68) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z500 106),Z4813,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1536,Z5508,Z1536,Z1536⟩,⟨(R u113 Z2733 113),Z6110,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3586,Z6986,Z3586,Z3586⟩⟩,⟨⟨(R u15 Z729 15),Z4956,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u44 Z1826 44),Z5642,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2978,Z6410,Z2978,Z2978⟩,⟨Z3765,Z7151,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R Z7659 u92 92),(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),Z5056,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2192 44),(R Z5794 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u110 Z3222 110),(R Z6703 u116 116),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z344 79),Z4640,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,Z5188,Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R Z5995 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z6845 u68 68) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z551 79),(R Z4840 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5537,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2774,Z6146,Z2774,Z2774⟩,⟨Z3637,Z7014,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z751 79),Z4977,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z5676 u102 102),Z1897,Z1897⟩,⟨Z3006,(R Z6463 u92 92),Z3006,Z3006⟩,⟨Z3830,(R Z7343 u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4408,Z7706,(R Z162 u20 20)⟩,⟨Z1256,Z5113,Z1256,Z1256⟩,⟨(R u44 Z2252 44),Z5824,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3253 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4736,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1471,(R Z5445 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6032,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,Z6890,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z621 15),(R Z4872 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5562,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6250 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3672,Z7081,Z3672,Z3672⟩⟩,⟨⟨(R u79 Z785 79),Z4998,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2001 u40 40),Z5716,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3061 127),Z6510,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3875,(R Z7424 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4508,(R Z7767 u116 116),(R u65 Z238 65)⟩,⟨Z1291,Z5140,Z1291,Z1291⟩,⟨(R u110 Z2330 110),Z5863,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3270 63),(R (R Z6777 u68 68) u83 83),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z459,Z4755,Z459,Z459⟩,⟨Z1510,(R Z5475 u102 102),Z1510,Z1510⟩,⟨Z2659,Z6067,Z2659,Z2659⟩,⟨Z3539,(R Z6959 u92 92),Z3539,Z3539⟩⟩,⟨⟨(R Z693 u46 46),Z4903,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨Z2912,Z6310,Z2912,Z2912⟩,⟨Z3726,Z7118,Z3726,Z3726⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z5016,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u104 Z2075 104),Z5748,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6559 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨(R Z4016 u102 102),Z7578,(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R Z7633 u92 92),(R u65 Z27 65)⟩,⟨(R u22 Z1086 22),Z5044,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5780,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3177,Z6622,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z305 15),(R Z4592 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,(R Z5164 u102 102),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5972 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z506,(R Z4817 u102 102),Z506,Z506⟩,⟨Z1545,Z5517,Z1545,Z1545⟩,⟨(R u113 Z2744 113),(R Z6122 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,Z6992,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z735 15),Z4962,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1833 44),Z5650,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2989 u42 42),(R Z6440 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3774,Z7172,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4320,(R Z7677 u92 92),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5092,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,(R Z5805 u102 102),Z2230,Z2230⟩,⟨(R u63 Z3234 63),(R Z6708 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z354,Z4680,Z354,Z354⟩,⟨Z1401,Z5192,Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R Z6008 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z6854 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z562,Z4855,Z562,Z562⟩,⟨(R Z1628 u24 24),Z5541,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6159 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3644,Z7026,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z757 79),Z4981,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),Z5703,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3013,(R (R Z6482 u92 92) u116 116),Z3013,Z3013⟩,⟨Z3842,(R Z7352 u83 83),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4428,Z7722,(R Z167 u20 20)⟩,⟨Z1262,Z5125,Z1262,Z1262⟩,⟨(R u44 Z2262 44),Z5831,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3257 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4740,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1495,Z5453,Z1495,Z1495⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6044,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3498,(R Z6898 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),Z4877,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1734 u42 42),Z5575,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2860,(R Z6260 u83 83),Z2860,Z2860⟩,⟨Z3682,Z7099,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z789 79),Z5002,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2007 104),(R Z5721 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3071,Z6526,Z3071,Z3071⟩,⟨Z3879,Z7434,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z249,(R Z4520 u102 102),(R Z7784 u116 116),Z249⟩,⟨Z1298,Z5145,Z1298,Z1298⟩,⟨(R u110 Z2378 110),Z5868,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3274 63),(R Z6782 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4759 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u22 Z1514 22),Z5484,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2670 u20 20),Z6079,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,Z6969,Z3553,Z3553⟩⟩,⟨⟨(R Z697 u46 46),Z4910,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1800,Z5604,Z1800,Z1800⟩,⟨Z2935,Z6319,Z2935,Z2935⟩,⟨Z3735,(R Z7125 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z941 u20 20),Z5020,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5752,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z6564,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,⟨Z4040,Z7589,Z4040,Z4040⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30316 ok30316)
