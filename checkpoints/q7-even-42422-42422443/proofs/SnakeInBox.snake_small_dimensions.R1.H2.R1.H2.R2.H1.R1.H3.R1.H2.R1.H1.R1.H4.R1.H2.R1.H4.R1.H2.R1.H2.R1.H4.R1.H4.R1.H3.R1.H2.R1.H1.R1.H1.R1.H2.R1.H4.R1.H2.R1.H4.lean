import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s35328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 7748371178268217606156) (lf 57349)) (node (lf 1564815) (lf 136347495333923) (lf 909828284765110320) (lf 1564815)) (node (lf 11658900736126696718364) (lf 7600842270470639566876) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942147) (lf 860268901815189512) (lf 942147) (lf 942147))) (node (node (lf 9731907719) (lf 3260743) (lf 738671709728833556) (lf 9731907719)) (node (lf 57727112241161) (lf 1080983768276009050) (lf 7305757431078695960632) (lf 57727112241161)) (node (lf 13960265924) (lf 837761893560385576) (lf 13960265924) (lf 13960265924)) (node (lf 2072805) (lf 105013293416468) (lf 2072805) (lf 2072805))) (node (node (lf 114908697059465) (lf 3441021) (lf 6789149506826970382372) (lf 114908697059465)) (node (lf 35737416622097) (lf 1134986279256490000) (lf 9003002015344788996178) (lf 35737416622097)) (node (lf 50033618231379) (lf 7822347324439237607470) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 860290894866645042) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 131952334995480) (lf 945846088681275428) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 927837185984806936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254360342678) (lf 8855301948771138011194) (lf 135254360342678) (lf 135254360342678)) (node (lf 1056879) (lf 1098999268176199772) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1098955282677366796) (lf 1335443)) (node (lf 303139) (lf 864793393975787578) (lf 936856480001851440) (lf 303139)) (node (lf 516143) (lf 7084369465202851627036) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 990896930509520904) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3260753) (lf 936830091722620948) (lf 11476787339)) (node (lf 101166412513444) (lf 954842291477086224) (lf 8117477220718175928376) (lf 101166412513444)) (node (lf 8634058124478159274122) (lf 8043645199630836695080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 909817291058266148) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 756694357259911184) (lf 882795691481890852) (lf 5570453523)) (node (lf 92487031319406406334308386) (lf 7896071233846752313360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056162730178) (lf 981884780365135924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131065) (lf 936853738202202168) (lf 8121131065) (lf 8121131065))) (node (node (lf 51131384569877) (lf 954870333855924252) (lf 6936804525309719674918) (lf 51131384569877)) (node (lf 35737953542169) (lf 864791188308672536) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139091) (lf 7896161332227578953792) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 738665108900970504) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 7231970430594467725324) (lf 11074084997)) (node (lf 1026913085091496068) (lf 1080969474624847936) (lf 114356189265968) (lf 1026913085091496068)) (node (lf 9445602264933595545760) (lf 9150449837458353291292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274535) (lf 882810539720867852) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3473755) (lf 7748461254658811691028) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 8855139796094808195088) (lf 7453376421863937851452) (lf 8633913991695749628042)) (node (lf 44535523139655) (lf 8855419032465845207080) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 882796792805621798) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980732527781374738436) (lf 981874338628845584) (lf 801730900605157412) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 8043744265628499492880) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852499029) (lf 954876376337989684) (lf 7852499029) (lf 7852499029)) (node (lf 16980599027) (lf 891820484734795844) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682645) (lf 1116985077504344104) (lf 990883184466690086) (lf 121506840682645)) (node (lf 136351858475176) (lf 1080969471201902616) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 8043735292514105196622) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 74773770403848) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 936825695286984716) (lf 11208302727)) (node (lf 100617059360903) (lf 1135020366734786638) (lf 7674692309255023198258) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 9150566931048665137180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860028456) (lf 860278798225293332) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 9002893894868871446548) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 7084333429808762830864) (lf 7748542345840383574084) (lf 25841409253391)) (node (lf 1712209) (lf 7822239238048180518958) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 105014769811498) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159251) (lf 100066497314840) (lf 7305793448880598712356) (lf 12282159251)) (node (lf 93091568025198314593337364) (lf 963856087935844376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1135043453861691444) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050675216444) (lf 990900782491205702) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221207) (lf 1080971124630487086) (lf 9002857878166480322602) (lf 221207)) (node (lf 9224227824150620029098) (lf 1117024657037197336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248788689) (lf 9298122900026426048596) (lf 17248788689) (lf 17248788689)) (node (lf 3326217) (lf 6936642381429482881036) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 747674507178983436) (lf 1106053)) (node (lf 2214830097) (lf 138549404860468) (lf 101162049536048) (lf 2214830097)) (node (lf 12685107357) (lf 9150368772665060474908) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 860278797419986952) (lf 1990885) (lf 1990885))) (node (node (lf 11342520453) (lf 3391821) (lf 6936723450620822208532) (lf 11342520453)) (node (lf 31338833158153) (lf 1117024659922944112) (lf 846777891995222072) (lf 31338833158153)) (node (lf 13960249480) (lf 963862685005807656) (lf 13960249480) (lf 13960249480)) (node (lf 7584210991) (lf 860278799299035172) (lf 7584210991) (lf 7584210991))) (node (node (lf 114909770817673) (lf 3359103) (lf 7674593222366639472676) (lf 114909770817673)) (node (lf 62126769446953) (lf 8855256889685120040976) (lf 62126769446953) (lf 62126769446953)) (node (lf 102158438002440724053245970) (lf 9298086850338686091310) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 891810589130145842) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 138549404860440) (lf 1098968476817358884) (lf 14698127515)) (node (lf 1515577) (lf 1116988373152940056) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 9150539925943575281722) (lf 5839167513) (lf 5839167513)) (node (lf 1007711) (lf 5460866824533992112136) (lf 1007711) (lf 1007711)))) (node (node (node (lf 872488965) (lf 3227943) (lf 7305712370893166362636) (lf 872488965)) (node (lf 1351843) (lf 954870335869190202) (lf 1098986069003108400) (lf 1351843)) (node (lf 1564847) (lf 9150404801462079504412) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1098953083654496264) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3277139) (lf 6789203541226405904404) (lf 13624500363)) (node (lf 1400875) (lf 1116971880478343184) (lf 8117504242315940200504) (lf 1400875)) (node (lf 6241738821) (lf 7822347321140702724136) (lf 6241738821) (lf 6241738821)) (node (lf 62129454063665) (lf 990896932388569124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 107212047810576) (lf 945846087204601892) (lf 14161191059)) (node (lf 133603213631667) (lf 9298023783451228373008) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 864793387331960884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477940) (lf 882810542942093372) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85837127663781805736280084) (lf 1080953531236483100) (lf 7305757421183091310630) (lf 85837127663781805736280084)) (node (lf 66524279119897) (lf 1080963973643681816) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820241098) (lf 9298113881832055013440) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067577) (lf 9002749773083725561864) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 7748479264659274694668) (lf 11074183301)) (node (lf 56628540153895) (lf 1116999922857476160) (lf 120953259130928) (lf 56628540153895)) (node (lf 565315) (lf 8043708243428550230044) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 909804095509356556) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3514795) (lf 7231970434992514236436) (lf 5301723147)) (node (lf 12684976269) (lf 756683905725431824) (lf 7674755365147364638780) (lf 12684976269)) (node (lf 114912858300615) (lf 9298275998224501112872) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 990896932522786854) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 1116982327450206224) (lf 7305739405685070168100) (lf 117108525670547)) (node (lf 64324987412517) (lf 8855419019271705673744) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 1135020364117164084) (lf 7852433429) (lf 7852433429)) (node (lf 16846315739) (lf 945863680263340100) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 891806189405732906) (lf 103914386137229)) (node (lf 33539064487979) (lf 963883575726948376) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 8043744299713359953998) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 9002812823478508863496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 6125057704176870785044) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 981901280086278228) (lf 7748515314347014651954) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 9298275991627431346204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958123) (lf 860288693830090772) (lf 1958123) (lf 1958123))) (node (node (lf 26939175837705) (lf 3539313) (lf 8117477200926966628372) (lf 26939175837705)) (node (lf 96218744414351) (lf 8855220860888101011472) (lf 8117513256112264724548) (lf 96218744414351)) (node (lf 7583965201) (lf 9297978763947629002798) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 105015977410608) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 107214866432024) (lf 882795693897973796) (lf 14429905047)) (node (lf 65424633258007) (lf 92362466721816) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364884) (lf 9150449851752004452406) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980598973) (lf 1098987168514957382) (lf 16980598973) (lf 16980598973))) (node (node (lf 778263) (lf 1135014320159031342) (lf 828760191729549360) (lf 778263)) (node (lf 1548349) (lf 756690502795198492) (lf 1548349) (lf 1548349)) (node (lf 17181671632) (lf 9150566962934502342742) (lf 17181671632) (lf 17181671632)) (node (lf 3375377) (lf 7674512144379207122956) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 846753699786522636) (lf 1597573)) (node (lf 4362346513) (lf 954870335600754742) (lf 909830483788398640) (lf 4362346513)) (node (lf 16980123837) (lf 864776894657495068) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 860288693024784392) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3359055) (lf 7231889370199221420052) (lf 2885787659)) (node (lf 57728186064937) (lf 702640708586242064) (lf 7674728341350577111096) (lf 57728186064937)) (node (lf 7181393995) (lf 1134999473396023336) (lf 7181393995) (lf 7181393995)) (node (lf 16175194343) (lf 860285396368900132) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155233932) (lf 3473791) (lf 9002758795676143108132) (lf 936836693155233932)) (node (lf 11216124826914795094032) (lf 7822257235954015617040) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211795902611) (lf 9298122879135705120814) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 105015306682418) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 89620667072540) (lf 846767993437683750) (lf 14698111115)) (node (lf 66524279136309) (lf 105557411659800) (lf 66524279136309) (lf 66524279136309)) (node (lf 189121772027928) (lf 9150666026733141884986) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105595) (lf 6936606350433440595976) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 7231952416195958210572) (lf 1409392645)) (node (lf 1351717) (lf 1135009371618508858) (lf 1098987168514752560) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 8855274910680699322396) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2007269) (lf 738667311078342668) (lf 2007269) (lf 2007269))) (node (node (lf 1946263563) (lf 3539287) (lf 7674647256766074994708) (lf 1946263563)) (node (lf 10994736874783047434250) (lf 702640710196887568) (lf 990893080071340088) (lf 10994736874783047434250)) (node (lf 5436383245) (lf 9150512894450206359592) (lf 5436383245) (lf 5436383245)) (node (lf 16175194321) (lf 1098983323445657636) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 864780748316999696) (lf 6789203550022498926628) (lf 14161240211)) (node (lf 1089973376620322978) (lf 8855364976076177129488) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433491) (lf 1135009369000722484) (lf 7852433491) (lf 7852433491)) (node (lf 140754200477880) (lf 945860937725395004) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86322065875085) (lf 1134996726765027356) (lf 846767996390572070) (lf 86322065875085)) (node (lf 66524279021593) (lf 963872580610506776) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126020317460381850) (lf 9298122889031309770816) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658034753) (lf 6936723444023752441864) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3506487) (lf 7453367388276404027404) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 954876383787122766) (lf 7231952437086679138354) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 7896161312436369653788) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 945832893937762316) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731956871) (lf 3178857) (lf 7748479269057321205780) (lf 9731956871)) (node (lf 1548453) (lf 7822176171160722800656) (lf 9002920938456868274236) (lf 1548453)) (node (lf 131405666967695) (lf 927837185984856110) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 860285396771553322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558702747794) (lf 89620666875928) (lf 828752498369429540) (lf 116558702747794)) (node (lf 64325524332597) (lf 9298239956233342550032) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330785989) (lf 1135023662652096564) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 107759119622212) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 878307492130979886) (lf 6936804527508742930474) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 963886874261880856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 8855419053356566134862) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 9002839845076273135624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3178821) (lf 6789140490831622602772) (lf 1122313)) (node (lf 31338833174565) (lf 1135023667417153620) (lf 7748542335944778924082) (lf 31338833174565)) (node (lf 15503909063) (lf 7084333443002902364200) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 891817739512496148) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 3309941) (lf 8117513229723985657876) (lf 44533509398537)) (node (lf 855780147877691534) (lf 837748699420852240) (lf 9003002007648207601732) (lf 855780147877691534)) (node (lf 14027448465) (lf 9150422825756193669166) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 108864469516336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677893641) (lf 113260637044760) (lf 7674755351953225105444) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 954855485616750616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8855392018564662329398) (lf 1761367) (lf 1761367)) (node (lf 17249050813) (lf 114362027933776) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319063) (lf 107215269134388) (lf 909824986230177840) (lf 1319063)) (node (lf 33539064504349) (lf 8043537106642709839900) (lf 33539064504349) (lf 33539064504349)) (node (lf 17181573280) (lf 9298239996915272777818) (lf 17181573280) (lf 17181573280)) (node (lf 3490065) (lf 6125057699778824273932) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 936825693676109836) (lf 1597575)) (node (lf 12953329809) (lf 1080971125167358006) (lf 103361072824368) (lf 12953329809)) (node (lf 1564735) (lf 981870486713958428) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 891817738707189768) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3539279) (lf 846758097833033748) (lf 9597722763)) (node (lf 92919941079177) (lf 819734300642705424) (lf 9002893914660080746552) (lf 92919941079177)) (node (lf 1053962173398212802) (lf 9150422822457658785832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 882795693293994020) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 107215269134371) (lf 9002776810074652622884) (lf 1543675923)) (node (lf 63225610018867) (lf 9150422809263519252496) (lf 63225610018867) (lf 63225610018867)) (node (lf 133605361377491) (lf 9298276001523035996206) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 846777891391242296) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 864780749122306076) (lf 91266444820518) (lf 15944730714125)) (node (lf 31339772715033) (lf 119852807651352) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961290) (lf 8043708263219759530048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056439) (lf 666607514862911496) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 7748461250260765179916) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 111057654333488) (lf 88255274414891845003001860)) (node (lf 106115557171361) (lf 7822284264148849655836) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 860285394758287372) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246859) (lf 3277145) (lf 6936804515414115024916) (lf 10537246859)) (node (lf 15772016811) (lf 7600761199080276983824) (lf 7748515319844572790844) (lf 15772016811)) (node (lf 12249052440094292082700) (lf 9150539916047970631720) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7852679251) (lf 860285396503117862) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004497941) (lf 954852740864573456) (lf 7453286336677250744356) (lf 29139004497941)) (node (lf 33538930286643) (lf 8043735258429244735504) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 981890277923356724) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615723) (lf 105015977771068) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 837761900606865448) (lf 9002893904764476096550) (lf 121506572230797)) (node (lf 136902151184553) (lf 927847081589604376) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369947) (lf 9150666030031676768320) (lf 8389369947) (lf 8389369947)) (node (lf 17249050817) (lf 846751500763267080) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617434119) (lf 3440955) (lf 9002902897670079692812) (lf 2617434119)) (node (lf 96218610196615) (lf 1080977171206242382) (lf 828760194950823986) (lf 96218610196615)) (node (lf 1613893) (lf 9298113862040845713436) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1098983321835044876) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892706443) (lf 3309929) (lf 7453367392674450538516) (lf 13892706443)) (node (lf 1433647) (lf 9150341744470226436112) (lf 9003002003250161090620) (lf 1433647)) (node (lf 936862535504150670) (lf 1116988373152989230) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867061) (lf 882798991828877354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 95668450738200) (lf 7674692301558441803812) (lf 1237015)) (node (lf 33538661720085) (lf 85765396856856) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 1117012562409111604) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227619420) (lf 909835982755938374) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414155484147122316) (lf 963877534318641198) (lf 828755796904312874) (lf 8117414155484147122316)) (node (lf 138001394393267) (lf 981902372551442456) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 9298239990318203011150) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178761) (lf 9003001974662858768392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 7453223277486374420500) (lf 9739988966106397196292)) (node (lf 26940786663433) (lf 1117010366271782998) (lf 9002956961756329164850) (lf 26940786663433)) (node (lf 14027382981) (lf 8855220874082240544808) (lf 14027382981) (lf 14027382981)) (node (lf 1974507) (lf 936853735786283028) (lf 1974507) (lf 1974507))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 1098959680724336660) (lf 82209907429036952849072136)) (node (lf 8781505959233624260750) (lf 963849490866274320) (lf 936859780147445834) (lf 8781505959233624260750)) (node (lf 1712273) (lf 8043645202929371578414) (lf 1712273) (lf 1712273)) (node (lf 1135041812513980628) (lf 12818645040) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84626873552489231146975240) (lf 117653515821080) (lf 9002920925262728740900) (lf 84626873552489231146975240)) (node (lf 101717107859607) (lf 95661001654296) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 9150666024534118629430) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980353213) (lf 1098993770618060882) (lf 16980353213) (lf 16980353213))) (node (node (lf 1269903) (lf 117660831105076) (lf 1098976173398310960) (lf 1269903)) (node (lf 68723839311925) (lf 783712100559470620) (lf 68723839311925) (lf 68723839311925)) (node (lf 827459) (lf 12818645087) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 6936714439023520940044) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 8117306059743079727116) (lf 286725)) (node (lf 855771900466610318) (lf 136350381572148) (lf 936849882931986480) (lf 855771900466610318)) (node (lf 12953559227) (lf 7822203199355556839452) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342520455) (lf 3293511) (lf 9002749779680795328532) (lf 11342520455)) (node (lf 31339370061861) (lf 1080983770423492698) (lf 7453331383668640809016) (lf 31339370061861)) (node (lf 114362498449544) (lf 864783491727261736) (lf 114362498449544) (lf 114362498449544)) (node (lf 138554573144292) (lf 81370840555540) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 88520417976457) (lf 3473789) (lf 6936723459416915230756) (lf 88520417976457)) (node (lf 62126769446959) (lf 7084369458605781860368) (lf 1098993765584797778) (lf 62126769446959)) (node (lf 50033618214931) (lf 7896134300734210031662) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 882810542271004722) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 131954482479128) (lf 9002956954059747770404) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 954858784151683096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254360244374) (lf 9150449853951027707962) (lf 135254360244374) (lf 135254360244374)) (node (lf 1056863) (lf 1098999263142862940) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3326245) (lf 6789203536828359393292) (lf 1597587)) (node (lf 319523) (lf 878307492936286266) (lf 945863679390810160) (lf 319523)) (node (lf 1581247) (lf 7822239228152575868956) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 990866691188293640) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3342673) (lf 990873288056373268) (lf 13624270987)) (node (lf 92919873962120) (lf 963849490866044944) (lf 909828286778523704) (lf 92919873962120)) (node (lf 5436432453) (lf 8855301938875533361192) (lf 5436432453) (lf 5436432453)) (node (lf 1974385) (lf 936853736860024868) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 891802890870849572) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 8043645186436697161744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8043744303020015894674) (lf 1080963973643681844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 945860937456959544) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 7674674288259443916838) (lf 51131384569869)) (node (lf 66524816023605) (lf 927841584031383576) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 8043735284817523802176) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 6567779555349635563528) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 7305757406889440149516) (lf 13221568645)) (node (lf 1368103) (lf 1080971125838446656) (lf 1098992666072973360) (lf 1368103)) (node (lf 1153027620231151776) (lf 9298023790048298139676) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449927751) (lf 882782499154460684) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3490139) (lf 8117396136133673811988) (lf 1171471)) (node (lf 12684976293) (lf 9150287701274697891856) (lf 8117459208518689669180) (lf 12684976293)) (node (lf 100948774286038799349235726) (lf 9150566937645734903848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 891817740720455718) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840614172431630340) (lf 981891930814890000) (lf 9002812838871671652388) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 8855401004873196158992) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241820693) (lf 981897974504865844) (lf 6241820693) (lf 6241820693)) (node (lf 16980599019) (lf 909834889686761540) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638221) (lf 1134999476013858856) (lf 1098969576328986662) (lf 103914654638221)) (node (lf 1116998273120780456) (lf 1116998268757737496) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718556701) (lf 8855392031758801862734) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 1098953083654111240) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 9002947933666353479692) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 1135020368882270286) (lf 8117414167024857743410) (lf 6715398561535624495238)) (node (lf 1630279) (lf 9298140883638609985564) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 860280997248581652) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3457393) (lf 7453376399873705295892) (lf 1187857)) (node (lf 61026049810471) (lf 7600842263873569800208) (lf 909834883848290372) (lf 61026049810471)) (node (lf 7583965263) (lf 8043600166933097791534) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 1098983323848310826) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 100060054863896) (lf 7453367401470543560740) (lf 14429642899)) (node (lf 1499191) (lf 1080949679992307736) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 7822284278442500816950) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020102025498824769596) (lf 990900776048754758) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 221199) (lf 1116988376039227438) (lf 7305793452179133595690) (lf 221199)) (node (lf 9224227824150620029082) (lf 1135039055815114776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832771233) (lf 9150666041026793046100) (lf 14832771233) (lf 14832771233)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 747674510937079820) (lf 1138821)) (node (lf 4362346525) (lf 138551552344116) (lf 1098979471933243440) (lf 4362346525)) (node (lf 16980091067) (lf 9297942725255005323292) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 860280996443275272) (lf 1876163) (lf 1876163))) (node (node (lf 11342585993) (lf 3457357) (lf 9002758786880050085908) (lf 11342585993)) (node (lf 57728185999397) (lf 1117024662070427760) (lf 9002857885863061717048) (lf 57728185999397)) (node (lf 1663051) (lf 981877083783725096) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 860280998322323492) (lf 7449960527) (lf 7449960527))) (node (node (lf 720655664502898824) (lf 3383707) (lf 7748380198661611896868) (lf 720655664502898824)) (node (lf 62125695639569) (lf 9150404794865009737744) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438020455122562727954) (lf 8855392014166615818286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 909832140035276850) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 138551552344088) (lf 7231889380094826070054) (lf 12550627475)) (node (lf 35737953558581) (lf 1135002771930857496) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885273) (lf 9298113878533520130106) (lf 8120885273) (lf 8120885273)) (node (lf 974943) (lf 6051162634893771505672) (lf 974943) (lf 974943)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 7748434228663000907788) (lf 1409359877)) (node (lf 1368227) (lf 963877535123947578) (lf 909835981346619440) (lf 1368227)) (node (lf 1581121) (lf 9297978754052024352796) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 860268902083624972) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 6936777493816350752788) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 1134986279256260624) (lf 936849884542795832) (lf 32438747488267)) (node (lf 5033730061) (lf 7896134297435675148328) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323209296) (lf 990882084351082532) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 819744752043212816) (lf 990882084149395492) (lf 12013723795)) (node (lf 133602945163411) (lf 7822347307946563190800) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 954865381221548084) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 882808887433527356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736280076) (lf 1080971123422527516) (lf 7674692302657953431590) (lf 85837127663781805736280076)) (node (lf 35737953443865) (lf 1116992771199516696) (lf 35737953443865) (lf 35737953443865)) (node (lf 990912328639266970) (lf 8043744292016778559552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067569) (lf 747672308155727880) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 846753702739410956) (lf 13221666949)) (node (lf 30239724199943) (lf 1135012670153392192) (lf 1098999263142838320) (lf 30239724199943)) (node (lf 581699) (lf 8855364982673246896156) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 909832137485139980) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3162467) (lf 7305757411287486660628) (lf 5301723143)) (node (lf 1548459) (lf 6862945479326081286160) (lf 7748542341442337062972) (lf 1548459)) (node (lf 131405666967755) (lf 819750793317351470) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 105014501376038) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670533) (lf 1116999919636250640) (lf 7453313358275015016484) (lf 117108525670533)) (node (lf 64324987412501) (lf 9150566924451595370512) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 981901273039798324) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 990899682979577924) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 878301994572759086) (lf 1098971775351783466) (lf 121506572181645)) (node (lf 32439015923739) (lf 981897974504865816) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 8855401038958056620110) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 6936804508817045258248) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 6272631656766815633428) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1080980469741125716) (lf 9002893911361545863218) (lf 8486322024707295297670)) (node (lf 14430101703) (lf 783718697629237288) (lf 14430101703) (lf 14430101703)) (node (lf 2056427) (lf 860290892853379092) (lf 2056427) (lf 2056427))) (node (node (lf 44531361882121) (lf 3178869) (lf 909808495569223700) (lf 44531361882121)) (node (lf 131403384971431) (lf 9150368766067990708240) (lf 945863680867319876) (lf 131403384971431)) (node (lf 1513271052884099088) (lf 7084387489496965791790) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104933028053) (lf 103360468844592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870385950048390) (lf 105557411520536) (lf 9002893903664964468772) (lf 963870385950048390)) (node (lf 65424633159703) (lf 819747494782369816) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 9298023804341949300790) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249050869) (lf 111057654505546) (lf 17249050869) (lf 17249050869))) (node (node (lf 778255) (lf 100066497314868) (lf 846774590507466800) (lf 778255)) (node (lf 35738222026805) (lf 7084306414808068325404) (lf 35738222026805) (lf 35738222026805)) (node (lf 14765654176) (lf 9298140915524447191126) (lf 14765654176) (lf 14765654176)) (node (lf 3408145) (lf 7748299120674179547148) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 882782497342357516) (lf 1138823)) (node (lf 10805813393) (lf 963877534855512118) (lf 936852081955274800) (lf 10805813393)) (node (lf 139101174472861) (lf 927827290380206108) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 860290892048072712) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3408207) (lf 9002776801278559600660) (lf 5033271307)) (node (lf 57727649128457) (lf 756683904919994384) (lf 7748515317645549535288) (lf 57727649128457)) (node (lf 6107521035) (lf 7084369471799921393704) (lf 6107521035) (lf 6107521035)) (node (lf 16175194319) (lf 860288694903832612) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155233928) (lf 3506559) (lf 6567806592340562624548) (lf 936836693155233928)) (node (lf 1466419) (lf 7896044212248988041232) (lf 1466419) (lf 1466419)) (node (lf 133605361361107) (lf 8855419035764380090414) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 1098983324385181746) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 819744752848519196) (lf 882796790993518630) (lf 14698373275)) (node (lf 35737953558569) (lf 113254932578328) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248285167640) (lf 9298239979323086733370) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105591) (lf 7231754255613330292744) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7305739392490930634764) (lf 2483134469)) (node (lf 10773132748219717271556) (lf 1135014320964337722) (lf 936859778536783920) (lf 10773132748219717271556)) (node (lf 96718788228421268288241696) (lf 9150422815860589019164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876165) (lf 860278797688422412) (lf 1876165) (lf 1876165))) (node (node (lf 1946296333) (lf 3178841) (lf 7748434233061047418900) (lf 1946296333)) (node (lf 10994736881380117200906) (lf 6715317483540607893520) (lf 9003002001051137835064) (lf 10994736881380117200906)) (node (lf 6241787917) (lf 9298086847040151207976) (lf 6241787917) (lf 6241787917)) (node (lf 17248952529) (lf 1098968476817285156) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 6936777502612443775012) (lf 14161436819)) (node (lf 1089971177395601554) (lf 9150512881256066826256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704933397) (lf 927847081589604404) (lf 5704933397) (lf 5704933397)) (node (lf 140754200461496) (lf 945859282216828988) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 103914386186389) (lf 1135014318951071772) (lf 9002857875967457067046) (lf 103914386186389)) (node (lf 106115288719529) (lf 1080966172666970136) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 8855419045659984740416) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 747672311913824264) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7748515293456293724172) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 963883580894396494) (lf 7453313365971596410930) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 8043735265026314502172) (lf 1630403) (lf 1630403)) (node (lf 62129454243881) (lf 990868890211549196) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3211625) (lf 8117414150532183326740) (lf 11745239183)) (node (lf 1351821) (lf 7895963147455695224848) (lf 8117504244514963456060) (lf 1351821)) (node (lf 131405532717255) (lf 954858784151732270) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 860288695306485802) (lf 2007157) (lf 2007157))) (node (node (lf 116558232961156) (lf 107212852920344) (lf 9002839860469435924516) (lf 116558232961156)) (node (lf 31339638464533) (lf 9298275985030361579536) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206611) (lf 981902372551442484) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072701) (lf 1098986074036666436) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 927848737299611694) (lf 7231952432688632627242) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 1080980466318344216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 9150566958536455831630) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 7305757404690416893960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 6936714443421567451156) (lf 13745036271623)) (node (lf 22542605918217) (lf 981902379597906006) (lf 909824988243640370) (lf 22542605918217)) (node (lf 14430036103) (lf 7600842277067709333544) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 891794096455729172) (lf 16846250187) (lf 16846250187))) (node (node (lf 82208726765350394861289480) (lf 3252619) (lf 945837292588253204) (lf 82208726765350394861289480)) (node (lf 1071961176664260774) (lf 864770297587728400) (lf 1098986069003403332) (lf 1071961176664260774)) (node (lf 16174948559) (lf 9297996778346138517550) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863588) (lf 114362027737136) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3825410069) (lf 113262784528408) (lf 7748542328248197529636) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 1080956277062172696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151175) (lf 9150539923744552026166) (lf 5839151175) (lf 5839151175)) (node (lf 16980549853) (lf 990907373118521426) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319055) (lf 113260637044788) (lf 936846584397054000) (lf 1319055)) (node (lf 68723570860085) (lf 8855193845887406506012) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 738667307924226060) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 945832893065068556) (lf 1204363)) (node (lf 1319057) (lf 1116992774085738550) (lf 1098981670956531760) (lf 1319057)) (node (lf 532543) (lf 1080949679992504348) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 909832137216704520) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3178833) (lf 882786895388868628) (lf 10403029131)) (node (lf 101716168335497) (lf 837748699420622864) (lf 7453376419664914595896) (lf 101716168335497)) (node (lf 981897982089117834) (lf 7600923341861002149928) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 891817740586237988) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 89619861536784) (lf 801730896981262372) (lf 1812111379)) (node (lf 32439150206995) (lf 9297996761853464100880) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410953375891) (lf 837769590141796404) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147497) (lf 882810542673657912) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888187405) (lf 878307490923020316) (lf 1098969576328527910) (lf 18143888187405)) (node (lf 66524279136297) (lf 131948911951896) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 8855365002464456196160) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056431) (lf 6567707497755597504520) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 8117396131735627300876) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 963877535526600768) (lf 1098989367538040880) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 7896071240443822080028) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 801717705861644300) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940485) (lf 3342681) (lf 7231952420594004721684) (lf 9731940485)) (node (lf 12550758539) (lf 7822122127965194256400) (lf 8117450201319434911804) (lf 12550758539)) (node (lf 1495245659191197708) (lf 9298113868637915480104) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7852679219) (lf 860288695038050342) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 954870333050617872) (lf 7674647265562168016932) (lf 46731190542357)) (node (lf 31339638579237) (lf 8855391997673941401616) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 1080969471201902644) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 1098983325056270396) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 864783498371137576) (lf 909818391173873702) (lf 121508719730843)) (node (lf 105565532897448) (lf 954868679756480536) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241869853) (lf 9298239982621621616704) (lf 6241869853) (lf 6241869853)) (node (lf 17249018097) (lf 882780298319101960) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 7674755338759085572108) (lf 4765048839)) (node (lf 127005338443943) (lf 1080977173353726030) (lf 9002839868166017318962) (lf 127005338443943)) (node (lf 6778691653) (lf 8043744272225569259548) (lf 6778691653) (lf 6778691653)) (node (lf 108807751488355205487820840) (lf 1098955282677751820) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222791) (lf 3342697) (lf 7748515297854340235284) (lf 11745222791)) (node (lf 26941189349415) (lf 9297915697060171284496) (lf 1098981670956892220) (lf 26941189349415)) (node (lf 1071971074416656526) (lf 1135002771930906670) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528305913909) (lf 891817740988891178) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691192343) (lf 10939170840) (lf 8117414159328276348964) (lf 3691192343)) (node (lf 64325524299813) (lf 864776894657298456) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319253) (lf 1135026961187029044) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020102025499227619388) (lf 936857586962661446) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414157133615890572) (lf 981880387217866798) (lf 7305757423382114566186) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 1117010363385823256) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 9298276019115222040654) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 6051198665889813790732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3162439) (lf 7674584206371291693076) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 1117010368419266646) (lf 9003001997752602951730) (lf 57727649128487)) (node (lf 13356277897) (lf 9150368779262130241576) (lf 13356277897) (lf 13356277897)) (node (lf 2072811) (lf 945860935041040404) (lf 2072811) (lf 2072811))) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 6272640672762163413028) (lf 82209907429036952849055752)) (node (lf 35737416622121) (lf 981863889644191760) (lf 945866979402203210) (lf 35737416622121)) (node (lf 16174948497) (lf 8855301942174068244526) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982748884) (lf 134153237332016) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1269787) (lf 117658683621400) (lf 936838889426518052) (lf 1269787)) (node (lf 135802102669479) (lf 819750793317302296) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9298239977124063477814) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 1098993765584724050) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564827) (lf 119857706909748) (lf 846777889042399280) (lf 1564827)) (node (lf 68723839311901) (lf 6715398554930970476572) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 134153237332063) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 7231862344203410636812) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 738667311682322444) (lf 155655)) (node (lf 1318945) (lf 136347495456820) (lf 945857082320945200) (lf 1318945)) (node (lf 106115557187741) (lf 8043564128240474112028) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 860277697908342792) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3342663) (lf 747678905225494548) (lf 92918464454789)) (node (lf 26940786647049) (lf 1117012567442522202) (lf 7674692312553558081592) (lf 26940786647049)) (node (lf 13289160840) (lf 927833887449972776) (lf 13289160840) (lf 13289160840)) (node (lf 1957999) (lf 1098983322371915796) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 3506557) (lf 7231871364596804927524) (lf 114908697043081)) (node (lf 62125695688721) (lf 7822239221555506102288) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222141603906) (lf 8043708253324154880046) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 882803389875388466) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 136350381572120) (lf 990882084955062308) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 963865983540641816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 9298023806540972556346) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007735) (lf 134153237332072) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 6936777489418304241676) (lf 7158066364012550996100)) (node (lf 352291) (lf 927843788759089210) (lf 990899676335603760) (lf 352291)) (node (lf 1564859) (lf 8043600157037493141532) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 105012488110088) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3162451) (lf 81370840170516) (lf 11476885643)) (node (lf 101166412513416) (lf 981863889643962384) (lf 9002920936257845018680) (lf 101166412513416)) (node (lf 6241787979) (lf 9150449844055423057960) (lf 6241787979) (lf 6241787979)) (node (lf 62129856913457) (lf 945860936114782244) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 878297594512916496) (lf 909817289648767012) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 8855301925681393827856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929188018558074372242) (lf 1116992771199516724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 105015709335608) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85835946946058649289785356) (lf 981874339434151964) (lf 828753597881057318) (lf 85835946946058649289785356)) (node (lf 31339638497305) (lf 954863182198259736) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139083) (lf 8855392024062220468288) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058960071049406) (lf 6789140484234552836104) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 7453331359479384997900) (lf 10000375941)) (node (lf 30239724216359) (lf 1116998268757737507) (lf 990907372917112880) (lf 30239724216359)) (node (lf 1153027620231119008) (lf 7822347314543632957468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 891817738975625228) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3539291) (lf 828743702276407316) (lf 3154255887)) (node (lf 11476967565) (lf 9297861653864642740240) (lf 891816087292264508) (lf 11476967565)) (node (lf 100949364644900102929465358) (lf 9150666016837537234984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 909832139229970470) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 1080953530431176720) (lf 6936804524210208047140) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 9150548910053085855760) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852433477) (lf 1080977167783411764) (lf 7852433477) (lf 7852433477)) (node (lf 16980599003) (lf 936856487451033668) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682637) (lf 95668450787374) (lf 828755793683021866) (lf 121506840682637)) (node (lf 136352328261800) (lf 1135012667535654936) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389369885) (lf 9150539936938691559502) (lf 8389369885) (lf 8389369885)) (node (lf 2105537) (lf 6789203534629336137736) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 9002956940865608237068) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 963886879429279828) (lf 9002857882564526833714) (lf 8486322024707362447522)) (node (lf 12027736550504854511682) (lf 9150666010240467468316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960491) (lf 105013292957716) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 3482023) (lf 9002902902068126203924) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 7822203192758487072784) (lf 9002920942854914785348) (lf 91277957943850287122169870)) (node (lf 5436465169) (lf 8855256906177794457646) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 1098971775352168490) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 107214597963800) (lf 7748515306650433257508) (lf 12282159239)) (node (lf 31339772796967) (lf 1116978477548142616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 8043645207327418089526) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599029) (lf 108864469794886) (lf 16980599029) (lf 16980599029))) (node (node (lf 778267) (lf 1116999921649516590) (lf 882798992432857130) (lf 778267)) (node (lf 9224227824150619963546) (lf 1135043453861691416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248788641) (lf 9298239993616737894484) (lf 17248788641) (lf 17248788641)) (node (lf 3195149) (lf 7305577262904345001996) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 801717702841729036) (lf 1204357)) (node (lf 2214797329) (lf 864791194952532022) (lf 882808885621522480) (lf 2214797329)) (node (lf 139100906021021) (lf 819740897712701468) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 105012487651336) (lf 1876131) (lf 1876131))) (node (node (lf 756683911430455428) (lf 3490125) (lf 6567806583544469602324) (lf 756683911430455428)) (node (lf 57727112224777) (lf 1135039058432458864) (lf 7305793459875714990136) (lf 57727112224777)) (node (lf 6107553867) (lf 1080956277062271016) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 105014366699556) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674566190327676371080) (lf 3408255) (lf 8117315080136474017828) (lf 7674566190327676371080)) (node (lf 62126769446929) (lf 9297978747454954586128) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410953392339) (lf 9298113871936450363438) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 945860937054306354) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 756694358065217564) (lf 801731996492890150) (lf 14698111123)) (node (lf 31339772813353) (lf 100059182432280) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120868889) (lf 8855419042361449857082) (lf 8120868889) (lf 8120868889)) (node (lf 909407) (lf 6567671468958578475016) (lf 909407) (lf 909407)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 9002812825677532119052) (lf 2483101701)) (node (lf 1400995) (lf 1080966176089964602) (lf 936857579513495600) (lf 1400995)) (node (lf 35738222010417) (lf 7084387479601361141788) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 666609717040283660) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3342675) (lf 7231925398996240449556) (lf 1155085)) (node (lf 10994520702000933650442) (lf 6198808649475800924176) (lf 9002947957855609290808) (lf 10994520702000933650442)) (node (lf 6241738765) (lf 8043708250025619996712) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323209264) (lf 105014367158308) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161207443) (lf 878301992559493136) (lf 90166933192740) (lf 14161207443)) (node (lf 133603213598867) (lf 7896134284241535614992) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820755) (lf 1080966172666970164) (lf 6241820755) (lf 6241820755)) (node (lf 1153058410315284664) (lf 891817742196850748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663780156267462668) (lf 1116982328255512604) (lf 7748479278952925855782) (lf 85837127663780156267462668)) (node (lf 66524816023593) (lf 1135007169977434136) (lf 66524816023593) (lf 66524816023593)) (node (lf 1126020867820241050) (lf 8855401031261475225664) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067521) (lf 6567788562548890320904) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 9002857861673805905932) (lf 13221798021)) (node (lf 56628540203047) (lf 1135014321366990912) (lf 134148204068912) (lf 56628540203047)) (node (lf 614467) (lf 9150512887853136592924) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 909804096918732812) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3309923) (lf 7453331363877431509012) (lf 5301985295)) (node (lf 1400973) (lf 7084306408210998558736) (lf 8117477222917199183932) (lf 1400973)) (node (lf 114912858300559) (lf 837765192095268910) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 1098983323579875366) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 1134996725959720976) (lf 7674674287159932289060) (lf 85771907383428)) (node (lf 33538930286629) (lf 9298140877041540218896) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 1080980466318344244) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 990899676537126980) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730837) (lf 837765199141748782) (lf 6936777505910978658346) (lf 121508719730837)) (node (lf 94902964506261946789871642) (lf 1117005965339246616) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 9150548944137946316878) (lf 139103053766869) (lf 139103053766869)) (node (lf 3219847) (lf 7674674271766769500168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 738671705970737172) (lf 13356032135)) (node (lf 1384489) (lf 1080980471888609364) (lf 7453376416366379712562) (lf 1384489)) (node (lf 15503843527) (lf 6715398561528040243240) (lf 15503843527) (lf 15503843527)) (node (lf 1925323) (lf 882810540257738772) (lf 1925323) (lf 1925323))) (node (node (lf 26940249612301) (lf 3195253) (lf 9002920916466635718676) (lf 26940249612301)) (node (lf 131403384971407) (lf 9297942718657935556624) (lf 9002956971651933814852) (lf 131403384971407)) (node (lf 1712335) (lf 7822257252446690033710) (lf 1712335) (lf 1712335)) (node (lf 136905641205973) (lf 107764957872176) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 31337759301653) (lf 105564055535640) (lf 7453376408669798318116) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 864783491727163416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 9150512902146787754038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719069) (lf 1098989372571549770) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 102265520603188) (lf 882803388063301680) (lf 86441664369572614215221262)) (node (lf 35738222026781) (lf 7600815248872875294748) (lf 35738222026781) (lf 35738222026781)) (node (lf 17181671584) (lf 9150666042126304673878) (lf 17181671584) (lf 17181671584)) (node (lf 3440913) (lf 666609717644263436) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 891789696731316236) (lf 1204359)) (node (lf 12953329821) (lf 981891933365026870) (lf 945859281344233520) (lf 12953329821)) (node (lf 16980091037) (lf 954848888547082268) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 882810539452432392) (lf 1892515) (lf 1892515))) (node (node (lf 2885902347) (lf 3457359) (lf 801722100888240148) (lf 2885902347)) (node (lf 57728185999369) (lf 783705503086870544) (lf 8117450199120411656248) (lf 57728185999369)) (node (lf 129207314800843) (lf 9150404808059149271080) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 860290893927120932) (lf 16175194287) (lf 16175194287))) (node (node (lf 936836693155217544) (lf 3539327) (lf 6936741473815424745508) (lf 936836693155217544)) (node (lf 32439284441139) (lf 8043618164838932889616) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410819158163) (lf 9150666020136072118318) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 1098976173398679602) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 878301993364799516) (lf 909818389160394790) (lf 8043618171440365453450)) (node (lf 35737953558553) (lf 116553870114840) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 7822347334334842257472) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 9002641686692668473352) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 7453313345080875483148) (lf 4630618117)) (node (lf 10773348927599102173218) (lf 927847087293972544) (lf 945866977925742640) (lf 10773348927599102173218)) (node (lf 96718788228421268288176160) (lf 9297996768450533867548) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876133) (lf 860280996711710732) (lf 1876133) (lf 1876133))) (node (node (lf 9887580933094851559428) (lf 3211609) (lf 801722104512135188) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 6862891436130552741904) (lf 1098979471933636664) (lf 12550791339)) (node (lf 6241689613) (lf 7896161319033439420456) (lf 6241689613) (lf 6241689613)) (node (lf 140753663541456) (lf 860280998456541222) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 7231925407792333471780) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 9298086833846011674640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 954868679756480564) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 990896933999181884) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 783718705078321192) (lf 7748515307749944885286) (lf 121506572230805)) (node (lf 136902151184567) (lf 1116994970222805016) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 9150566950839874437184) (lf 6241869909) (lf 6241869909)) (node (lf 17249050873) (lf 801715503818473480) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 882782499758440460) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 963883583041880142) (lf 7674674294856513683506) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8855392004271011168284) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 105012756545548) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13892722831) (lf 3228009) (lf 9002857866071852417044) (lf 13892722831)) (node (lf 1548429) (lf 8043537100045640073232) (lf 9002947960054632546364) (lf 1548429)) (node (lf 113813078204559) (lf 981880382318608430) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415253) (lf 860290894329774122) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954848892909928580) (lf 92369915805720) (lf 7231970443788607258660) (lf 954848892909928580)) (node (lf 64325255864357) (lf 756690501989793816) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330785941) (lf 1117010363385823284) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727731888189) (lf 1098986069003329604) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414157133615939732) (lf 954870335063883822) (lf 7305739408983605051434) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 1117009263874179096) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 9298140911126400680014) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 7674692286165279014920) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 7231862348601457147924) (lf 13745036271621)) (node (lf 57727112241189) (lf 1080981569252753494) (lf 9002920932959310135346) (lf 57727112241189)) (node (lf 127008023109831) (lf 7822203205952626606120) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 909832138022010900) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 9002956945263654748180) (lf 82209907356971112272592904)) (node (lf 1071961176664260750) (lf 927820693310439440) (lf 9002920943954426413126) (lf 1071961176664260750)) (node (lf 14027448465) (lf 7822284274044454305838) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 115455096930352) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2214797321) (lf 116559171977240) (lf 8117477209723059650596) (lf 2214797321)) (node (lf 101717107957927) (lf 1116985074618007576) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 8855419040162426601526) (lf 5839151127) (lf 5839151127)) (node (lf 16980549821) (lf 115461539561554) (lf 16980549821) (lf 16980549821))) (node (node (lf 1564833) (lf 116559171977268) (lf 945853783786012720) (lf 1564833)) (node (lf 68723570860061) (lf 9150341751067296202780) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 105014367084580) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 6567779557548658819084) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 990868890009862156) (lf 1335435)) (node (lf 1581217) (lf 1116999922186387510) (lf 891820483057057840) (lf 1581217)) (node (lf 516155) (lf 1116978477548339228) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 945860934235734024) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3211601) (lf 891794094777827348) (lf 11476770955)) (node (lf 101716168319113) (lf 864770297587499024) (lf 7674755362948341383224) (lf 101716168319113)) (node (lf 1053955576127045770) (lf 7822284270745919422504) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 891802892548751396) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 107212047581200) (lf 828752495148138532) (lf 3422724115)) (node (lf 32439284424723) (lf 7600923328666862616592) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 864791188308672564) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131113) (lf 882806688410271800) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537050976269) (lf 927831143905607708) (lf 6936777503711955402790) (lf 33537050976269)) (node (lf 66524279136281) (lf 136347495333912) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 9150512907644345892928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 9002677715489687502856) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3244337) (lf 828739304229896204) (lf 9463472261)) (node (lf 11342749829) (lf 981890282822516800) (lf 945870276460675120) (lf 11342749829)) (node (lf 869299194305118368) (lf 8043645193033766928412) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 860288693293219852) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3359067) (lf 7453313349478921994260) (lf 10537279629)) (node (lf 15772115115) (lf 7895909104260166680592) (lf 882808888037507132) (lf 15772115115)) (node (lf 1495245659191148556) (lf 8043744278822639026216) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7718199347) (lf 860290894061338662) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801155093) (lf 963859940119330832) (lf 7748434241857140441124) (lf 46732801155093)) (node (lf 31339638579221) (lf 9150539902853831098384) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 1116998268757737524) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 1098981670956818492) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 963877533915988008) (lf 936839988938145830) (lf 88521223348365)) (node (lf 1116998273120780456) (lf 963875879145439256) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605853) (lf 9298276011418640646208) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105593) (lf 936823494652854280) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 7748542315054057996300) (lf 9597689991)) (node (lf 100616656707719) (lf 1117005968225271886) (lf 7231970451485188653106) (lf 100616656707719)) (node (lf 11953940565910645915652) (lf 8855401011470265925660) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 860277698713649172) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892706439) (lf 3285391) (lf 8117450179329202356244) (lf 13892706439)) (node (lf 26941189349391) (lf 783705503489703952) (lf 7453376426261984362564) (lf 26941189349391)) (node (lf 1071971074416623758) (lf 6863008546213539004462) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727329169461) (lf 909832139498405930) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838675991) (lf 13086654488) (lf 846766896878944292) (lf 5838675991)) (node (lf 64325524299797) (lf 927827290380009496) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206597) (lf 1117024657037197364) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 945864786217418822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 981891932828155950) (lf 7674692304856976687146) (lf 270363)) (node (lf 138001260044443) (lf 1117012562409111576) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 8043744303011894837332) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 666609713886167052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098481635332) (lf 3211591) (lf 7748371182666264117268) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 1135024764781297750) (lf 1098976173398753330) (lf 31338833174537)) (node (lf 14027382921) (lf 9297942731852075089960) (lf 14027382921) (lf 14027382921)) (node (lf 1974501) (lf 945837291984273428) (lf 1974501) (lf 1974501))) (node (node (lf 79724190736521) (lf 3391869) (lf 747687701318516772) (lf 79724190736521)) (node (lf 26941189333009) (lf 1080943082922737680) (lf 9002956974950468698186) (lf 26941189333009)) (node (lf 16174948497) (lf 9150449847353957941294) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 134148203995184) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 117660831105048) (lf 9002947946860493013028) (lf 3959660571)) (node (lf 135801968418983) (lf 837765192095219736) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360342726) (lf 7600923351756606799930) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056891) (lf 120959097700444) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 119859854393396) (lf 882806686598234160) (lf 1237135)) (node (lf 68723570810909) (lf 6862972507520915324956) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 860264503768612872) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 7305649320498383061004) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 9002749775282748817420) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 136352529055796) (lf 990893079265738800) (lf 2214830105)) (node (lf 139101174472891) (lf 8855220867485170778140) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 738665112055087112) (lf 1925349) (lf 1925349))) (node (node (lf 9731907717) (lf 3375437) (lf 6567788569145960087572) (lf 9731907717)) (node (lf 57727649128485) (lf 1135026965952036954) (lf 8117414170323392626744) (lf 57727649128485)) (node (lf 13960265864) (lf 954855485616848936) (lf 13960265864) (lf 13960265864)) (node (lf 7584211023) (lf 1098959680724262932) (lf 7584211023) (lf 7584211023))) (node (node (lf 114909770817677) (lf 3539325) (lf 7453232293481722200100) (lf 114909770817677)) (node (lf 35737416572945) (lf 8043600150440423374864) (lf 35737416572945) (lf 35737416572945)) (node (lf 102157552558725185994768402) (lf 9150512897748741242926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 891817741525762098) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 136352529055768) (lf 9003001990056021557284) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 1080959575597105176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885333) (lf 8855392020763685584954) (lf 8120885333) (lf 8120885333)) (node (lf 1007727) (lf 134148204068959) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3211559) (lf 7231925394598193938444) (lf 1089541)) (node (lf 417827) (lf 954865386523361338) (lf 107759119401008) (lf 417827)) (node (lf 1564855) (lf 8855256896282189807644) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1098983321566609416) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624369291) (lf 3195219) (lf 1098959680723877908) (lf 13624369291)) (node (lf 101166412497032) (lf 1080943082922508304) (lf 7748569360841078079544) (lf 101166412497032)) (node (lf 5436432397) (lf 9298023796645367906344) (lf 5436432397) (lf 5436432397)) (node (lf 70926084153393) (lf 945846088077295652) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12013707411) (lf 89619861766160) (lf 936838887815643172) (lf 12013707411)) (node (lf 102816619585683) (lf 9150449830861283524624) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 1135007169977434164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956283577) (lf 1098983324787834936) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127537679366701088780) (lf 981891931620196380) (lf 7231970444888118886438) (lf 85837127537679366701088780)) (node (lf 66524279119913) (lf 981884780365135896) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733373595) (lf 9150539929242110165056) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 738665112659066888) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 7674692288364302270476) (lf 13221601413)) (node (lf 30239321546759) (lf 1116998271643877440) (lf 1098993765584617520) (lf 30239321546759)) (node (lf 1597507) (lf 7896134290838605381660) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3318163) (lf 9002839851673342902292) (lf 5301739535)) (node (lf 1400997) (lf 6420223621556246741008) (lf 9002902924058358759484) (lf 1400997)) (node (lf 100949364644900102929432590) (lf 9298239969427482083368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 945860936248999974) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237060) (lf 1080971122617221136) (lf 7231952429390097743908) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 9298122862643030704144) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 1117005965339246644) (lf 5704818709) (lf 5704818709)) (node (lf 16980598971) (lf 945863686705791044) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719763613) (lf 107214061076526) (lf 846770192460939306) (lf 121508719763613)) (node (lf 1531963) (lf 954876376337989656) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 9298113889528636407886) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 6936777487219280986120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 9003001976861882023948) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 963886881576763476) (lf 7305793456577180106802) (lf 8486285992611741450374)) (node (lf 12027736546106338197510) (lf 9298239962830412316700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 860285395295158292) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 3506545) (lf 7748542319452104507412) (lf 26939175854089)) (node (lf 91277957943850287122137102) (lf 7895990169053459496976) (lf 9002947964452679057476) (lf 91277957943850287122137102)) (node (lf 62127843434513) (lf 9150404811357684154414) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576213) (lf 105015708942384) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 102259078152216) (lf 8117450188125295378468) (lf 14429642887)) (node (lf 30239992635415) (lf 783718697226534936) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 8855301946572114755638) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599005) (lf 1098987173548294214) (lf 16980599005) (lf 16980599005))) (node (node (lf 188431) (lf 1135002774548742190) (lf 9002893906963499352106) (lf 188431)) (node (lf 9224227823600260169882) (lf 6420223628153316507676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248690337) (lf 8855419057754612645974) (lf 17248690337) (lf 17248690337)) (node (lf 3293453) (lf 7453151215494289850380) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 828739301008605196) (lf 1335429)) (node (lf 4362346521) (lf 878307492667850806) (lf 891816085010481200) (lf 4362346521)) (node (lf 12953559197) (lf 837755296490618908) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 860285394489851912) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3539277) (lf 6936741465019331723284) (lf 1138699)) (node (lf 31339370061833) (lf 1135043458626453624) (lf 7453367412465659838520) (lf 31339370061833)) (node (lf 7181295691) (lf 1116985074618105896) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 90166329212964) (lf 16175194347) (lf 16175194347))) (node (node (lf 936828446616682632) (lf 3441023) (lf 747687705076613156) (lf 936828446616682632)) (node (lf 11215908654132681310224) (lf 7084387473004291375120) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605092925651) (lf 8855401021365870575662) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 990896933328093234) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 783715955829489692) (lf 828753594659766310) (lf 12550627467)) (node (lf 31339772813337) (lf 102258474123288) (lf 31339772813337) (lf 31339772813337)) (node (lf 189124053745748) (lf 9150566947541339553850) (lf 189124053745748) (lf 189124053745748)) (node (lf 115457138689183988937637950) (lf 6789032397843495747592) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 6936804511016068513804) (lf 4630585349)) (node (lf 1466531) (lf 1116999922454822970) (lf 990900775847247920) (lf 1466531)) (node (lf 96716463925156082222497824) (lf 7822257242551085383708) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 860277698176778252) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957195) (lf 3424599) (lf 7305712375291212873748) (lf 1140957195)) (node (lf 10994736881380318601250) (lf 6420169578360718196752) (lf 9002956965054864048184) (lf 10994736881380318601250)) (node (lf 6241787973) (lf 8855364989270316662824) (lf 6241787973) (lf 6241787973)) (node (lf 13577380161132323012656) (lf 90166933577764) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 1098968476816900132) (lf 12013756563)) (node (lf 837769598262853778) (lf 8043708236831480463376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933445) (lf 1116994970222805044) (lf 5704933445) (lf 5704933445)) (node (lf 136905708437688) (lf 909830485197799484) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85837127663781805736230924) (lf 1116999920441557020) (lf 8117414160427787976742) (lf 85837127663781805736230924)) (node (lf 66524816023577) (lf 954865381221548056) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126020867820175514) (lf 9150548936441364922432) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658034801) (lf 6789149491433807593480) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7305793435686459179020) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 954876381639639118) (lf 6936804531906789441586) (lf 88858040197222780681601030)) (node (lf 680003) (lf 9298086840443081441308) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 945860934504169484) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3342691) (lf 7674692292762348781588) (lf 9731956875)) (node (lf 12684927117) (lf 7600815242275805528080) (lf 909830485801779260) (lf 12684927117)) (node (lf 131405666967751) (lf 864786790262145070) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 1098969576328912934) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 1135014318145765392) (lf 8117396144929766834212) (lf 954848892909928580)) (node (lf 33538930286613) (lf 9150666003643397701648) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 1117009263874179124) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 107764958167108) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 864786796906020910) (lf 9002812842170206535722) (lf 121508719730829)) (node (lf 94905178124558541550665770) (lf 1135020364117164056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455517) (lf 9298122896727891165262) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260675) (lf 828737105206640648) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 6567779561946705330196) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 1117009268907638868) (lf 9002902918560800620594) (lf 26940786663461)) (node (lf 13893165191) (lf 6862972514117985091624) (lf 13893165191) (lf 13893165191)) (node (lf 1925291) (lf 882786897200971796) (lf 1925291) (lf 1925291))) (node (node (lf 44533509398541) (lf 3277173) (lf 9002947938064399990804) (lf 44533509398541)) (node (lf 131403384938639) (lf 819734300642934800) (lf 990899677141106756) (lf 131403384938639)) (node (lf 16174948559) (lf 8043618181331607306286) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 107758515421232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 18143619751945) (lf 107215269134360) (lf 9002902910864219226148) (lf 18143619751945)) (node (lf 93696104730989123407855654) (lf 927833887449874456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 9298086854736732602422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249050845) (lf 1098989367538212938) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319067) (lf 105564055535668) (lf 891810587452260400) (lf 1319067)) (node (lf 68723839311931) (lf 7822176177757792567324) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752254009504) (lf 9298239994716249522262) (lf 140752254009504) (lf 140752254009504)) (node (lf 3457297) (lf 9002677717688710758412) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 909804095509233676) (lf 1335431)) (node (lf 1319069) (lf 1080963977066709046) (lf 990895278289027120) (lf 1319069)) (node (lf 1135012671898730652) (lf 963856087936040988) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 882780300131205128) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3490127) (lf 828743699055116308) (lf 5033517067)) (node (lf 101716168335525) (lf 79168327057424) (lf 882806689014251576) (lf 101716168335525)) (node (lf 129207314768011) (lf 8855274917277769089064) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 882810541331480612) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 95668450910254) (lf 765702103586127908) (lf 1204243)) (node (lf 30240126951443) (lf 8855274904083629555728) (lf 30240126951443) (lf 30240126951443)) (node (lf 133604958691475) (lf 9298239972726016966702) (lf 133604958691475) (lf 133604958691475)) (node (lf 9150697582724241866934) (lf 860290895269298232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 837759151358033948) (lf 936839987327270950) (lf 1286173)) (node (lf 66524816023607) (lf 117653515960344) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 7896134310629814681664) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 6051198663690790535176) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 7674674273965792755724) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 927848738507571264) (lf 990902974870536240) (lf 10773348921001831055364)) (node (lf 96718788228421268019740704) (lf 7600923335263932383260) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 105012756086796) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940491) (lf 3227993) (lf 9002812830075578630164) (lf 9731940491)) (node (lf 11745452171) (lf 7084252365015470014480) (lf 7305793462074738245692) (lf 11745452171)) (node (lf 1495245659191197764) (lf 8855392010868080934952) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 1990771) (lf 105014500917286) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 927848735286345744) (lf 7305712384087305895972) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7896161305839299887120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 963875879145439284) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615731) (lf 990895278490615868) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186381) (lf 819747502097350696) (lf 882796793409601574) (lf 103914386186381)) (node (lf 136901614297257) (lf 1135009369000722456) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 9298140903429819285568) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105597) (lf 828737101985349640) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 9002893890470824935436) (lf 2617368583)) (node (lf 100617059377319) (lf 981897979403911246) (lf 8117396152626348228658) (lf 100617059377319)) (node (lf 1728707) (lf 9150539909450900865052) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 76972794044428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 3260777) (lf 7305793440084505690132) (lf 11745222795)) (node (lf 103365502861452) (lf 8855193839290336739344) (lf 8117513251714218213436) (lf 103365502861452)) (node (lf 1071971074416656582) (lf 1080959575597154350) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727597867093) (lf 882810541734133802) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747780) (lf 95660598911000) (lf 7453331372673524531236) (lf 116558702747780)) (node (lf 64325255864341) (lf 783712100156669976) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 1080983764853276724) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329235005) (lf 909835989198389318) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 963865988708352046) (lf 7674674290458467172394) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 1135023662652096536) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053717661) (lf 9150666037728258162766) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326211) (lf 9002893888271801679880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 7305649324896429572116) (lf 22541666230281)) (node (lf 31339370061863) (lf 1080981571400237142) (lf 9002947954557074407474) (lf 31339370061863)) (node (lf 8486466157489704943750) (lf 7895990182247599030312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 909808494965243924) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 9003001981259928535060) (lf 82209907429036952849072140)) (node (lf 1071961176664227982) (lf 954842291477315600) (lf 7748569370736682729546) (lf 1071961176664227982)) (node (lf 1974481) (lf 7896071250339426730030) (lf 1974481) (lf 1974481)) (node (lf 1117027414004498644) (lf 120952655151152) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3825410057) (lf 116561319460888) (lf 909817291662245924) (lf 3825410057)) (node (lf 135802102669491) (lf 1134999473395925016) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 9298140897932261146678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664395965) (lf 115455701016658) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269911) (lf 116561319460916) (lf 97863514603568) (lf 1269911)) (node (lf 35738221977629) (lf 9297915703657241051164) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 107764958093380) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 6789140486433576091660) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597579) (lf 3260709) (lf 76972793659404) (lf 1597579)) (node (lf 1335331) (lf 1135014320695902262) (lf 909834881834975280) (lf 1335331)) (node (lf 516151) (lf 1134992876326256668) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 945830694914506760) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3244369) (lf 909808493555744788) (lf 13624254603)) (node (lf 828755251310133384) (lf 927820693310210064) (lf 7748542339243313807416) (lf 828755251310133384)) (node (lf 1053962173196812426) (lf 7896071247040891846696) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 909832139095752740) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 846766893926055972) (lf 5570207763)) (node (lf 63225878470707) (lf 7822284257551779889168) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361344659) (lf 954863182198259764) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 891817741928415288) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 927848736091652124) (lf 801732000116785190) (lf 51129237020685)) (node (lf 35737953542185) (lf 138546787024920) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 9298086860234290741312) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 6125057697579801018376) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 9002839847275296391180) (lf 10000343173)) (node (lf 15369314469) (lf 981891934036115520) (lf 990906273405468720) (lf 15369314469)) (node (lf 1153027620231151800) (lf 8855301932278463594524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 860290892316508172) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246853) (lf 3391835) (lf 7674674278363839266836) (lf 10537246853)) (node (lf 102816082649227) (lf 8043483056850111528976) (lf 9002893916859104002108) (lf 102816082649227)) (node (lf 1695823) (lf 8855401018067335692328) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 882810541465698342) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 8117369123332002562084) (lf 46732801187861)) (node (lf 64325255864371) (lf 9298113855443775946768) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820741) (lf 1135012667535654964) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 891820491177246788) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638229) (lf 1080956280485314600) (lf 945847188192903206) (lf 103914654638229)) (node (lf 136352328261814) (lf 981890277923356696) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369941) (lf 7896161339924160348238) (lf 8389369941) (lf 8389369941)) (node (lf 17249018049) (lf 990866690986606600) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 8117477196528920117260) (lf 10134560903)) (node (lf 127005875314855) (lf 1117005970372755534) (lf 7453331380370105925682) (lf 127005875314855)) (node (lf 14295801989) (lf 9150548916650155622428) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004648) (lf 738671709124853780) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13892968591) (lf 3375473) (lf 882786897804951572) (lf 13892968591)) (node (lf 26941189316623) (lf 6715398548333900709904) (lf 9002902928456405270596) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 7084369475098456277038) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 112434676557187077582389332) (lf 945860936517435434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 100059182293016) (lf 9002857874867945439268) (lf 5838921751)) (node (lf 64324987297813) (lf 954848888546885656) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1135039055815114804) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025499227422780) (lf 945864779774967878) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 778273) (lf 1080959579020197934) (lf 8117414162626811232298) (lf 778273)) (node (lf 7010609527555859234970) (lf 1135026961187029016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 8855401042256591503444) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 6789068428839538032652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 8117306064141126238228) (lf 92918464454791)) (node (lf 57728185999399) (lf 1135024766928781398) (lf 7231970454783723536440) (lf 57728185999399)) (node (lf 14027366537) (lf 819747494782468136) (lf 14027366537) (lf 14027366537)) (node (lf 2072817) (lf 990873288258060308) (lf 2072817) (lf 2072817))) (node (node (lf 114908697059469) (lf 3416479) (lf 6567788577942053109796) (lf 114908697059469)) (node (lf 62125695688745) (lf 1116971880478572560) (lf 1098992666073170000) (lf 62125695688745)) (node (lf 1728595) (lf 9298023799943902789678) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 860288695843356722) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 119859854393368) (lf 8117513238520078680100) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 864786790262095896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211594469526) (lf 7822284280641524072506) (lf 118211594469526) (lf 118211594469526)) (node (lf 1056887) (lf 120953259155548) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 131952334995508) (lf 891813885987192880) (lf 1564823)) (node (lf 11658900734477227950108) (lf 7084333436405832597532) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 843811) (lf 630578720997998600) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 7453223273088327909388) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p35328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80a406c86f101941fe3a383e08a6f41fc8b290750a6e459aa15c6910d1e18821cdc39b28562db41cb8b6aa8570ebc1ce8c9287370ec41cd83ad174150a6030803f0119509e08a8870a84b438429992eca81f112401c814327921172292c6cf0a49325664a940ea847115c228856aa843061405c81d0a83f1c442388582a83b1c442c1541ba452429c29d92468a4b04cc2925419994a2c9c03b8bc2a82f02cc554541597860fb45da43e3884a0f8aa09c04100c2023241ac86110693256a0983ab072a3252a09cca5073235a2a08c04d08c1503e5d58b7507262f0aa06c1290a4d502e008801901195026a019404a80f0054046540580c209a2a01c64d0c921e92a00c2b507c10c8e1138322a7ff0c1467e53fd88ae04a4292517f8e8e0f8a83fd17f20fa14d483f517f8a9a14ec8bf531f88ae149246cc63f00aa197c03e88d90fbf231c3ef487b8f424c7a41bc87b106d4fee06282e687cb10941f253f9884a1d1c1f253f7830e075a9fac7a90db21d729f9c213017a044217bc42905ed10f6211821508794fc6313865e855b089404882aca7df0bcc9f6c69d0d3218822c9c5730b254fae112809105654fa627b93e78f8217c2222c7c508894f966ae8d5911c235829f1c62708b93e3e7c78fb701d6403a7c7c0ef01e23e3a9f0d09702e23eda9efd32527be4f8468e83af1a494f861ca839d1a794f7e9928b9d171a0e5c5c853dd809205329edc7990f221cc29ecc4250d821b141f353d7884a1b0436283e0a7ab089404b82b2a7a71bd4361856690ef231c43b53d18c76013412053cf8c721bca9e6c11f006e0d7c29e935b26aa050a3fdc8c70ff54f2e31887750de54f2643c87fd90c21ff2996c64f26594f1e09f81a8a78b13d49e1c0d509b54f0621187c5043a11029dfc7c5277b087422142e58d12108418280c505c923863d5873b0b721d7c35788fd11fe23829ddc0d30221104e20993b98f72110a9dbc7ad08654ed610c8442a61b02f405c930d00ca00929d9c82d10314e6e10d939aa75b1f149d653b182e215240a1483f812e0ac208ac8f7107d043e08a81f3021d4ebe114804904812b8617f830915c14eb610e85f0821b035408653ab8c421b8c34153a9826614a21b8c41f06e14e9e229806701be11da9d2c09f09354e8e0b380250306080a9d0c863273f242c41b539d82e241b41399084900b23fc402474390f622423a0c7430e8218829cdc0d302253ef6893919704e63ef29ccc6710d41099e1158266a72f027c24e532d84564cb29cac4230f7e0ed42225393884611129c8c21902294e3e0bf859ca71b1a2412282e6a693037c9a4538b813e127a9c4c7490a2616b29c3c73f03020f429c2c5d30bd94e0e21287510f494e06120804d009215ba9bfc21d08894df6367813306654dee06982190215076e35f86210e0e1bda0ecc1d903de076a9bcc34b0a9e4dde08e8144a6eb18a411c53738c8a016c2345371814a1854309860f0582062c012536f84e64db611b807b26d7206c3edc8f90fb54da6022814ca6cf086c3e2873389f217c2397c7330f261cba9b2c28d046d4d8e1438236a6c31c540b48382a6bf072c0a7535d8d9a1d4419a535b8c5a0d7c11d53598e2a05a42c05357828a4d5640f87f991ba1fe29a9c1ed117e23fc408535183e607c417b879f07094d3e34a82f682af1d142d6415182ae00340a8467583e216043d2850f0cea18823eac4550fa94d3699e814c8fab19dc054849c8f9b18943ed87df0f9a1f5447688d90dc217f432f534b8e9e0f8299ec1250246080a412d33d10494d2634f84daa68f10a434f82f6a68b10a417a53438d3e137a986c1b1037a02e410181230456030401281b1037a4c32441c8c7110521ee48588de8f931f2443d400384520902000c00300021904129533d91ee2342445c8e5111522a6228933c905b23dc41647d18fa222a2469c63f08cd21f63e688d290831f3443e4827904e23e4420534191f2209a99fc2d120214cf631b856308c10bc621482f0a677209c47c882ea67323dc4125337908620c64798830a66b190432f47ef91ca1fba0b3c16302ce0092999c16502c20092221c42308854cc60c485aca65f031418080f8a65b01b4134532b90aa242c47d4435883610d2994c12706651bee03f808500491bd637d86090de94c9e99383a307160e7c64a5327a64e35a41c68ca4a64f0e441d38c92a64b4c9499383a907222e82993d3251ad20e3c5e1532587460e2c1d08baaa64707c40fb81d6a6434c8494a84ab25414c8625684b5251d4c7e0da81c104054c5e0f981f903ad44c61ba83be846f088411b49e1a262278498b5315a62a4c7c19c834d22754c7e930833b22b140968128ff9069241324f0c9e122be0cec932531d8f2e1e4415d83e4a26344c41a88339069a450a98cd31906a20d3489753138f2e1e440c383e293c30cfc1aa9132928f251c5218933060a27424a3d31313c20c044a3531ba23e0d248f55317a2624c5a92dc127004a187419a5131a4b60d141ad9130a4b7454c1a0925aa63344741ad920aa62f4514927834925154c5692a914d06824a12989c303061a2492988c797261f0194986c06904054c2e181830d15d54c260238460a60f01140aa50f18a5e14fc8784f89a60e3e24014802d1fb53e269838f9700663e22983c02b006200dc7c553058c3e187404180890049) (ReplayFast.packedGroup 6 0x1cdc35786ad1ab2138427484e30ca619540c98aff1a8e180c10d80d509ba23ac101846308d61b840ac8d550a6215daa4ec6871a8d526e5ce83c50756480aa4cc46b09b1525e09d81a8a92711ac26e94878f3e160aa40c3d305524d129c7c20b29294e066ae8c8f29264e3c9c0948d18394e061f4947915fe082405984e927021fac3f7880510d2525469e8407043a34bca409486a92b1ecc21a5381a70203ea9c7cd5d29260fa4a4a8217271d52566ae8d610f56524c64783e9183a17145ce820728f22bfc05984e900ee03ec3f587f111de239c3af87870d5d524e647830b28f22bfaa48c7f110d5523e0699344a91b1754a3a548b8082000aa44c0d328d9521e0be81aaa90b4894258901ca90721b4474546980ee16cc1039481043a34f4a3d886b0fe251a42f45481a86a17046a7547d860e51f2a3fc54523f951f62088d3ca8f70eac183842ea8f313e4a3bc21b0be151d610b85eca8d31384a345473a68a1a7c6a3547191221fa2a37c309060e0bec6ae8aff19b2034c15a946d8d2a4d12a35c69f268951a605980faa83750c4a0d54678fde2022a32c7d110e9518e140912ca8c323bc3af545f8b6617b241ac835102d1cce39993e906123572a2ec1891ab1516e02e805f040520563e98814a89350a401f8149011a0cd402f837ea71f17c42f684ed27d213842e5938e8e6717c427693e90e6613846a38d5d15fe031c34380b30f560824a12c0f70d5e1fcc474540983c606aaa00c01301194fee2118444a7df11ac2c153e38e7623e29e6c6930d694ede890862b225d4ec606b82f0a7571a54179538f9a8e357434393e4a71b04cc3678334a70301dc5ce537f801200540aa537991de1d8a33ac22d0ce94c36022930c85df10a417753758c624eaa17ac22b05e94dbe21493eea6c708aca04535b805a4dba9a8c22927014cbea189424a4b700ac9d84c9585fe4e32570c22f24b524562129448922700bc9f1491188424fea487c42928010e6e1cd8c9492170c2c57048ff88364eda47ec221279920fe333883e91f3176c9c748f783ea4d4247ac7c126fd234e22588d291e700dc9ad48e584424dd2464c03926f1231e3838728918718a49b14233844208ca21bc41b086d0abe11282ae8567089415942b1844a0ac2437c211265d1196225846488d3112c2344373883e0dca12ac22304a90946111825084a7088c129424f8446093a173c42105cd0dbe20f836e86db107c1b643cf883a0f3a11cc221047108d611082348477088411d4325844e0c92190c227064110ce20d84328863106c218442f883610ba284c44f0a11119e22584668a0b113c2824507889e141a2cdc5db0b3516762ed859c898b177c26245998bb61662409c86f102521b6437886c90a721bc42947f390de1fca0f6c8c903d9202e464880a911b232444648979192225a430c8c911851fc646487f090032324400400790c2001a411c86110451f8643087e08fa7231c3e947e7918e1f9a455c8c71155238e47288e2912b239444a483991ca20e2424c8f5109122be47a88ae91df23fc47e48bf91fe22fa444c8ff1111215e47f88569197242c46547d792161f5a45ec90b11792246485889090ab242c42a484b9216212a46ec8dd11dd22e646e88b890bf237442f489f91e6227a41ec8f3107922d647c88b4913b23e444e483b91f220ea301c8f70c051f1e47b87c6914b23dc452478f92221e3a486c9150f1d2426486878e919f244c3c748cd921e1e3a465c9090f1d180e4658602902f233c3014815919a180a0f6c81503d9204e40b81ec901f204c0f647d7901e07b2003c7d7000d1f4e3e980068f9f1f3c00347cb8f96001a3e3c7c7000d5166025855f08c10f3620e83cc87a310741e843d3883a0f4a2bbc5dd0aed130e2ef84c2898f177c263450b889e142a878c54721e150fe228943ea0ff109483f54138532504a222c21d088950161159404a6131144984541188a250428bfc42522fd503622b940ca7ab199c9ea545784324eea9d2c45527494ea636793a8a71711549c55385842e4e129aec22f26b94e1e20e9386a72f11549cb537388964dca9a7c429269d4d2e212934a85e710a417942f988520be2230c45108c1128622a84a08937115424d449988aa1262994c22f26510e062138380870b109c1c24387884e0e1a290c4570a410f9e21283e687c310941f043df884a0f7a134c22b04d10996115826484d708ac135432f845e0cba199c22f066514a622b85288a47115c29142638456098a1bfc42706fd0e0e2138382866f08bc19b4331845e0cc219ac22f06690b0611682c088ef114c23b449d88aa127224fc455093d149e22b8526887f108c21f444188461102a1cc4532871515631c93aea7a308a49e84413842a104a9bec22f26f94d8621393609153012c45454538d2a1ad2a28c13b1a9d513e089806504cd513601e808c8fff23d43ff42f584c609a432482f4902320440f6544b80721172427c8f5109d512615a83dea88f061c0e8424184c6099400486050481503e08e940ea88b4efc1e25443842a110aa20c7fb11e150fe3198460a87b06440ab543b80c201b424242ef8f4a0bbc101543980da193c23b543781b6035c012445d88921172a1ac5d10bd950ce8519217033a407298ec18f263950c629885490a8a436a292c4570a4950be10583ed02fa06a2a16c191019e)) (q (ReplayFast.packedGroup 6 0x5232474c4f911d153d615493b982fa4ee2a71c183030a00929dcc3f529c5223e10c93b88fe71fcc44754c1917e224a474caff00fe23a49df8d3d061a5302966c48d2599536ea7381f32a1923a627b88e8a93b1eb41f794bca8e7061c48a94e703aa049ca1b5471a03a404c2549016a8bb123444884c491d351c457f821700fe4efc69e8d5d29fa23a4a2e94db0f6653f403f94f5293a539c69783ef297a031c1669472a93b030c06f949d284953d603f8a0714064044a8694f4a8bb2bfca7e88e91aba01fc9df8d3d28e2085c5038a03015a543469794db0f6601fc39e83ef29be16cc2dc945caa1b061c48a82b529ce074409382d7009250daa85c70d0f49542624695078d1a1312364c6c90f4954163e18442aa0718a4119865f2a0321f440d54ff8f2a0bdaa73c18729cd53f603f821129f74efc69e48e99aba01fc66c93bf1a7a1ecc57f94ef28e2336410b80ad11d2536ea6d8d60a9f353e425a84ad243d53e691284ab246d23a66ae807f277e34f43d9868915fe0314a3887530d5e239c46f88e90fe24e7c43680f905ca244421a843704fa0aa41f78c8f05ae34bc11f81870d0653de3a783e4a9eb0fbc697545da8ba075aa79c7c7103208eaa38caff183a51c4a60c4f71ab952a61fd87ad086951c6a6080b329e2336403f93bf1a7a0c3410483ed07f634bc6b082b527f207e4a5886850d3e351c06394a928e203daa60c07f277e530469e54f180fe4efc69e830d0f660824a77c0c50d125092a76c75107c953ae062830101ed53a615a87910f2a0f940fc94b0a9cf0ad4a72d4b10f360f92a71c73d07a553863e085ee915f1eb4a6f46538f861ad203fc65300fe1f0410b88af0be1537e21a94dd8ebe53564778864915f13dc329478584ae0e140fe934e8ca7194c6ae94a100fe085c6ae865307d2281c50188af15fe1e14a6a8d3d0f660c0c66c8415081202f421480d31ac234bc085873d173a531c038820f11fe219c43287ff11de1d7c2d985b91ab2062410181d302b204dc0bc54db8f6e17542f647859aba535469e87b307d2536c3c286aea9b735744578aff00fe1a1c6a384f529b303549f948af9aba01fca6c807f082a01fc10b8d5d07d235843d594d51a7a084445754d9861a103c69e54d78186078ca4054d5881e01faa69c007110a11a2a54c747295152be3d994aea9531314245848d1ab21724a5454d183c652f2a67c82310f11cce9cf87e880ff01fc33f8732a99b17242f654cb8e7e12342ce47338e6601fca64c7b728f1531e069838927be531c12b8085047a0a7aa63c38927be095c17882f7056e1e7ca61d33307094e3e06684c68e67357460e807f081634bc0be84111a7a082c1f48aff061a4e3c435880b0f6e1ccca6194c589c217a2a61cc1d298217a2399c5b30e65530618687b3041602cca5e80c709da351aa29c7510b61349633e8620817702ec05b80248e6702cc0d5407f9a4a1f0460e8d610e66194c1f48a07140652d469e84170f5a082c03f8aff016613dca5f945319b152fe18080c5297b10d4a4880f680ff1f0410d84fd0cfa0b2c16a810f022201fc04280cf004a52dca5dd42b0d6952de3a594b6a973034408954b783160cb41f354b589ee4eb2692c7331ac230741f48d5d0f5634943ca87c51a7a105ca5a8cd9056a52cc9a28aff01be0c346a38687295d52d63448303295d52ce06994b1856a4d12692cd5d0e66307469293ad1a7a51dc57f80b3061a0b5480c4d259ac21eac60e85c50e660fa46928d3d09f22bfc186938f295e21943c39460a95f4e3ca56d4830d5d52ae3d585c502fe1cec246875f0caa1672692c7ab0b8a194c1f4821d2726100c1d98d2f173a349420e817d0e7a081c0ad875f120a23ec405885503560f4c05680b305522bfc27a8d470bbe07b406180cd0216336414d82f0a953064c2d74811900a2042a53c75f294b2034483473389c2194ca508d5d0f82529457f84e50e65529632982d509c2528e045810ea943138427484e315fe351c045821b01aa044aa4fc1ab28ce03daa4dc1810b3951ee17d830719b22bfc06993f2a70301841334733a79a351a329c6530f821ccca3d8c8f1a7a13dca049380a8d313dca3e47338ca61f04a3493e50e6551f63e09476a8df34f4a4d8c8e8e67323ca3d8d3d082e51bc32983e90e6551ee9d6946989ee194aa04c2170baa17ba9c0cc1d04160fa4a3c8aff28fa02cc5ce947b28d201dc43587f110164e029f2c2170be11cce69e8d610f5a3074105843510d6202c3f885c5191e2e743998aff016601dc9c0d40901e51cce3e08c1d1ac2086c3994d5589c24eb2502c1890b5d280634384c48e6f1cec2ce4653a7021e5c3ca87a71aba323c1f487b70f8a358469e83090ca6085c39b8aff042213a4457c43510ca21a447788e30d5e1e1c343875f1a8e16cc39cc4ed0bd51cde6478d5d27021e9c3ca87970f6e1f1432983e90e721cda3c2c8e910da52541078b9c8e6f085c6ae8c8f1a7a0c2427c85eb09f235746b085cb27ca1a1c6a380d509b61374245846b0e6e355239ccc8f1aba4e043d387950f2e1edc3e28653042e35841f484e109c6351c06a84db09ba122c2358d550bd61cde2d985cb0ba635646a7873b0a021d7c2cc865590c22412329cd3d061235841f48a051402307420b85c5271e219c4328869115e23bc47187630ebe1e143c387390e76) (q (ReplayFast.packedGroup 6 0xc54570932524ad2b869be8ae106610b0e16182c91ab10f4e0c083d329960aa46c854e98f8a17b2a2fc0fb1b72222620793be81f701fc07d8b271b72310427480b30b8a1eac10494511b062224182945f19fa0ad44748d9d018e1a1ca558db50ea2064c1f3937d0b62122c25d84c51122221a444cb27188208246dc87ab016613a4a778cfd056a23a44448d9ca8bf02cc3d585c5041251446c1830b060a329467e82b504ae356447482f305e20e246ce879b0d3207e406b8bc329560f9c24e81391b6a0c4c2d781af0b8e201c6d388490dba0d826c8c8e91b3903ee03f8d9101f62b0ca2f95331631517e2e287ab0e7a05f43af890510162aa49c3c139040e06a207dd53301f5362639d875e888b0c1435740fb9b221f1407d945f0f8a17b4211807f088a0e243d587531b1230cc614873d062a1d7c48088fb109221549c38c610b8e1bd462b86dd29d136263d58209016651445da8139035e202c482875f0ec651f436e85c71b1151aea3581a881f736443e2945f01f5535e1a48fc281f7108c03f8445076654c4a6b830b18662ed427480b3041204e403b80fb28ce06baa6bc30b0f561cf4a898b6509d2083403b875f120a23ec48187f110aa238c07c86af018a1a14a6b8c08aa270c2c211844507121eac03f820902fa3554a89941728a1544e104813900ee06a440388090ffe1fbca898178aa631eac5fa8c99041202cca284d9180fe2d3c63295311b2254ce20193beaa6317140598209084605f439e81ab100e200c40487ff10aa1fbc1e883151af211141c483b317c2331409c807702f2079c9d684e101e9516e19a935d0d9e16b29fec7990e1e1c549fe85ac95c31b342d642c384ae356415b842703ae074c161829f28b6307401f8ae12a5f05841bf552d88124fdaa95c1830292074aa94c315270d548e0af9522aa4f049c197552582d2160aa91c5dd083a1c0c18a8371121b214c4865521a86e0bdaa8dc45708aa16aaa8cc0df05ed544e0f380f8a9f71c0c1b854e998ae01fc5b28151027a429c1b0830b060a2fd46048d4f140630a418a8c32a9c31e543c8879306160c146528cfd04ae0bcc17b82b503f207f42d69389070e145419a54c7802a053244cc8131131528e0c68202a9431e443ca85af03f2136aa3ec73d0e76363aa3dc15121dd353e1d993930f261e546a75473a94a06aaa35c80b10b951460be873d294e06aa9f9c6dd24353586a52875c9abb0adc9a24d5984ae0bcc178879f1a79353e12b82f71a7b07f41c24c8f8ff620ca57fc50d26b1280e20194e891d3037ca3544a190fa21ca03fc07f1aba1f0425084e111d251dc57f407f80fe1284a8c8d3d0612528464748e991d2357403f84a109c2280ca398d3c9a8f085ca70407f9a9e2bfc6a3807f04264fa26a3cd4f15fe12846ae84e31a8e035403f84e127e5353e25084e91aba01fc697c21727d13366023943e983b00fca2d8024973b516c046407f8942138403f8c1d2a3234f466c8b9d043617bc3db8d6107f651425cecb9d299233625cecb9d1aba51a466c4b9d983a546469e820b1ac252a443387ff0f5a0fec2d98cd9094213842718d4729be086c06a873d0e7634bc6ac84250326171c1018d4f02b2044c10580710116323c5ce83ab027605e266cccd915fe1284274951a99b32bfca8c8d3d183a01fc6b083fb19b251462e2921699b33074a8c8d3d041652a4435880b07f616cc05981ab035e05fc6ac8b9d0b8e5142501c21d11d235743e1807f088523a627484a18942280c05e88e919b2280ca8c8d3d28f6323ca5184a0a8df06242e581d6a777049c0a94cd98942280c47480bd021e5464a374a0394063364a8d53a583260f8a66cc4a100fe280c9d2888f1a7a23a41848303191e33649cdc08b27354e9650184a111d201fc44793bb04361edc2f785c9274a0354089946f811651ba9d2cd5911d24e929ddc4a111d2043c501807f111e51bc04584a0940730746b0807f29f630746b084a111d2280ca3e8d5c940f0aeca894a03aa3234f4a9084a111d201fc5038a0306120c0c6478cd901a6086c9cd93bb059a531c178829b25095486474807f242653ee1fd94faaa3b11bc26e551788d612020d3c13b034d543621a94fd835653ae405886aa9cf533c22e48898d0e031ca1244a1aa3234f457f84a1111223a41868d5d28e70c0466c94098d2a237e3e086b4911334f4474807f140e280c90988df017e085c9f38d6107de34bc4448cd928e6539c2e580df1ab24e966a393a52a2d222647493e71ac21eb410b80ad29fa53ac3f5888929de35743e085ef0b66072c2e990a11a9e1bd4921854f0979237e69e88e911be4f9e3db940891bf085c474807f2426281c5018d610f5a0fbc69781872a1a33649f3807f1aba1a2435788df273e0b9415482d707ca18d43a786828943546469e8aff11d23074250830d0602357466c86952a3a1f0416693452a3f07cc2f8551d91d219fc6b0807f07f653c6059904689433074a8c8d3d11d201fc90983fb07da358469794f119b20ad49fc81f90326063c9a28d590d321a7c2508d472a2f123491954f195fe3074a8c8d3d00fe23a490983fb1ac2545c05694f12a3719fc6ae551980fe4efaa74d4e9056a110c0f781f329c9545e4748c1d01664062a8ac2612a270c9c01255118f864ed237dc6fb03064cf40e8550f85e20a6416b548d8f6e) (ReplayFast.packedGroup 6 0x3afa763d57b1d8b109c21183be9d8755d41368ecb0c523b0c75f803b11ca208443b845d0a56151c297853f0a8a39847638ec91d9a04a4361940d0b3e3b142558e3303964c1aad4c7730de9569e36187730df13b0e76182312aea0a8cac7c6332b253b0e76586292af655d41368427084614acad38e612b1e00dc472882110361fec43e8143077e1c6432f863f02e23b0c23d8e08981f304460783ef183d569e76587970f42158c76687292b4b1c7403f535582864d5447255a38e320efaad0c63f00aa11a2acfc03702864d5411c559d8f2e1e8439855998c7e4fc2ac8c72100fd561e35e958382421422abec12902a555ee11882a12ae955e6aba826d084a109c211833126fa549c3628ec71cc23b3429e835f006e18b411c881f11ba564438c83bf27be3aeaabac425084e108cac1957d1d1255e475c833126fa549caba86c51d8e398468e8c7f1d9a23f41d5957aab0308ec37088dd103d55e6abe8e89084e108cac084272b06108c68e8c7f085255e2abed583084e10a4211957d2b0d565675e83c91d69561eacd8eb927a23afcaca9583084e108c76695871cc2563c01c854f2b32347435d8323108a04543fd88eb02861b841d7957aab3710942138331065e18240068002ab3355d41a58eb8ab0f3b3421284270846549cac38eb9067e3aecacbd585077955f6abe8d1d18fe55e6abc8ccaab2b3b2c31486271d124f4475f5583884e108c1dd9582ab27010c2305591884a109c19886b70d8a1b84766558f884a109c08b811d065e3ae2ac6c6c32819560eac184231d76562eac5839307322e42ac5cb69072a320aac4c42708460eeaac3cecd084e108c765958500fe0ef438f8ebaab0b1e5c3d08728ab071e5c21387a1084655d475c95831d1255f4766833f1d761ca41de5583aaea3ae421384232b030cecabd557f8dd6105aabed5751d72109c21194551cc20cf4abdc3bb1d7555e617d8eb6aaef010431c8002aaeb10942138331065e549c30486c5001a39840018ecd06be3a22ab9c427085255c60308262888b1a24222556f87f223fa465c41d0e7a232aab6c84b10c552f63d98211061a52f2a67d4cf046d55ae116822b05e51b3628e85848d931b3436455698e020c541c8836eaacf1cf43af5565a17e4ab41af914c9abb0094a1b8d5caac700dc1195561816608240d5555f8dce1bbc9f6555da68a0bdc15c825b0c41556e3c98582aab317c4aabc1f309b5541e0669506a6d701f49b58238aaab064c3a885acaaa71ed4375872c81a3033c0688024aaa3174caa7c7bd28e95246a488436aa9b05f439e83d0aa97102c9fc55498e260e1aaa3c40f088555163ca931105ed0dce381815f06e5550e10c9535877254d2aa0c84f10b154fe2e29450aa7b215c484553b97ca51445da5539851244b2a9bc62f08b954d63df9392aa6354c4a9a9151050a4822a9ac293051a4472a98cfb71f9e0a1c7d2545187ea5142a8ec1670b0554661ce815b0e020dcaa89c1690b0953ee0c181d0825b04c40968202a9db14342be54e18e7a1cec6c6545f841e517aa6dc2170ba617aaa2fc3f90f5a0e8421948f5884e0ecc47a545b8f5a1cec2dc94dea89310940c38202a833172c2f753fd81ba1a4ca8e53f3830e0f9292ac7910d69477e34f80df09b93f160af94fa9ad311ec1534ae190ae2192522c18722fd1cd636286f685cb084417287b3273e218c21b45b782fe16dc9e343d384121eac05994ee8587057c38181ed10a20dc2073c50d0b0103960be841d0412039c0d280e501d2203c3ff817881cf201c40187ff0fae039c0bc40fb81f6517c444873507a616cc2dc8db503120b0c3a8840903ae0b341f242c381f6517c444873507a616e46da85bf1b4e16cc0c493890ea601fc16181d503ae0524169945b2636486c39cc6310de50b0e2dc8db50b7e369c2d984e90f5629141618cfd018a1a2435788e7112e2f0c10694ef095a541c39c8d9c948b360c0c4807f1ad22b8418a83bf27be47a2161c5b303124e245238a4905860b54165952b03a60f140a58257286e0bc2161ca47149201fc1618ca5178650641d28fb728920b540e943d389d20f4c6c184090ea601fc90b85d30dea4fcc6d343d38f561cf43af890511f6240c430885511c61abc34386891b3a33f447483d31b6a172c16592168e6b03eca2f8889060a33f439a85b91b6a06245228409056a53b2522c0fb28be222439a85b30b7e369c2dc8db529c235a40c4830519fa0c2c65284e900fe360c5708315148a0efc9ef924e948b0efc5224d918d3e5462522cd83031216cc5238a4900fe0b0c6b48ae1062a4f7c92a82d5204612d4074925108fe3f1239ac0fb28be22241828cfd09d2291c52487ab148a061c20482b529b60f9447480ad0e6a1d446ce875f1b6a1234482888d0975291607d945f11120c1467e830b09d229143d58d830e7a1d7c48288fb10c2223442a83d31b6a06242e58d9103ae02b416682d3097a12ec8ef915b0c5e00ec41f93b3046d364607d945f1112360c39e830519fa1eac3af890510c223ec42a83d31b6a172c0c48901109236441df8389060a33f41858ca50ea601fc12b8bc329c21bd46d386dd027a43dc1b082cb27fa0c4c17881fd070d5386a7085ec9b2303eca2f88891b061cf41828cfd0f561d7c482886111f621541e98db50b9606241858ca5148e292403f82c31ad2)))) (q (q (ReplayFast.packedGroup 6 0x3824aba81ff0b06109c21180791c32389405781731c220eec0b98e112aea386431f8031084e108c13682971c0a18a411b881b10fa568c32f40af9c4a00c405687970f4202bc0cf8e210aba154471387291c3a1c742b98bda815f38940fa879703f61e840578e1d0aa2155c0e98e270e523d5a057c52b03ea07ec2b9811f16c205040e987f70aba22d4713871d0b2501e60ff80310f423824aba85830a5610943cb84270846392c0b8807904da090402a807d0fb21f743e487f9015e02c408b811b0232066c0a3832f1d220a5c39893251dfd066e0568797084e1e84211819b016617e43ed860107121cc49ef46019c121064300836d11a617fc42847db840207d4213810b1531180675682971e4917fe2ef80cd03d917e610081f50852042c54a40b18f92112c0188419084e10a421181410286066c0cc80b10f8e17fc4ab897912be25ac23380cd0bba0e2c16140af806201f43ee87f9023a02bc0588140848302b4aba82010f2e07d43d08f651d360a5c3988f1f02163bc439180e9155102be08e8227084a109c03e87d90fba1f1c3fc896312ce0c540a14079aaea08ac21284270852108c131826500a2004c00a860f0c220b0419b807904820eec748833d1d2501e60b880310a5601e47b28edb1e0e0894048811d02861fd43fd87c711e2113c2fc86011eba3ad42ab8f6680f305c4018852b0896231c113811d02861fd43fb87c70fb602bc03c48c7889618f40188f111da2089404888c71e1a15cc08f94d2918f02b43cb81f503f615442ab81d31e1e231c789819f1eaf1c745b24e4baaea109c2148f5704ca09ac1368051002a392c0b88629006201f43ed881b046d392e0188425084e3d940b88e4b00fa17cc3ed881b04720d1c1978f109eaf109c211863d1eae3d94725826d05124d561dd8f249c9705c402a844b006214ac03e87d90f9211a42b98f751cc2155c7258f109eaf1844018852b0c520a347ab9355104208da9aac05500621f7c0b8807c9eaf0a34212842702e23c2c1988f069e1704741a393549dbb1aec75a4e4b84420d1c08e8e4b11ca08e43168f849c97206441087c70ff602c40a24e0baaea07fc21287a30402109c3d0842928221184004800b001a009c0258043008e098c135826d0c1e184431e82c11c96127424f84bf09ba13c42ca8583263e382c7158e4f1c8a37f40b885730a662f42705c7a103fe160c98f8425084e0cdc76e844b1c163a047008e5d1cc6399c73d862900aa088474fc09102421f4c11b4e0b88964c7c2128427066e382c0488e9f1c1e38141a38f0a9c17112c98f8e0b1dbe3a7c2b98533015e2cda785c44b012208cc74f88191c3a1f242b984649dbb3d947388e9b1e0e3d74314811d0d7a14cc11b850b1ceb22ac4104e4b884a109c19b81ff0f42392c73a844d01263c2c76e8e9f1eca3b6c74d8f070c52089433382370b06206498f86030d7a3d7276ec44d084a109c19b81ff0f4238147058e251c1e088433386290b0608dc98f88191dba3872785c44d084a109c19b81ff0f423a0472e8e631cce18a411086670b0608dc98f88191cf63b7635e86029d3f01542128427066e3a7c7458e91044a04743e381710fb201f274fc055084a109c19b82211d3e1f243e38469023e04742b8931f1e193a7e40c9563046e0d1c3148f109ceb39d47ab8edd1c363a7c785844b044a024402a8347023a1f4cab14e4b9caa38ac7228e391c9637f47178e350896089c1a3811d00aa025c47287d38fa62082abac42708524fae327806d04d54c2627087971d9b07d42f84ecb9d961c8c3908f849d973c9438e8f269d9319b49c54ec38026030275ec4c90fa93aeea73823a9d7318fc2324eb78b3e4e2a75ac71d0a921b82744c6370aba4c22730c425084e04cc36783369c6719b434148eb8d7604747198323108a04543fd88eb02860ebc3704e33872e0e540a194410dc138263cb84270f42108caba8ec31d123ad475b8e611d7238cc0148e09053a3aec39893249d733b0c1698e889cc3398475a8ec31d1255d41698e3305a200a475e8e09085a0a7475d4e61884a109c2118d291cc23b24a938eb89d933b0c74482c705a2565275aceb51cc13afe69d830119ad39867618e8905a23afc7618e8905a638cc730842503ea07ec2118ebd03a206746078425084e3b2275fce611d863a24212842705a23af475f8ec986ba0d0c7668eb91d8f1b141984ebf9d863a241698e331cc20b4475e819d03ea07ec0e8842318223b0c74482d31cc207d40fd84291d7a3afc0e88bf90cfe3adc1818c1a9d7f3b0c744819d05a638ca698c3ed1a613ad675f8ecd084e1094a938eb91d863a24aba820103ea10a42118ec71d6a0b441698ebd1d6e0d141e48d29199a10b41808ebb15e20a740854ec79d860b1c7444ebf9d8e3b0c7448427084a549c75c957508460b1c16882d31d6a3af475b8e330792024475f8ec90ac205440cb80b501d2382414e8ebb067210b46944ec79d863a2421384252a4e3ae43f187e5105a21f47638ebd058e0b4c75a8e3307924fac2fa85fb0cc63b0c744863905a638ccaba826d1d7e3b242b087730dea1a0c38c86a30cb63b2a983c01b02a53b1e7618e89084a108c1678e33260e105c3bb8ebf1d913b0eabc8eb91d860d1c1a083491cc23af47668ec7260e1094211957f02a14c1e0e681c91d9238cc75fc4b51152) (ReplayFast.packedGroup 6 0x1f219dc7970f421cac765807e80a30504028807104c755d424240518da60cec29a86312aea1094211826300a2386446c84691de23c7c3ba87731e5a3d842168d29079212d476d82cd1c89098e31884250846389446c84691df23c943ba87731e723df42168d29079212d477082cd1ca9014619d805105161802028c2630076112431882210f3a07ec213842904722064410881b0f9221dc43e845d2b3214ac38c86f50dee1dcc30886b70c2e1b0c13586030b5a0144009806108ce127c2478e1a86771fdcaba842508463cfc7a78f0306761d4c3ba87731e523d2c2a58e152ae623641368eed1e3610b411a8d29103e0f2442f8ed708020b340d18e408a9718fc2138423051a00b411c881b10fa197c38c93df077e3c6a19dcf4f2aea3cfc31884691c2a00b419d44698f2e109c3d0842900c2236413586110e621bca19dc63f0c620a3411c881b10fa197432f86a30e320ce6341819b8c2e1bca0a0d575084a108c3fb81411e7e3a5c78188b1089608841a0834706763d4c79486011cda3c6c318877511b223ac20b8e150ab60724165802d00aa3d1c7208e9f1dad05063fb84270846050474883391d262364702802f08d23ac435d834b068a397474a819b0ea61de4754854b08ba21d446e95a30dbd066e2128423033511a6aba81411d361fdc74883391d2623647028055005e089c2248425084611a472e811d06863a543ba8417032e0b2c16a8e8d1d1638bc04880e90f8e1f8c05a44698c6255d474d88d91c0a01540178ead0c7e07fc3d0858311a61dcc754853f08ba21c43e484690ae63a9436181290ab64c7a469d5751d3623647028055005e3ab431f88f111d621c42ad87c91d4a15cc2344339884a108c19f833d06723ac472e8e950eea066e20b81cd03923aa425a8e2e828355d421384290076234c29a8341068e0cec30081410c62236c0cd82cb05aa08dc410881b0fce21dc43e88fd12ae018446c826b1e4a3c7c30895990e324f2a4abc8f11c0123f62128423082e065c4788e2b1cc639940748091016923c6475852b08b923ae21384290df218441358009002a054a0cdc03b1e2e2364709819b08ba14ac29786f90d863cc246dc03b0eea1dcc78b8f350a7e11740cd8e1311b30a6cab941418c0200ecaba842508463d9c7c28f3b1d0a3c9c31f88c70536389c02a814108ba236420b87790a7e3e0246cc1cd03923e0425a8e588c0309b4ab9826d084e108c9aa8287051a383229ac7f72aea3c4c3008f110a6a09b414695731c1d14d601d82370c62208440d887710fa1174acc852b0e321bdc37a86c30ee63c3429a8f0e91a700ec3fb95750da60d241aa8eff1e0e3c44463826d046e208440d887710fa117436d9598918f109c211959691633a5c1a48f0290a7206c43e95988ff3539c11c47f7884a109c21487dd86620cbc30887db802a09aa300c425084e180231ec425084e3d4c7638f028c033c1c7638f668b2702741604263aaea109c214863d0c7e09ac0308e18833700b4a67415f884a10a40a3c67701520b020a0c427084621e443987e1104621f403e88e50cbe0ea438c83bf1e4d00ae319802a8237002423040b1852e4eba03cc7c7103208e2015ce092aea07fc2128797084e1e8421484231c1605042c1807904c60994ac480510026005430786110c7a1cc4160833707363b4c77f8f1f1e4a384408d8f2301621af4015411b8ab2155c7348f27023a0d2c120944124b500ae225852b08d2221444087d1005639a42ac95831e4500ae1128425085200ac08e8171000e2ec41558b8480f33824705814100f214ac3cb81f504da046c0af81471c0238942c9819b1c4d17e621284271d8d164e31f86250e3a197c46888d7114a23741208e0f1cc238742b9811f0d721422120c62506963b720a3ce0b023609b43cb81f500aa09042fc81471d023a1431f86250e3a197c46887c908d215cc73d85510bd9051e02a826d0a56109c211802b02e201f43ee87f91172051c1df8f8502e2109c2118ecb1e4a164c9928f7524b6398408e8f10828f09b4015805502e201f43ee87f9084e108c05781471cb23984789811d1e16050c7588343264a0a5c167928a8bf31e5c0fa819a84830154136852b084a1e5c21387a10e321ca437287310aae0cc414b82411d0239ec733863f0ae6048435e84690a1215de3e88880848300ac02a817100fa1f7445c85931eea3c347858ea482bf3824aba879703ea391470c815f033715742f6415f9c1255d4738817100563d943d081ff0b0614ac3cb842708461ca47b386250e3a2f6c5d58bc30e06057c0cd84ff1cc215dc78388b10696214c4758372833739c40b884231ece1c745e18425176a3d742b4819b0ba22f920cdc3ef1e5a0b3c47e8e9a828f015403e87d90f9218fc05784690ae63de20a0d3092aea1e5c21387a1084655cc23f829b053209b47ad8f711e421cc4751863f264a1c8c314865f11b6208c11a407980f2046ea2c8797023307d42f640b19e3e15cc79140799c124c247058e092aea01e47408e791ce211fc700802900aa046405881771cd2562414b8e5d1cca18a4074936c82333a04136828d27a23972058c0550c7e01f43ec87c908d215cc73d85571d0a02be312871d11b101e670487a30f2e1e84214842300f255cc23f808b05361ad47798f711e421cc40b9872317864c2c5f040798f42)) (q (ReplayFast.packedGroup 6 0x92629588ce812b01e42eb842d1c820b54781802b1cda02541b28f1b023a0d1c01b8f29049208ec2fa85f70b263b5c1e49563064a09144218831055d09267948f031cda04741a380370a56109c21188191042207c40d88a50ff6237443e8145028606847a5958904923d4c1df862d0d762362124c26d023a14ac01585531e8e1af4284858b0fee4cd47a7409580562e1408e8347006e11247a980951e5208cc08e852b1032208408a87fb0646051435e81a11e8e154c7a54095806e0d1c08e802b049a094203cc5d7012a01e412444498c5a1aec11c8323063f045440c4251863e206411c85f70be60c8c4138250863f4ce408a856c849b0b244b142499c8210b47818e6d068e10a41248cd305923b5c4af802a849339b42a485431ea621dc7a54079812a175c16a8e2b0a8e10b471c80791c6a04741a3862f007611240158425084e10a468f8d2b19a60c7c12282391032208c12642478446091c124881480f304741a3854700f1244e3eb886280f300ac21284270852347c695807919a523ae105950c91a70d1c467c62f055700ec75d4079855618bc01d844904460914125807885c304841704877884a108c0e78777082d0b8635e850a812b175c21680951e023ca4735803b0c5e0d1c170882110ee11742a38e6a90bf17fc46748178ee61fe631886f885c300ac11c826f1dd102562eb842d03ea07ec04a8e411c7238ac0e8803b0c5e0d0411d881910460b82126c02b04461094214824c85c3047422487f905c2217c1e488171c69217e224802b044610942148ccd04961f1c04788da902f00ac11184250852108c18f83ed199e0936126824b102e1f1c331808f05810b862a38c14812b175c2168095085a3c0c1a0802b084a10a42c98ed70792257c6664095884a025442f8e67068234ac1e482e090bf18bc01d83ff86b23aea04ac0950a8e399a04ac0950a8e0b821b3c6312b4d0b862c98e62812b0d04317803b0056109421483c90476333440c881f10360b6c42f887d1cca0f2421284271a3600ac2148ccd06ce0d9417082db04961124111811d0f8e02547738425084e346c0158429199a091412684231a5210641df8b8f0e32083c09d83ff0f5a10dc435865f1bf207b22ebc42d1d2238bc46988eb1cba3a541a1802b084a10a42c98e8b0792175a475c42d1c5e234c74a8e9111d6244c1e485931d15244e74b8e95068a3ac4489879703ea25ac2b085ec92d73a542128429084633b46bf83f7185e02f458883011d19244e022852b0a5e14fc7528ea902524d7a475c42511a63a542168e911c5e164c74583c9005610a42ebc5d71999234e16a8e2e8ff3109421384231a3634741f68c0c8bfb0844a4e456d84a217f4191442d8ff210b47178e61084a109c19795270662006c36282d5084a185c21482c11d163ac47528e971cba14ec0158e9506ba15b42ebc2db1d1915b621284290846334c6668ccf0ada0fbc1f68cdb0bae2fe2216c5f90ff2234c475844911ca398401582c705a6393c71a8539085a38f4acd826d053a37f472a8e3700a6244c32082db10e2259e99c8252885b0b447158357058e38d40158429084638fc71b82db085a333a475c2d31c81234e75882d31cb11fe618987f90c5e18b431e480f801a006c06047f992ce00ec4728e610056234c1c482710ff239ec2fc8e8511d614e435c8239103e237440747f991a6259c2a3802b007609c41a987f8901f1b8438c880e91a7259c47288d312d63a0401d8e610bf23dd47c2835f12f208e24b5c02b04de09b4213842307763b9a4b3c8e51cc20c4c0158f471cda00dc4b5896712f208e45c2c26f1dd925e635c853d023e2064410881f114a1fec46e85090286162c370496b86be18f24b3c3130c79239621284272a4d234e21284272a4e259c73088d31cf614bc01d845d10f2208c4618e6491a7259c01d802b04ea25e4472882110ee234c212842712d63b1c72c496b807600ac13a88e5104221dc4b58b85084a109c214809d0582185c1984b859cc23b7c29d845c92d700ec015827511ca3984212842712d63b1c7bc496b805619042128427023e14ec19886b70d8a25aa4bcc967007600ac3208e61084a109c214835f065e0cc408b801b0d6e185c36282c11cb23b8c7bc853b12d6230c77d496b889200ac1118819114a180c28586670b2a3b247b649678626109421389672a4e18f41af8e6c92cf39847a3844f1c8200ac32082750626088c212842708520cbca9383310c7a045c00d8e6d0d6e185c01b853d0582239476b8819114a180c28586670b2a3b247a149639dae257e16d8eec8b271094214866f0b25255e4ab802f005239024abce15006a37f247ec63f0cb923c6182830d16fd23ae1aa835f1cd1236e212842900a1236638c86e091a7153c22e48b18122024c76b815f1e85098e01d94e7046d014616b866f058100ae0158e0904c60142407c42708464f7a131c263053255ca028c02b00a21fde3fb86290c4e3a5a3fbcf4f0c5e3ab2028c02b00a238223f1c84f101d1e7630786828dbf07340a746018c621bc430b8682866f10942138127066d152e1828445106e244229ac30d060a33d2247c66d272d05062cf852080a355d402888d909090146028959d02810ceeac58c7e8283109c21193df077e3a4a028c14100a20cea234c54f281d0cee3cb87a106761ca4762440180aa) (q (ReplayFast.packedGroup 6 0x4ff460d555d827204ec6a653fd827a31529b2c15d01c92b4e2c58ad29c33107c70c470385260a14381516f9dc61aa476fcedf0e0745bc38191889dc73b8c8be907b069644ea3fac7f527f924365848b1702b64d9226cc06309b11c0e1a5835f22810dce20f8703121a0dcaaa6c5d10add551e1df82a0aa8b058c293553d8b6616baa9cc1f7070d54de0ad8f0caa4f16bc2d4818d263d45be76f90809dc33b848b754bf82b252faa92c5c90b5d545609c81ac82d74cf40b5551389ea51daa86c46b0d4154260978202a9d34de443254e78326062c29354df82d20e124b3c9671031257e322895ea9a707c42f853b3825e4ecaa68c20b07f623fa7e4c8bf10c93e760bf94731b111fd611887f51f3a0d1c7e441dd8f2a17b20d6c1ad03ba06baa67c6d90f56202c4828762a99716cc75854bf88c6160aa54c6d902724352148d439274e0bc213bc29104ee443aa4ed49d29522a5c1c88a98a9530e741d48aeea93b2c2c03f838f155152061d48139218d51c61d88bc080d301a4134546fa8de3f3c13d8faea8df0a4c13c91a4a8ab0d2c835516fa2de41dc1a59136a897171c7585441a71a0e1aa1acb73198a162c65f541983260f9aa08c06d04cd503e7cf827b1f4d4ff63fa8fa8a6b71ec4107935a9cf71b6473d40fb81f637ca9d9c3d706694ea64248806a7432aac2c68b3ea6d752ac57d5365862a3c329b1c7950f3e1cc29afc47d0b054cee13d90689067018402f83868fbf1f7c4194883a676094a415c82b11064dca9add5192ada10ca9abc1cd02a11976320865c9f37132c3ea8f9aa6ab21ac09c880b035d13c610c9392822713c4089530d825a14a2984c7950f3e1ca293ec4cb0fa949be0c985b0a4b7034c1785255875e2e6a872cca3198a0ebc5b950b58db20e8c9454fa383de07e40854f9b8d424ec424e47d9805e014c72e87d900f53e5e26593969f2721f438e86609f0b08ac9864f2d87d23cb23e7c2270f9d0abe35e82ae9abb55ac6ae4f81a7da5572161c5dd05853df63cd92549ef308bca8a4f75860a53ba789c70d1e253bc61088ef0847700cc11d454b8d12152a1e9c4e907a53dc610894be9edb55cc9b14e918c523a427b3c627289517fe21085fe85cb0c341724f6581b655127b0c0cd2a1106060c094ca992b108464a43678aa60d9a7aec7c327253bee0b28efa9cb300b472c496b8d2625aa1ffc03b07fd1b3638686cc9eb70fd4aa64f57842e50627a5c20b29513d1e10b946e9e771edca1a483f844a20fa79ac55b2b193cc627793fc9e5b544405e8f249e4f07bc0fc81109e4b3c947938a3107da26c2793c3ef07f6265a792ca2114960fd44cc4f23a22241a42a791049e4354c414182911f4d3c7e315845c9e2f167c24f4815889a024c40a87c69e27187c30e8167004a11cc2c14f118e2a5492787c2152a8d3c3638083709e170ad468d4f078b96351a04ec09d01324d12780c2170bd53bfe3cf879b0da250aa033c06704053bee12e83849df30a3c14a95389de30c0421793a112213b8e771834706be49da771d0ef069242c2770cee106920d1c8724ee1a15e0d7c9374edf9dbe49f41af90b49dbf0d241a390f8918f51544634e0d805609cc1378e0c9dbb1b2419a4edb81aa080a4bec22b08a6193c3a0497b92f625f43104ed3841608441078a909da33b447698d3502722eea769c13f02762e42768cb5b182204f461c4ecb862a0d82763c411111d3b1634b86209d771e6c26d4eb5818e139c34384c69d630874a744ead8f6a1ca227ec21b09fa0442754c17b03f25202752c6c30a513a8e36286f2847300dc9ab823891e7088447993b3107d3a7e9d993d49d370dd49944e93852e4f42748c28d04711f6699c87d8910b1f844424e8b80a64daa742c7c926e53a0619983e69cf71b6c6f24e7980360552738c01b029939ae029935a9cd3049c0a64e678066230a31dc63b2821399612d82f69cc7130423344a189421172730c03f280e054a72ec64100a60a041294e598c524d9272ac7770df1226644c84c49c8b225c26247cf889a391409087ce9c9f50e42424e4b809650fa722c59705c138f63628e39824e0cd271bc29d291538d6005801b032e0532717c19d1829119e02d864508cd244e48984328f9f1f443e74e2b8c665162713c6c506693896a6a875a9c430e1c1df4e1d8d8a236609388d89c3722d44394e198e7e54f4a944e118f6610c246ed4d50eb9235e46e88d69c1f18d49d74e0b824e4f72704c4572751380631a948a9bfb19b424c4df98b8a13a405982090f560fec18694d12a19346e3a8819307c931fe3d6873b29bd2ec6a7c9470970b3f7484f84ab213525e61158229054125ae27784dc92c71eec398495f80b6094a455c85707a11fd63fa834906963e5a3facf9b06be3e8a0a2c1450a1622943fa4845864a0b84455884491b3102419a48d38e3a163a43bc0ef09d5210e3a285a884770d640ce9357047520c6336849c9053088447948278c1e099a40fc677093d205603980b48ff70ddc19947cb8c7e197a2c9d3410f9515b638a9512889311dc031848887ff00cc0168f92863f0aec0c783de855f04841a08325063e08ea126c253062220f441442498b3e503204ac03b2a6d01e62eb842d00f2025412682af04920d041a38e6a855f18bc01d852b1cce0ffc780424d8bae025403c852b085a0b5471c88d31c55) (ReplayFast.packedGroup 6 0xc046855675861a0c14b3a56bbad665ae616a93bead6f081c09c965cad5b5ab458f56b3ac86343c478858b15ce5accb5acf110c8e11ac33486a0ad67590c7619547ac42551ab58d62b2d515abe955871d25595ab659d96ab86062b92b54c6690d05343e9858d0f2d4f10449df4d0fa61610ac5c380ad2d4e08349df821d07d2100c07d83051d6216cc68756a780fe2b0c5a9820702724fec9df83b308062c2c58c96a5862a3ac42d9946aad4733fc66783f319d55a8685c924f068e4512576caed16515a7e1f98d80ad3b19a4b4dc6810c41339615382a100c2588266fccdf061a3392b29d65300492926524894aad3331041808c08ad2f34641808dbca8cf519c07a4e7b82a24ff473d86f5218d5a565bc83051735339e1828ce6ad270ea44785691861a0c0460383f7027242e2b47c30d0602583ab46c80f26d1584618683010f62301c09c81a50b1a05ec0bf8d0b1a26171cb0885acad170c0c55756898b162d0aad9c3af060256cab43c1330a4d5a16b429687164e0ea454e568787420e8c554568580fe2bcc1d78a9699bf337c6b35683987e5a061828bfe9b7753acb234b099b760c1467f4b038b8a558256fcb0315be2c2266fc30519bd59fe36c86db167d59b6b368a96acfb174c6a3567bacf60fe41fd8ab0acf72b141fb8b00acf30c04108964716ae0fec5c54a4994920c044f245ef83de17bab3bca470602278ab3ac58d19e959ce3d887af164959c64a28303126133961808ce495bf0c0c56f566facde2b7275fcebf061a0c14667566f95fa0c0c579566d8b1a2bdab35ca41060a273a576caed06062d42b33c2db11e5343e6048cf11a1e34629ffcbf9199a514466d43cf8db20f3a687c7ab28a12d0e67b8ae796862b9a67bccf7060a0c046d64cf799ee0c346874b4396420c0c5a14b8997860c045c4530bacce4c2c6dc83011a294c2e98593feaccf599c5a74b7b97520c145bd4b8797c22e241828aa891e32e1c4788a9d06062a52b34cb2515fa57d45604b8797822a9c1808b86accf4c2c59356658252159271ece3d0acd598e007801d01813b0e0048ec2acc357941c355b58bbe56d2b2fca0f072e2592b2ec31528d5596e5248395143959661f88d82849b016c12656579da2431435490beaa8f0b5416993bf2a8d0f3e09c873d079d59563188682aca71e8ca84c12b2a11594615d80aaac9f086c06a84f5022159362e38bbeac970a7414c8384ac930e0c14d838693eb0d7c4fa56478f6210ca1b6c15b06d959160a88134ac871e54a3c56418c8e11dab1ec6c5066558eeb1e96272c7558a6b148d3b1b020fc461f56098f361e7c28b9608ac7f0b6c4af563d983634ec1fd8d5eac7736ec1fe8c3eac73084c05e810aac571814b155637a51642e41a5924e97bf2eb45db952917bd58d65c88b5b07fa2f12b19c6db2b562f5aa8ed5c92a3958c61f583f707f230d2b17c3f72bea58b6a7581aeac57181c3504d8f82fe05f46c750b587f242d20d2c20b07ee57d4a7581a4a9fb082c1fb94fd2be958a6b148c1b07da34b2b14c3f707d630c2b13d623060658961fb83f91815588e1fb83f918cd58863d1879b0f2a5872b0dc67109395786b0d95e0ac3f026c04c82029f533ea438e8fa6ac3b500c135561b8c920a92abcd57910c558662b3856f0d861bcab0bc023004252dca1556158752320a9ecd3d90de549be22b8455147e49bc5115613845a08bc51e941914415846286858b1a1d583e2c68d0aabcb07c4af2560da656559ab05c5191dfd338e67494a519c5582637386d0822703540458112a94b1cec2de817f2949581e2c68b3aac0b16346d256038f2a4e12b00d39b16e955562e385132aa957fe09d8c86abfb163458254cb91f6532cab34a0f92de0e7450755fb925a0e7448e45b787ee16daafcc449090157de3ba86f8abeb082c1fb8432908f146436843cf82b63b2c18a83cf108d57ce30886170d4157560f893e88e7f177c0c0873f2ba952960d494a527e957c616d908aabdf143caf6c1f10b0157ae2e69388abd306a40d284b3095a541aaf3c5c5285d05961c1838102ca099aaf2c1fd022103961f880e4abc7143c2c055a38b86568aaf0c26b0549577e0be83f1278d5776235857cabb708ac1178380abb30e1c9c69358abaf232c39e83f511f61d72aeac8bf121151ae7ad83f502fa51aa762c69b1d89574e36d90c6aba3219c4248360ab9f0874a9a539b89f24e6aae6c13f01663fbaae5d4fd0865572622b84530af9571e0b4838726b2353e11784570d9e188247bc3b31a9e095c47b47038e061fd2ae2c22d0456496aae1c7770de95706287857cab7f1884790c50f26b10a3e790828f2a6156f6004826aab77038410155b98db61b6465d55b791f64fd2adac48d113156ce1d18b78ab630e8403f55458b0655142be55af830253047b055ad848a421aad5c6d70db22e52ad3c73b02fe568e3ae92c7a94a06a2412d2c725b64afc8d9895f104a5662acdc6dd00fd565e36c86d7190d55feabf938eab2b213c1b8558d850e09bc7d951bd8f52517c1fc917b8db253a2884d10922f609bc8de544fa702513a884c28704f64422ac5c29304f20a1488755838b1a2c7aabfc463090155ee35893acaaf31c044654cd189ca334270cc5db1c310f3e42583ceaadb006c00a80e0aac7073477143cf90aa0db416d83ceaabb05a41c353fdaaba))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec072969516f6107c38083910f162d8c5d98be3062a1cf43d481e88f170c145ab8b7d17160c5439e8f5b1d6221542d995b681cb0834072878b1a46309c6bd81390db252946ba944b02a21bd4ae68d708f1708341828bfb19963374674813902fa338ca258ce10b86533c9e340e58d0a107c1ce87010f1622ac0728c6718621ea418a873d2a6e21344278857119a07941e840e5841a04e40728d930b1a52946c3944b1b19039609c815b073a0392455cc1b19ae34b46af817d2afe200c581478b8e021a143d783050f162fe45fe858d1806512c70c8c048f170c14106878b0b1a22ac09c94a51d6216cca6781a902fa33b42e38cee91570c143d7820d1d6216cc05993fe8f17056c1ce8cdb19e604e4072c31502fa0394a9b87891156213207dcb8701f6339c6bc40fb80fe10ac3c58305043a03ea3c5c15b071e33c46048d19062a04e47ad80e510b21e2caca43cf8d0a52749bc83cf154e2a645488a9715362aac3d7841f0e020c5439e81e99eb6216442b884f121207a478643cfa6f20f3c5598aef161a081c09c94a5160e512cafe43cfa6f2527455a8afd15822ba458b83cf16a12ad634293790e021ebc2c68eb1274257845588abb156a171c70c8abeabc316cc10395e10272533ca5281a902fa2c442e38b14abc31ebc56e8af12afe23ecab353a18e022c049d08b1b0b8e38645a65379970e01fc5858ac316322d4c1038f1982725a9273dd6430f364c2c4788adf073a4de475f8e7b0b1a162c67b8f190ba214d4b068da49cf74de475f83bf2c8623c4106930b15be0e7448683e90f36162c67b8f190b66578468b8e7b0f521b642e3960d2d0636cc09c95a6ac1b0c04b0880b3180d5786106830d060a59d4b418b090b8e04e4a528cf8aaff212c42a951905b64ee29bcd64311e24c2c2c693790b162b9c78c85d12d593c663ca879f0bd217b40f8858308e611f4af04ce5860646f42e28aae99bf58349dc490d835e590c9df930b128e23c456f839d077e243475f8f1919ca16342c58cf719be0544b488da499bf1e5466f4ce5835e590c9df930b128e23c456f83bf121a3afc78c839d0f3e345cb1d8e7b0db240bc94580e901de3f2c942858b19ee11f467295c1279d3c669df879b0f2a0c34b3596830b1a14d478c8b090ba219a43bd86810dce162c3108cf7283e4d6e0f885ec9e330e741fe80b3205d2436b2193bf15be056c985839d083e1e6cb3796732d7655fcb348b2515822ba4433886307ee213c9ad8f192a6e243416f87d7062605ec1f1557fac864efc985858d0f2a162c573962b2afe337e2e88f3b0cd217a40f884ed19bd58aeb2193bf26f24c2ab12c5d10ef555feb558b1ea6f3162c57396a92c5618cc276951699bf507c3504adf99be2b7a982c3f107e6310a969cb8b06022f12687c5cb140906be0d787951a1e3a2635893e49b070fe41f98d82835f5ae40d74cff807a0302668c2d305452a961fe94a4835f343c33f81ae8fe704e4b1741afac86203c9b48aa51a1e1a4c05681af19a21fcc5ad8bb9178a58d410484e50b8a1ea427b82d5219e4b4c7ce964d1da11fce6688d0f0d262a94b21880f26d206bcb3180ad0f3608343f9899b17fe310c6088c3709ca03143d486d905aa0b34169867d1d1250ac038930501ea026c3f583e511de30b439e83f30eb51fce68787950fe616ccb4747f3ac86343c3498aa5101e4da40d78cd1041a598c056879b0d0a13dc16a82cd05a619f47448071007a030404d83e519fe1fccb16845909ca031410680f50fd22244abf4e8989ee1e5474485e899a3343c3498aa52c86203c9b481af06021ec4ad98cd12cf22d5c5bc8b8b10ca58942e286d926f13346349879509ee0b546688c0b98162fe49aad35523793346056879519a24d562d985e899a31ec4108935519b633442c683fb19a63e7496985c719a94d56b1293552be906be056969917125a5c03f8209027217141fe81af100a2194a2f8d9d09ca13dc16a90ce8fe733fc062962d09ca1fcab16cd9f0f5258b23f9c0f50fe612f2b16cd9f28a235f267fccff19d654f63d49450a9fb0a9c1bc82a2954b2a9433f8d0e954b590cb428d0f0d261a3c056879b272e58b4a9e8a9d15222aac54b87b11da659ecb2385c510d653f4405817b02fe06bc552813f0b5e171c550553d9a1e1e54a9e968f89ee17a2a9ed643015a58b43cd96851a1e1a3c34993972a7a1ea4b5d96630f2a1e7c2d996b30cfa17c416a82cd05a607bc0f883e52d863a2401e80c1003e50ac2c5968f0b023c8428c85d89d13122415382a308a23a2466c855122623bfab59c4f71a1d57861df95e0aa7b5aec5948ac516021ec4b3d81392bea0694435817b02fe202c5a6953d035d58b65618aa9164e2d4c03f820702720ff42e2962d28bd5a3e58994511579343eb2187951a1e3c3c478930b2d6616349c285352d1e3692b59cd0f2c861e54aa3cf0f11e2551c98541cf839e51d2aa3c58d270a5ab2687d6b52d4e590c68796b52d6623c4b318ec30b16551c67b56c3877e3392aa3d643128e551c788864708d657ccb4e56c18f361e542e8877b0dce162cb4e8cf70c8e3c42b5fc5352d7b5af46d256bb841e081c55b56b5ad72590c4788d0f2d76203c9b496bf0b165ad467b4d1796120c0468b56bfac8623c46878ebf075202b43cd83bf2c2233945849683059e04e41fe90b8ad7b) (ReplayFast.packedGroup 6 0x182419a4b09a58e1d7a581c20f04162d9257fc457002211440118ab5829a159a126c64504992a7eb2d8986952b1dcc2f6490d87f22434afa4a498c623a8a4f8c4ab2539271e323950c92133f44074903e91eb19c426584988f171954b1383fd2d05078678681e107a1195668b830d161106be7e4818081cb1e540d78e8901c916de3d683ef03021954ab342559c8a21aa0d7c1af0cfe03920d7c0e50d2606bc12a85b709ee4eb433e84f725a62e243c588f512120c045c896350db202cc27288ab20c60b2c20b8ab327b1242696987a911ea2dfc5bc83fb12121b64486c5c529d12426ad9967891eb2d6c1808b568f172e041808bb88b6f095407286932c861a145488a9515522aac54f84210bbe16dc47a93bf152e2a64201878b153516de12a964315522aac3d48a91153a3b4c1fd85c5152e5a148bd956e898f02cca28425581ca55ec07286930d221a3cb21879f04aa131cb4c86b10cfa16dc4cc8c43133630dc60886210db213942c58c3b121a054437a8ed121dd16de3ca83011815131e3ca8ab715862b1455886b126a909560728693035e131c2db89c70d6209541d48d3301661394391906084ab03943588909138e131c52487a90b6e081c34986910d1e06bc3cd879513e21b6409c83fd294a095420b82cb05a20f1cb61961324de2ad212ac2550bd2171c4558d9893e334cc4f889ef0c4202cc2e284e5206e51441df8d2906522acc1f182cb07cd2b9e81b80e91f99271e2638a490b6e039434986910d1e06bc3cf83010b1a0fec33e86b115ce105c16582d12d862c4c57f8b03138d2c4e4e28b038b8a46f257fc6910d1e1e6c55acab50c412b9e57c88ab1a02274c2c58621121a340a55ac329156929260d780e5098e16dc5248a4d14961a4434786930cfa188469f81391b3e1e7c35880b309ca3fa40a8890d0b1636c2524c6910d1e1e7c18089e713d2162c688867d0c4224342c68d0c9253123482d48ab8166139482345b7898e0394348868f035e590c3cf85b7121222ac49889330c42162c590890d2b0522ae4559685040e1a4c3cd858d11fe21ac40588971252105c5738a49045a08bc49a8923124e0f9c09c817b2bd12b9e22b801108a2008c30e893b029a1bcc2b54a49840e23fc43388490b1a1a44347879f15ce188436c81390b160d84a5283131492243437a960b1671292659b9555168124a64948a4915f308b411482d692530044011861d1252053437994a894931e7c34786910d26163452485df040e23fc431886b1016188457f8af90db204e42c58255121a579c5894af98f521a143cf8af715e2243446586ff15f12bfe348868f0c42081c47f8867109216343cd879f15ce1b6409c858b04aa0d84a52890d06264e945a04ae78d221a3c310879f15ee24342c58af8949324dc595858b0c42243459645b7ac8622acb4284c7040e0394348868f0f3e2534594894f1602591c09c858b10ce21ac5a3884910162424310890d0dea59fc59f83610b6e0c4cb058b4c921b57bc9f449098cfa0392455d67b10af2ca41fe8af2898f0394b2187950f3e292442b84c72cee22ac1c4807f27be0ff4484841709ee19f4a15832929a60e0a484c90901c922ae07296430d2622ac26384e52cee215c52481af0f3601fc1fe8909082e13dc33e942b121a0ca41658ab587ce2ace0f793e8921b0efc4864909ac861a4c45584e5035e2422486c0b3206d242635894f0898f590cb42964301ca1a4c4558aeb019a215c59383fb0f5a25242ef8a49040e1e543cf843310d6202c26384e10cfa50ac03f813912122d142f885e90b6606a40f8817f0b0214645a549098836081c0ae81ed0b1205fc2f48b3d0b8e2d2a263d64310ae2c9c1fd82070f5a10cc435889710ce1ffc072869311562bac06686850f3e131c231807f12122d14aea8582921304e4231820702ba05e403884f7090d22ae5998d070602367242bd69716a51e2e39e87a90e020c5448488571eb509560a886f521a903ee02d825481cb03ecb21879501ca3c3c478930b0f1616349c296bc8f171e54787930b2c0659d229ac3f92d3d03eeb2187952a8e039607280fb079f0ecc9fd40fbac864c2c47888ab121a581407d80e50a6a2434b4188ab1d7e590c47881392cd64c2c1d489472d820f3c1f4840b16861e2c6c0490d9156590c478930b01f6039429a830113be162c67b83cf2c1d22aeb2188f1261603ec0728535061a0c14b4196751d7e590c47881392cd64c2c1d489472d820fa420583cf19d62d0c3c5c5dd26c914d6b2188f101f6083498580e5035e3afc29a8d172c761b643c59683027252942c58db319ee2bfc0a886f52b9a36923c5c20d0602301c09c858b0b1a529467b8d0b15fe344a29ac8f126163afc106830d060a2c24b4186d907fa04e42c594a519ee33e457f81510dea573429a41e98b86525a07dd64311e24c2c07280fb03d2581cb21930b11e2162c5738945079d07a6b2188f1261607a4ac1964301ca23c407d81e912624c2c1e7968883d3590c07280fb11e24c2c18189232d1207a41e7c1692c86251c3cf8f112bc6191cb4e41e98b1a2b9207dd64311e25aec98580e515da59bc07d8ac12c76163409c8b3b294a162c5a48aff15cd03eeb5d879f01f604e41fe94a50b162b9c0b48ce5164616340738b1e81f75a2c55b40e5835e590c342890d07d239ec2018411079e)) (q (ReplayFast.packedGroup 6 0x14ec28387d110ea117431788d49bf73ae4714806d1d0e37ec7bd85dd02e214cc2c88e6b114a22ca6fdc6331d7238a47c3806d1d0e17746fd8ee51cb6011c230852b0aa23e0c0b884a50b223dbc45b809f113e3b3a772c4a709663dbc7c1866d0aa23c5c00584609d733e1c0368e87008618cc230847b1d723da47bd8e750aa221fc7c1889f0966129472d8f6f013e37ec767c5df09c213ac0718f0101813ae623d8f690a6639d42bb8e6a910322e44404eb38132027c26d4e758bbe177475c4e6b8bb6177408f85069bf71aa477e48fd82520092232c7c10bd101b647e8e5b00da3dbc23288d585a63aca036c06d1eaa129446a446591fa396c0368f550096138404f84651c9614ac2ac847b1ef638a47c394db0c520a342ed85dd26da001472c8e750a0d23f60368f55096623567158f8288cb3da40368f5509c2027c23288d529b6392a232c04b0bbe176c2ee85f70be6188c2328461110214ac2ac87d10a0a3dea46ac06d1eaa012c06080e30bbe3e1c77e86a9050e13ac47e82af913e2352036d57b1d6618bc6fd8e2900da3da402a84b1095e128c72d8f831ede3bf402281cb013e0a149b6406daaf63acc6fd8e291cd63b3c0368453045600ec31784b1095e128c72d8f831ede011404f8ec9004a167c16a82cd024e3dec79e8ee5055e3c526fdcdfb0962396a6fdc03f1bf612bc2518f831ede072c336809f272e030406a8103267a4da2ac0c4eb2aff227c40e557b89620b4c72d4e6b9dfa18bc0788e6a86471af419155578f7210faaaac3c905b60ab203dc02900f54db601680c101c64db241ad48b0c0a4e02112c2251069551e213870b0f49349633c8d24aa6f1a547d9481f8152207aa92d5570bd544d6987826aa15b44d41af83492159079e1068139016606b440388090ffe1fbc0bc81e701e9543655486d9155544d683a834b226953c63648330a9df18b4ac054e9a9d229c454786db141553a6a6f8a6f0db227da06dc0db04d1537e36b959aa99f1f54a4e849ca95b17142dc8c5a8d8f1b2c36387a4a9531c343d286cb0b09529627b86b4a93b035c9a254978d821afc3d246398c721be2a48c149029650da27ed489059a13f2a41c7070e0a1882a31c67b2d35515612b8d59058e0a829ffc21127fd510610d87c5272550f60b495d8a86317442f454118e121ca29f7c46b27de503e0fe84dca7ff524407c53d989e6237e34988dea78f11ac24353b78f7e13c29d2c6eb1d594e867ed834b1fe9444ea2a9112a71f1b8c75653798e12160a28fc51f0b614d961c5952289fb034c27e53558f7a4cbe27685e898f3469463c8ad70602328a6c6d24b0a7e48a213fd6bf2d5909c66c68271051609fc87e52d38d0e10c2963c64b0f4945eeadc917aa4df3afcb3751a5a34a0c341818ac6a34b31c41828acca33355ac012943700c20bda8bdc07f19721b746645157994a2b641868cc4850709bc14191a4a1eb08446784ea58ade3a942b3506387e60fe46bf4837842210d2357c6890d5e20dc17350618d861482804c4e7297936369048d8d22393fa620793b49f9f0fe43d688dd28bd3f360b48f1126b22914a204fc98f221e643944fc18f7a17c2218c7b3295a10c27d9c7bb0d691f4e110827300a61f4c11948e789c62b3c70c8cb08d57123434387ab0b721cec35588e710c2225c2ce81e383c613125f5cbe717e60c0c5f54faf833e068c84c4fab8c661a0a6c0c4531b013e9e2a788ce9f4b489c80f84ab24713e7e63d830319490f4e18283d29f2f0834b5d4f0d8e1a578a748c7452a493a261ce95369d0b1c34ae04e7b8d1a4e3a722c02d1d2138663de94789b631c54a6f4a458c9e5042338c6711f2d1b360b186cc881b1034522467583ea19d240ac029102922662ef88989b2713a4a774271a33209c48964d8d84ea463a6c0c6470c4135ee08284809af312d425790369aeb1c84391924c9ae312bc252921e9a33168c0ca4c31986215142a390a69a2f19c424c4d13a65e50c42a3852f21e93446742887099db33b467a83ed180534366758ff89a17407c13a90088fcb1f9490c4ce7896612d491047e5a23e09d48c844f5913a1f92086c21b09ea04325c4c4f9021d042e069810a8d5b1ab45c448358cce20d441f4c0999ce3022681c5510c7533e65b98b6d06062d9a67bccef17110a067db92090502463a679c3c92281133e32384cf0d411ab6a4186ac99e35254677d483170d0abe1e482ae99d74554255915699d350f441847d985b61f62673d58b2b1a503a3efc7df00f50a563159188851342ec8638539218102be0b880ae84fb09f41448fa71f3e09fc7d2428985120a2c1388fb28513339c7e7427d99d20a5413e8289221d33a6674910105024542674c28d04e64692673c2751f5d33963208ce384ea540a670d3b70c5a18bc91447d985021f62665cccb0a9e14ec9574ccba53214f49494c31a452152484d4c0998623f046048fa0986330c4a3190fc98630a341399198984f3f041458fa09817427c85184a92135302614682751f55301664b83ed17e52e2e1f68b8a97f708bcb294bb38d9e5a1a5c5c17d11d52a7e3d1812d0a45283e5078a9e97131ecc21b4a0facbe0ebc5074b878f661aba356c7b30d592e060b890b896fb1ecc356948329292dee229845109092d5e099856a96730ad40c3840907c916de2dc85b6962f1cf40be8b089627) (q (ReplayFast.packedGroup 6 0x1b4017871f105211ac2ed94db18924eb46cc83fb1082086c59781f30a1e295c2bc845703ca1e0c27480b30b8a374447587c128560c0433a946d1a0921062ef846b0bb6536c62493ad1b321e240ef85eb27d23cec2d98dd11baa37e41fd88af165e0c0c1848d05273632b2414c749105217ac2a884809053536c9d685df0bb607940ef81f103e6086c2c193790f261e7c2f4943109ba16cc6ea8d991ba62f2c6248b2f07f60ebc6dd95608e93177c2ed874903e207cc2c193790f3e13743e6cdc11ba616345e547499f8217c43c987950f6e160ca07810c8e3f184438f85f10f261d2429084712a891d2638f85f10f2a17ac2a8874908e212023a4c6110c1e177c2ed85dd1b9214a4236801b093e135a38fc5df0bb617740f881f3283e3724236869b09b904362ef85db021a37022f7c1fd0b09144e0c9945288df177c2ee846e89eb1edc27a4505966e13a46ef410d8bbe176c08644f58b9217bc74844a58e921d34310446f9b7e373436b8dce855f2d1c36b8b44814f029c24f42ab801e00840a74241801639e2086cdd30dae375203ec5490a62516473e407b80da1894017807b021a0904230863b19b2392c01380431c6238b46ff835f051a1c742a481710f9a01f4002959e848301b4017852b048216cca2c855110ee234c45988a50a0a394423d82ab05a61c7a120c06d0a560abc017847b09ea010c22884e10e3a234c45988b50f9221044768e750ab2391c73982411e1208bc09986cf08de22742868ec9094a3d62237cec509ae137404f80dd00490abe2958451005e01b4270871d11a622cc45285050a2615a4728884100962204414887f08de11ac23682af0c421d249c485a9024a029c012487f913a4e5c2d485ab0f3207dc2c0451380da14ac46988b30f9239d445a88ed0e3a114401784e10ab2144c7298e2d1c8e090471d84a5045e1b3c726866d0c4211c4236889c8a271144023848710fe220428a85130a1a22742378ec51d66009244ec5df0bba373444dc7bd0bd122062ef85db1d9217a43ca87bd2a4a374a43fc5df0bb60abc235850d14ad0abe2ef85dd14a64d5453c410d80f601b443f810d0c7614ac4698881116e227c15784b31ded220631d852b00da154446988b3116e229444f8505055e3bd243fc02f00da010c230847b0a5612cc27a855110ef3abc420c7c9114a39d42828f5e89eb3d8c73a888111a5043603d802f00da0434a2c8e4b0a56156425984f4905319ac33685a889eb13d47b9410d80f601b4259810d0a560aac469871f8a5622cc45d88a51046141438f85511cfe2104755471f9cfa210475342ab8a56388c469855111663a1c70f410d80f60aac25980ad005e01b4230871f021a03ac7018e0711a620a441188ba821b177443b846b021a2cda43bc5df1656386438e8dc48e3f129c00584e10e3e03ac43b88310a9239da43bc4eb015a11ac2ed85dd021a4eb45908b410bba172c2e48abd168e1e240f281df0f0617741fd8aa30fc304ec584471f8a92380a275c5491cfd0c86336862085571384243407b80f601b425884af09d61894251832105a6027c38f854505aa0b4c3f08eab05563cda3f0c2d30cda3adc75c8ea705570d6c155471f8c4a177c29c8e290a0a009c01d8039114e3aac7478e5f113a072c3548ecf018113ae251832109c2394c2758e510a7213d628288a7116a234a275c6250b3e15146fa8e5b007215547164321864212c472643218c4a0b4c70d8ea080f73914721807b1e8239d443f889f1dde0abe2ef86a910ed01ee7228e4300da189401785df0642385c0758eef0d523a7414982af09d63a6438f88a309ea3c743f08e6f016201ec0298ec086433bbc2ef86a91d3a03bc74c84eb058e0b4427a80411136228476c8f2b1cde20b408a88b90642234c782852b27753916036862505a60b5474c8f2b1dde0d6c3548e4489eb00c42ef82c705a23bbc76c8f2b0d5203bc048819d09d613d405a43218d760d14aaa83c906423b04156836305b24faa767c0e309d500be319802e8cc31eeca0842af8bbe03c414984eb055e1982469c5dd11a53abe2ee88b311a537ee2e58f00805f01b40178f510c6a3a646fd8e431dde3a762ef86a91cce03bcac04dfb9bf60b547954dfb8c6a3a647a8862306b63a7477785df0d520a1c6fd84ea9d3b18d474c835b1ea2188c2748eef1c8b0a1c11a8f93103537eeabf8234805f01b46fd802f1c893a1e45285049c8b188c31a84af1d56386e01d8df58bba151438e8e1b08b921061af8e44805f12c47438dfb00da188c7578ecf0a7238a42828027005e00e445388411cea128c31a860d0c16181c6fa8e071cbe3a7475080630396027c9cb802502461f42767ce871d5e181c31a8ea71d6e128c7504e1b9c36163a757c6351c613a1e03686090c0e188c01d8e290962128c757835b06be3a1c75cc2d51e5e3adc7994eaf8c4615141554e879ca238b41248e4c9bf737ec0364e6b80c6120272dc5df0bb617746e095171bb9395e2aa940c849315541244dfb8c46395c01d8e29095e37ea714c5391c51395e31a8eae9bf712c42518dfa9c531174a3285049bf7181c72b8f7f1ed63adc7bb45058bb6177435c850491ab040c76d47d1807a4e2c26a809f0b4e080c08180c08a0f027c012406d80da3a1c2ed85dd1bf63d5401c84b1095e128c72d8f831ede19b475b8f7b023e) (ReplayFast.packedGroup 6 0xabe26d846d021901ee369807b07fa0fec69b42ab87f601ea036c4e12a3e01b20f4c4812b26121a03dc5c31ac207a2036c02f09c201b403d82ab0d8611ac2f242ab8f3e14ac235954480f7138403d410d88aa18c4190406d89c201b403dc46b09b901b603e802f09c201ec361879f2b921a5c34d806d0c4101f6318802e80f71e7c2f2858109a619d2036c52b001e11842709516805f1384036802f021a0abc03d85f103e601f415584eb29310aae03e84e100f617c40fa81f303e204342f485c728ee0abc01782ab127624e423784970f3e3b14282c5190b01125e25287a509b61c3424a8620855701f4270807b0be207cc08685e90b8e17242d993e5055e4eb427485050af20aac24b8de48af3125c6d2450598aa125e235896a85571e240f28783055501f608684e100f617a42e385c90b664f94a3b93ad0f12177c0f2878300fa36546e38c4516560aae1fd94a72ac101f6270807b0be207c408685e90b9216cc9f29477055e4eb403685df00fa3c449bc87e10556376c2c68bce8557177c0f281df0f061b5c6ce8c4d179a35b41fd83950e3d01f6155806d005e0434270807b0bd201f42f881f503e207bc2e482af0bbe114c282941f0cc212942d885190af2125a330ca5d0dae2982282c661055d125ea1587a48557138403d810d0bd21724a3b82af00da177ca0887e109d222ca03ec59f00fa227a03dc2af021a01ec017806d0bbe13843c987910f82572428287cd0d5a3c042f581ef03e2086c2d785ad283e160c2398881113e125c15588a29103370c3c6c4e916551ab6270810d055e1e4c3e685050f6e1f043de93ad00f61e342ef81df0b961ab46ca8dc71b8a370c622888109d20fec6548b2b16fa4e6c1818d008d5b177c03687bd0f6e141408687c11166172c27093ad00f6229c6cf8ddb11021ab465948818f1a077c1d68880914f177c03687bd0f6e141408687c1116613a43f085cb09c24eb403d878d03be1b5c4538d9d189a4e6c1fd88e706122df2459cdd90dae375a356c5050f6e1ef427093ad00f601b43c685df03be13a43f0939b114e367c6ed8d0911660c0c35648b3875e2f3a453c78d0bbe077c36b8d9d1a0e313418183fb16f91f8659a86d716651f362e380e703e217aa282c2af08eb13843ca879327dd11be308861508ea1f32157c02f0bbe1774157846f0f2a1ef43e087b71b9a37b427488a7168911be27093ad021a1e242ef81e503be1e0c2ee85e927ca16cc2e485c708de36fc6cb8dcf188e2f241fd87e088df043427085e90b8e51dc2ee846f166e13a49e68dde88df13842f881f3021a17a42e4807b005e01b4237889f09b61a5c349868288df516445142af821a00bc03685df0bba138423785050dae0abc2f485f10b9207cc6e784eb09b50abe03685050dae11bc086802f0bbe17743e087b71b9e0abc9e284eb89d6227a282c4e1021a177c2ee85051b7e171c2f485eb0f82086c6e584e916591416086802f09c214142e388410bd252843e08e328a0b043423784e1005e177428287c10f6e377c2748b37114f38cc9e245058bba4eb46d081e503be1e0c2f4947727ca16cc2e48b3718a237840598bd107f60ebcae5446f8e32043403685dd09c21e542f494770b92171c23786930a0a0abe38c86d7055e13a46f748a38a923a0a275c52b08c2012c2a084eb0b3e15242988e7c9143063401244978a3614642cf8621092e0094025854109d5227e2a285410a623d342cf8f4891030c24356487f801639c243bc50d1d0a53b42bf87990e2207dc0b38621092e16c23e6cec509ae137424a81fd283a188233ac1f703fa3aec2d845e58afe15f40fe879f09b904362ed85dd0bca04346f587cd1bd21ef433a47cd8bba176c2f2810d1bd601b436b87499bba044e2ee85db1bd619d43e08de709c24eb46d584e91682536c10d94ad022617aa33ac4e10ce907ae7e087092bd904362f284e1275a07ac03687890bbe176c0ef87830e9216042be81f10bd63f042d9810d0ba61f346cc8c491796374c6ea83af07f620a6a6e84328f9b1d240f595dc821b11ac086474983d613843c985f103e215fc2f485b327ca51dc38485e5275a11ac2ef85db03ca077c3c18d9918922cbc5e58dd31baa0ebc1fd871faac253ac21945e589c207ac036884127ce1edc2f881f10bca1d242c0870908d6177c2ed87cc8bcb01ec2ed85dd1bba316c5ec813b02a23a0a0f5c5db0bba13840f585e51bd621049f387b71bba148c62d9477001a006c0948b4117b2030409d80b31c59179627093ad0bba176c0f58dab00f601b43c681df0cea1ef43e08de91bce1b5c6ee94db18b60fec2f285b30bd62df410d830d168117962ee81eb0bb601b427086750f7a37a436b8ddd0f82379c9d68dab022617ac10d8b41061a3bda089c5dd0bb61384a6d8c5b07f61f046f385df1b921e240ef85e509d22d044578309022632f233ad3ad0bba176c6d587890f0617a4a3b93e50b662d0462d83fb294e0794ab041eb89c201b42ef85db105211ac33a8dc103d6375436e8d4283d7176c2ef84e100da00bc38f882908d619d46e08a57275a36642bc845703ca077c0f5878327ce1edc3a08c490bd251dc2f885b3165e07d43d28bcb09d202cc6e881a70d2a20244028d050fde219418080f302ee10da33ac4e100da20a423585df0bb619d46ea88418f6e50c233ac5df09c2)))) (q (q (ReplayFast.packedGroup 6 0x18bc314929684a718b431492f284a3189c14a424f8a5e1514832424b875a51c2100cbe1075636e20afc61b0c1a1a0a08ec6190c161a0a076d359265902d67888a451b61016621487c10d2a1e9202bd4e303a100162c98252800300041f48eed03ea07ec2148005058e0b4c76b86611c82015c78185f911ca3d4c73681d106ba06745fc40579c820fa4015842503ea07ec21384290792555466e882f06ca4d0478d8057118e39b40e8819d17f9015e015829d1c2a39747a7400580023bb421284291d2e0014330866f059a0b04720805706b60d0431e40579d2e00cc00d802b04de08cc40c882110361f9c43e80ed1e06015c71a8e97006610a42128661028e3d0c049802b04de02d41828f4f0fee197202bc429084a19840a38f43012611341f4802b044607d421384231cda50840ce811d016a1f1c180824b1841001674b8001084a10a402b8ed7028e19bc1668f430582390422680931c8200cc00d8eed005609bc0768f030682016411982511032001499c824e81db1094213832e80b33904776842508520d04666802b04de00cc1a0823310324ce44af8f3f063a1f4c70a80ed103a20f441087e7061e0fb405a40579d2e0fa4212842905520b5c056842d1e060f241a08ccc80033bb40158f2905963b5c33080011c2a014c13c82d505a239044ab85791d2d00067768f290596198476b802b048637dc20c8f4f04f6000416a82d11c823a5c15088b10066399c1c4850d1032208440e805b00b2015c41687e7107a3cfc15680ed061e0c4405a86a7041605f448940ed81de11f47a240019e52000416a8e4080033bb40158f4f04f63ca416586611dae03b47a1883f105e20b4168934110323a5c00088c281db22c40568eed00563d3c13d86411e5237dc2128201083207d421384290846122c0af8ed70cc231bc6368c7105a23a5c3fb8033118615e440c88211036016c02c8057105a1f9c43e8f3f0562199407680e3022202d427084c9041605f444c8c7281db31c463c8ac7234a19fc076865b18fa0e5c3d895792c8d143676b802b0cc209bc286466180560b6c76b4601a67a17ee01f81528beb3ebc7ee81a1202117ce35c850a8b5b18cc71945798122143628685f50be6220c158450d846e10dc40c85fb105a0ac223ac629051a3964a8087ca886f259c11b439d96e62fcc09c8c8c83c30e4418a873d0f521b640f088fb0eb50786425885503c10abe0c482170b960752109c1f127250796384857c83bf1bb43728620822710a434e87a480fb084c05e81d680db3e347ca83491f1500be27093ad00da00bc36987890bbe176c0f281df0f06177403e8dc91b32044c23a8dd5086e3f049f48dd3055e180401742af8b664eb46cc86d329b6154c9ac8c49073a0aba23ac773005d10de10b8c4904362cbc2d983fb055702cc23741138bbe01b42ed84e1275a366401786d30f12077c3c185eb1e0217a410d8bcb18921ef43e087b7165e374c6e88dd5061a0ebc1fd8e25086d01f603e84e11bf601b401785df0bba11d4308866103e2044ca0f8c468227507c270869b275a01b401786d30f12177c0f281df0f0617746cb8dcf17920fec1558dbf0b8e22741d7811288eb13846fd869b275a01b401787890bbe07940ef87830bba11d436086c30a1a365c62385ad0b8e15e2286c02f0d7e13843e6850c8b5b373c6df86d30d2d143601786bf0d86138434d81eb0b0207c49f4860088eb138434d93ad00da00bc36987890bbe07940ef87830bba198410b85ad08ea294c530899d12e228d428682ab149d11d627085dd0f06077c0f285df0f1200bc03685ad08ae19840f7869b094a188433a85c708e91a6e3db85c90bd119d627085dd0f06077c0f285df0f1200bc036866103ea4eb436986f10f7a19d433487a50e1236fc6cb8dcf0d2f0aac5e446758f7a085c10d81f500da177c2ee8c4715721c2427487a50d1e312a2d6c661042e07bc9d686d302ae16b42e386f103d636fc6cb8dcf17920aac62345ad8b5a1e442f441578b92055a330c5f10bd63f043b685c70de106460c888a08a0f00f428345ef881e54122f2c6170df11256a158fb288eb129408685ae88df51cc3ae41139c4a591a036c11300da1edc3e0802f09c211bc2e394a1092a5952237c06d0f6e1ef423742af87f617ba089c475005e18c403687b70bca1c64157802f02261bc22f2c06d08ea176c2ee87bd1bd111d623a806c89d7086c2f5439d873a0ebc1cb8ba6873b2efc1ce8d64855f01b43db87bd09d60abc2f245ef8eba5354b2345e58bba176c6f48bd90bba176c2c6874889d701b42708791005e1b0c27585798b5a07bc2f544eb8b8e01b4017876d0f7a1bd2157c06d005e1b0c3ca879309c211ac2f784dc80db1384a6284eb00da171c420811280db13ac03685dd055e377c2749479166d0abe270802f0d26177403684eb14ca0abc7669496855f1a4c31893e903e60abc0f444eb89c217c40f881f32925125e36086c3266111be37a802e8643064c3a883e280f72374219406d80da176c0ef87830bba13842f893ad0bd24f94a3b81f303ea16cc03d8bd91b56316c5a08d5301660e843f9407b8b6601b401786d30f1207943c185dd0b920c8403d8b61177a2a8c1fd8d612ac101ee036802f0da61e240f281df0f06177403d8c3b1f9e305a190c02f0bba138453e8b4709d237bc349896b292e) (ReplayFast.packedGroup 6 0x1d2441345a58ce6169424f4749903e23a424d4401910a1002284c57324cd001616d8004889f113c02a8573000e22b4284471f86920d6c1af90aa8dff1bfc1a3835924c91bfe86a8341216d1bee0ad87e31d111bc610480b31ee91ab61fe86d90ec519861ca830319ed06ae0be83f5035519762de8f9c8bcb181c2f24431861a2bda203c40715b60c34653440786120c2c59443cda7a61bca130c55d2b85042e6079631260a30b2042c411088501f61e6826100fa0f34042888f178652cc5da810b07d601fa085c3cd00fa042c5f08085111e2f0ca598bb5130a261c34080d3268a19bc17b830916ea096c3108257175610a403f83bf27be0c5492787b70d910f360858be1010a2aa418696a7178509860428ec700fa034c17b808502162f841308b7504ae2eac1f4934505522f0c3d994b3082a2ed403f93df16ca0c54afa817d15c20f32164c21b0221098618484111785042e33f8085810a2aa45f2810b17c252d45e187ad04220c1c5ba826105922d9432e83fb282e3e74a9d8f0b17b90b26554810b1a5e2f82130d4b50f8234bc1f48aa9178608445f287ad00fa2d94a0b865d2a763e7415a94b117ba0bcc03f81f90ea24e0c1218257264a0f9c37e8bab0d5a0c4c378410b8f560c341858bc316ea4efc201840f11ee0fa45da807f16ca2eac18a8f5b10aa532a042cbe500fa10a44c3898501a6086c9a282a909fa2f8404293bf17860c245ba94b3056e2ed41f78261017a1becb1c408597ca101c5e187ad07d201f4069934505520bdc10d8429130e26141848b7504b2095ca5982b705922eac5da964f02161cf45e680850d0e09849d1807f26ca2f6a130c26117c9101ea5a8be107d201f4069934505522f94201840f176a09865b2865d27724cac330407d8852261c4c287950d3e1a545e68be100fa0fa42188bc3043a101c06984f100fe100c208840f176a2f945b2873d0f561974a55875f17ba23ec42a93b91eb60aa418a925b17560de413094a3285a080c05d8025010e3e8a203c431178601f4207869f179a2aa4063869517c2139c2188bc3043a01f43428b6504121c7ca0b80f70fd620143998be5080e01fc5da86ff1e762f52399c7ab28491c7e104869f179a031c2188bc3043a01f42ef869517c21e54342879f06164e4c201841116ea0e2403f8bb517ca23dc20e873d02fa1eac5d583152a463d6c5ed885d112e07b4a5f8eb4886301f41f4869517c21a7c5e6868508622aa410884988863580434f8bcd0d2a2f84271807f00fa0fa43428309073e10c237fc5c12bbd125e304868280fb1a545f0869f179a1a149df8bc30f66125c5f2807d16ca2c0c1fd84991552034c10d85c509c652aca578bdd06123c2c5ba8bb52a76559c05688fb02162154a7a950e89330c342738cf080fb1a7c5e6869517c24efc5e1849717ca1e6c3428b39176a0fbc271807d061a2aa405e8f470b6e2f7203ec8e119e22f7410885cb031201f45544497a77e2f0c34f8bcd0f361e544c38985093217549f3877b2abe18c45ea93ed092e1b14206807f176a0fac5ee88f50b6a4b3224cd3bf0d3e2f3434c8b650e3e17242e88bdd09322f5424686ff00fe054409f90cc8dff1bfc5e1471fa77e2d9434e879b0f2a261c4c2877b2d3a557c3628bd50b82243c03f8151282a04fc86946ff87ee01fa378c867109e0dba2f7c2150bdd1ab6215807f27be55ba353c56f1e2e15aa34bc1690e2a4d841c3867584ae0f1232ecbe50b8a2d922fbc55d0c6e118211dd1c523d20f248fd4145823e08ec1ac85f70289196e01f88fc84f300ac70282791d1918f63d6817f0b7a23aa2fcc0c7201113ee38783c5070907860f094b517a507860f08bd50f7e22245af821d2a662ebc9df93fb272a0fa42088389172a2e945eb83150f561cf47ad885910aa213c47d8fc517a21c242f685b30eba1b4c39442ab8f8610fa0f0d3bf11122d7c208840317ae2ebcad5817d0e7a0fa43d4888916be078455082090bf20aaa0f0d44109f63b1c5eb865d17aa22245af83b3172a2e941fe81e10c7913ee32d865d17aa3b1c5eb85f9043222245af867517a61f0ca8884f107d2100c5ca83c1175e1cf49fa88fb10aa3d6c18984fb0d6a1e7c34882d5289e598233ad3fb172a2dc432d8b8305fe19745ea86891d8e2f5c3d485f911122d7cb1983fd0dea0f0490d8efd08062ebcaeb86fd0dfe3f345e8465b8cba2f547638bd70f5217e432d82a9043222245af842312ea25dc06988e924b64d145018b952b562f1c3428baf07fa177c0f095d7174a1bfc1308bd126b23c4409680bb26f611f4a2b4665869644ba32ec65d172a550c5b887bf0cb60aa410c888916be17e41fe93b508064e549c98baf174a0e240be873d062a0f4442c8855109e23ec3308bd329122e0c122836f0efe1d7a330c7ab2acd196e32d865d9d8e2f5a32dc88916be196c1fa863c8cb752d45e9865b0bf21eaca999567175d196e4448b5f11f621549dc863daa662eba2fcc8890b8a2d7a2c9c7bf1e1d15e630286110df114361f981e089171d0c7b0442d86160914062868912221ccc07c4419876a1c2c398428999960a2218ed127063a3fca1b2d229204212c4921432382420c8a18ec4a70962458a188c66d093d05ae0b58202855b0ab48189037094640d2156c2ad2522129c94742ad896227c2118c231215a49ac1a390e0852b)) (q (ReplayFast.packedGroup 6 0x127c0f781f929fe17c224fcd91195e4eb465187b1093e2fcc34b81f305e20ad41658c0511551a5e9d68ca30bd617c42d987950f6e0bcc66382a9056a0fec66f8c96893f4f9410b849f03a119ce4dd8921060226d2325d61f2b7518166418ac9060231aa2ccca53060e039c04f847d00c6114c08180fd0c0a192ca3489bf16e602ec9d694790f2e23b42cc464ba8d23312302c2cd24b515ee5b3830515250c1e23e93ad060d127e165879505e50ef6302879c860f039c24f8307077a192c073849f1b22027c27f857a8c97039c24f847d24b6034c16682c8893f039c04f8f9f093e0f1435180e7013e33e405a85998b1622c224fc6a301ce027c67c8f9f08fa11ec1cd83c30b1a380424f86a9252e4544131c62f04c515ee35188d301ce027c23e847b1c022354993849e89ff13a42718ace893f453494892ab0c52098c29f871d0a564aa4ad492ac860f018c1e28306880f11c438a95c6860f36446d8964108ee0bdc3258d3c81cf114c11595750c9e291499680e711ba1a0433d946312fa1c3c9c7869728721a7c3db87a481cf11f45229409093e3804339932d08fa118c57080ed287213fc38a857b0d9e039c24d93ad11aa101c4888307164a366c6518db309ca123458192f8860f2b4c1838cc1195e16646634ad396a22cc45a485998b32517a203c40712162b4c184830d28be2b54567859990d61cec2dc848d10c21662569cad3159a2c8c58e848d09c61aac581c28722e12b4e1858c9b19423ad439d85b9091a53042cc46cf95c2018c24f808d001a50a4700867308fa237436788d595a62352367c0ed16424cb4a1c8715148a2c0c203916f06ea4e343678bb326ba1cbc59c94e711a620c42d785b312160ea48de96569217242c185830915392c863188b098d861be2581c8b71222163446987bd0e51235669d88d515f92b86031849f011a0034a148e010ce6291423e847b08d61a7c06f9349296219b434196550c121a9c19a931f1a264eb45704ae9990e0c2c57b4ae1916e45bc569cad315e60c2c6414ad386120c345644ac795a62a4a339c063093e19ca55ec309163d2ae69f686210cde4d1234bd3591a9e1a5a553d3fd16c604fc5cd491192222dca24fc47d0116291406982c901164cb4522822b00c6114c05d8161093d2a8e3b287670add29f63b5876f0add29e638595528e631ed43984a658cd219bca47449f80c6006c069808b085211f408194a3025a127c9a480ec94bb072c78049759b22586c4ba419b8c0e066a529c0632899289e1808c0691db058c09688ed0be127c63c4813326b125d63ea82f292d7162c6ef496789b6255e0f98fc092271ef49f248e19f82085c060489d913a23841ca838f1a75244655383071781242e5498b6d061a2dca47ec51111ef058c3e346e98dc61ba431048f5881e10f220cc7bf083123b63c9858091cf4c2cb4488f091cb4c2c478858d04fd23865cd838b1781237623e93ac91ab0c1c64648d3a2ae234c1858309164d234e5a783071b7122de59d88b7196d231e46390c90a8a4352463c5470a924afa461cd910fa922de1838da4916b0c2c1868c9c91670ff46c248b1997e31dc1818c9e914f31ec1828ad89147018c04648a1a52614c494c489d9a462ea41d08d66910b43842a090dc908b192c38484768e1b0a74abb45d789ca29622e6c7bd0e61027e23d809f0b9a227c297853f0a8a175c13d826f230246141b391888baf175c14391bf23820d9c8e145d7a222442c1b3910c8b9b09b4700409f84da380404f45a78e3a46e22cfd5e51e4e1c3226ac7bb26121ad2170c59f0ad504ae2b09356813f11ec44f847d221209b40318453096212bc251889d111e19b426a862f00760a1c137845d238200ac80588711d6e00f404f938b114a46fc2ca85a705c2467c11780250256235404644d588fa442423d889f0946223c336889d09aa11b425784b104da018c22988850bae00f404f938b059a1654422910f221a189c3548eb72216228c01282d5045e43fc87d803d1a36440c1e48a27145a22842e68f2d0181228e08b8021114641a401c845d10e2229428585f30d6e043488848a3807a4cf4081808c908b11f4884847b113e128c447866d110a4e2c2ca889d09aa4d1c166809f007a12c42eb84af04da018c229827b222e461416d8eb723020b5468d915d11421f444518025024604ac422908106864502451c22f19e62732422c117025645041e486bd1089228601e94d90119227e44f910504f645a244fc28704de46da44ed1090962128c447848f110a0a1c137900a911f223c143826f2375223e8bb827b220d0ae630b82b8910b44242588ff1110709ec802488188a611c4adf40d59216035417e82fb16490356574830719f5033e06a80cf09391c36229847108d61884386851d0b02034401285191bfa02aa28ec45308e2058c2c0851d0c412176141910104f64542141c287050521668a8871d22a5090605c8240907b1a54072482f83c22eea413c7930f3e1ad240ec7732ca91fde920871d24851fce70c808c8fc74fa43e081f129761ad478687e18d2659023e9c7090e611f364b1879f1f651f1e38485808d57138c355444589d211123c4c7152ab91e0e8fc8347214d08c6118916a8eff0af43b6c74f07cd0ae615c936e8ebf0fcc18a95292a823f12076c0ed2871132e26593988ce7002c046449f893e) (q (ReplayFast.packedGroup 6 0x23b638585cc913f01ec2d9861d0046115422b889f06660cd453c851314fe29cc39d8fcf27f603d244fc07b113e55444d1489f804600440cb8139029a42a41d0838f01ea1064509407b80f614260e686028a07408c255925287ab114422984570a1249a203dc07b0dbe227a0a1c58b14dd01ee36f83e90b661874011860b08aa115c369877710861bcc50588ed06660cd428983d513fa1cec0a18389076a257407a87ad041e01ea0a1c45708aa144c4fe83c715a627e422989290ae6140c0a188cf229224cc83b414388a2114c22a928d209e45848f192dd21ae05cc0198143191e4f52494c45708a224a494990db126705cc4ae492988aa115c4678919a00212ac8b948ed8c3a182c228845508ae1bcc56989f911da15cc934902b095649c2476c45108a611549369267095640a236fc52b00461144008845711da1b7c68948ed8a5618743058e54913f508c4fb44a189425662447c1cd0299210e2b0843e90071c2c1c047d7a67203ea3c2c29d275d0f2609083c9064a4cdc9ea4781830e0f7a0d6c1ad0412519a37fc2210066024ca7946d78882283a322c89f111d180e01180110299165e37995510df110fe01180110dbd09c63df843e81f7191407d41a784ee09c207ac1a701ea532452641a781ea29340d3801f0022523406041a7926603d452681a70b2e175436b45978162180c4a3845108aa2ec20d3c0f5149a161451f80b10c06251c22a8457034e405c2cb901a834f069c0588603128e40720d3c0f5149a161451f80b10c06251c52189d1126603142d985d50ba2266c51c84e9041205fc07b87eb100a069a36bc0b31335180e07a8a4d09fa180c51b468b88a2114c24040f581ea266c10b93e90ea6047207ac753023a03d4a34893281eb115c22a8753023a13f451b86d70a26288c05889d1019a171410480b309ca12dc40487ef0d1603d236bca3f0b8a02c44e8848d27c6230444a8f6109ca138c4999469148513f622984550d2613cc26b40b18dae02c427e811c8daf532405845858b9216120d3c1a712dd1b5620288ec8d2f1c7c37f468b80e22dea32cc15b083e20449c346438bbe25ca2cfc79f05e5130e30e860b08a2115c37985648163130c058458588aa115c42144c3ad4e52d408e445ba0ce3f64074924a816302c434a8b028163037c51b89330c3a008c305801108aa115c58184e508b6288c2898a3f091a130c32180b31336085c59c8409030e0ad42cf879907be0bcc16b80b100061e1419944c381be28dc581845b1446130c22b84550a2628fc246893309ca007c0088453018252c42e98b3903fa28e43cc85851476140427b92f68c87115432c44c388ae11542898a3f091a24cc27284c30c86196627b905a8c87007c00886970181130e05680b31336085ca96445b9266037c51b84e51606116c2618a4c88b7116c49980df146e2c0c00f801108aa1cf434b899b0182082405985c507ea12dc82f8803091a2154754951b147d116e49980df146e2c0c3018a4d15c2116a301c93309ca130e27b892888b716cc20e80df146e031c2ef845308aa115c39e845b133605f41fa84b71006215445e87d70302056451f8ea90b621e642c28a3b02ba25ba22dc73d0b66037c51b84e5018e24644ea85d3147e28e42468181118222f4445889511f6130c26287810c861a2c22d44b7816606aa22dc6a3088e115422b84b70eb2116c29c86d70daa180c468865925f52cae09f86dd2b45170e3d585c328a12ca615a82d69607037c4998a371486007c008845508ae2b8408e948d133603045818a3f0e8a17242d44b03926602cc34384e7018e114c22a8457091a05fc724889912de05640ae857f147524a6499801f002211549f384f51336030451f80b3125127562e589d495c308344b740df8d3e114c22a80df09bd2b4e38495c8959f07bc2f64a538f825a3a4eac1892a35255e22984550d0a1a1c26f8a509163114c22a80c5018e22c246ec45308ae056c0ae88dc91db4c4ca2148dd942215b453348b194a24d0c4ea48a38d96148244fc3fb0215223e08596311a61220e8b5929906a6438242ec85d06b61bfa42ec85d21060d14837485d86860d748a147e389564b3a3d8c76f0ece1e923cec63115711b3e26488308d2f1f04a3a459f8812511a2ccc1d1030e0142278c18f2ca10a0e1418fff006a458a141c0330076414213bc28304ee21721e1c89f111e12ac183c30704de220a183d00b050e3fc2118d0ad0461086610c8c8281cf086c7e0409f937e26d418189ba810f021c70c830708fa039c04f80870f761ad43cf87290cfe18c40318695275a19cc34b430780c6021c07383071b22237423e83c312ae0bda24fc3a1071e324a1e1c79f0f2a19a49b196410e5218c420383ba860f039c04f88dd010e386463c4219991a0c0c635411187c60142068c6690cd61e92043c8dd01ce027c18386cf19461b3c18380e7013e331423e849f16e6021c6638c8d237a086c2d985ea810f11f4073809f093e0c1c3678b73198a26fc043859908f6018c0688ca3075e162c65f846b0d0219ec203859f07861f5415640d196e633144df845304321ee42788111078203442c589f1197d1b3ea34849f8b320c1c073809f08fa018c451800f007e127c33f867d0d2f114c3f193e90f8207c410b86b50bd252ec3cf87e10a0a176224fccc515ae127c9d68c78893f) (ReplayFast.packedGroup 6 0x182c53386f908a2115c68981c1111d1bee00c81550cce1beca4689528df705543338953042e223a333c589134215d610b948d111d05562e8807b8d1613dc08e40198032199c03d4019803201ec2c5858702aa22fc05989770ba2262c48e83fb28f21f1407a415587ee0ff405880f5275a138427c84ed12ee16cc2e885c713d2253c5318a87041205fc2ba407b8032060403d861d0c161864309815514fe1744533858d12f505563a98155127e140ea34811c82ab055453b83d31bf213f605889d882ab055427e8a5509ee22aa00cc18100f611542818a7b0f7a006453385d10b8e29fc539815501be295424694ab208a29dc0599469127d037e06f951309fa276449f83d314ed05561fe89f88033065c30e80230032182c30c8613002214ac0aa86fb016203d44ec93c107720ed44bd814f137a09a44fc8a130666266a0aac52b0046114400888cd1232055486446fb87ee27e2281c19700f6008c228801108ae199c37d850301ea0fec1fb89f702aa282c3b98d128a07065c30e802300224f0442181550a060ccc1da89870b1229ba281c93306b2140a421c07f109a16244ae46fb8cce065c0c0807b0a56174437d80b101ea4f043e2821d10860ff442689e52a0a4ed454583d3129521360cb861d004600441da814d066624cc0ce88be908718740118011151e0ed44c58a0b029a0ccc494466780f6199c42688429233008c00884570a562334297815521a1233622884570a66151c95c48bf88a2115c45f85732002233c82948bf88a2114c82788cf1ff9224e970857325b92136255845108a6115c95c8573256d1bc627486f09087114c22b90430ae6412237dc3fb07ee282a333c45308aa115c9608573259515d624684211ec21a340668893113222fc2ba859a830301ec229845508ae15b4ae4857f15a61bf43c987990f3e05640fb81f103fa16c426f86670dae0dc4428884b10c61bec4c38a8514be06044d7820702fe17fc4f280b129a2210c547418195a6114c22b857f03fa1154ae4879f09be297c0fb87990b622a1437e81590dae0dc4428889710c207c43c985b30be213847b0818113ca2ce451746fb80f6572437e845308ae15b456987930afe07c433381590dae0dc4427841f03fa11543cf84df03ee1e642d880230022210c37d884d0bb2054c0e8484d8ba6269c4cf89b30bb61cec3d488cd27d21a1c4d548438ba20aca37dd5c90f26114c22b857f03e217c427086fd0ada2b4c33381590dae0dc4425886310a2225c43081fd08aa1e7c26f81f70f3216c42d986fb12fe262c36f89728df7114c22a84df08ae16c4103875d0df6210ca6893bf01e9210e5318f61150d1d7605894d12c8e0fb4a588a328df727a44e989dd0dbf12349f146d788a6115c2bf81f12b921e4c569856d12ca28742c68a1127d251e49c285d1143224b44ca8a1f1bf20f4c05889ca8ccf0e2436b42b388a6115c2bf81fd08aa57243cf84df03ee1e642d881f102b21e4c2b682b3087e25fc4b28973083e4fa4a4685f128f2260c4a984e1123a1a1c0bf848d0412031c44c443f88a6115c2bf81fd08aa57243cf84df03ee1e642d8879315a6008c008858d150a297ca469479029e26bc4a5813b016612347f342b388a6115c2bf81f708aa57243cc85b103fa1e4c569856d142229bc4bb8a69083e176ca469479134224ec103817f11621bea03dc5b308a2114c22a845707d21b7c03d82b30ada57242bf8ad30f3207dc28485b1087e1ddc2b58a1114de25dc5348e8910a2202ca4689a102fe4e1a21fc61d0c16114422b86f30ad62844537897714d229c4a748e890e761ea43ae88ef10990ace36f82b312ee10fc36f82b30cce29bc03d8e191276083442189a1038e223e9f4811c908729c42d9845508ae065c09c946b0bb2144c514443f8dbe0acc3338a6f14ce01ec21f845308ae25dca468e19134224ec09c80b31fd615cc7f246678dbe0acc533858b12ed0ace0118011111e0aca0d4c45508ae50bc0d48a2b0a2629ca142c28504de3eb20d4c20b02fe06a2159c2b3071201ec30e860b28461b4c3bb86f30cce210c4b780f5123229cc5438a151f8a212c43194d10ba6269a421c07b0566508c36987770c3a182c379838907d2210c07a896f877225ba4cdc1392b5925be5bd8e19281524a64d98a7f027224ca333c38907d216cc1da80f50cce246622a84570a26173c20b48438b661654333c5d30cce26cc4c58a87027205fc1b093a9270d199e333873b134e25fc09c95d129a1199e3d68fcf0eba254c483886d29a10f5639d8fce856701ec30e860b0c32184c1ea897b08a625bc4218919133624a415984ab20660d4c7f242b388a6115487183532535024e0498667056524a62288453251a0d4c86b491988a2115422b857312522464228845508ae0d4c7f590db0956439a4b7c45108aa115c4b789d10ae64bf483284ab25d92746228845308aa4bd482c84ab25bd25be228845308aa25bc4cd8355253640cc255928c93371144229845522c245b42558ffc92df114422a84570ae624a41aa8919923245924a3c871105a4f52494c45108aa115c94f903909564a4a44fd275205a12ac935450388a6115c89e8573226d0f5630e860b0a12508c36987770de6227c284892907aa140c499c45308ae42cc2b990ae8a0711540b9850292531424a11861d0c161ddc37980230666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c18a81392151091e4f186d91389037e117822d01be263c4e28247062f04e44ac4247845e08b406f840320fe0f7c0f781f907c21e44220831713ce184c11581f70f320e1c4e4898f138a0ff424589db0b7a091a18bc423001e4d32123c9c5122e187c11782290c1a0074115800f21a6435485590732112169437985f706320c5c86683b92192124424989b5007618bc1234613931e27141fe822f004208a40078959029a04e438f90728917064c245460b842e174c0e946038ec61df43b045f5864e0f9a2cdc69f2c35161635886b3292d15d629991288adb190431482750cbd159e38386508a5b14b46b8923709464892296d233247e12a49104509869253ba281c5450a624ba2280c5410a7e14b497644c38bea50ca24cc3f51a7d122e117822d0ea20f9a237c20b041224c222bd66315f1115606a8c7888a7114c1fc83f718b1114e6a883fb182905160ce814488a322dc45a8abd15a110fe769842e883b242c488441b800e1b943768f80880b52c40fc891487ab1eec39443c98d12122c5c342b38f761caa141c79b0ef5078e37b877a83534c8481d41558f321dea0a1d2ef20aa12b4971411d883a1ebc08e40118bbe004208ec6870e7d03d6835908d0692424a06fc4050f01032e1d283b100fd032644b886109c612340f1873680231a3442f400788a6115c008857f03e2001cae487930bd902163dc8084804743c486e853325d1007e34384988023001c30e860b0c32184c00f897b00225234aa784c314f616345334011800e008c228801108ae2ad400f89a30c32184c305861d12f6001c01184510022115c533814f027643c486e80b18a5a436a00fc0070046004400f80b115fe053c75887bd1c3203249aa80f50bda17a4769841b03de07cc270951b019616240ae89a114da29a449d8a5112ae22c40bf95b4819725fc4bb811d12e502c600f800708a2115c05889870b0e032c4bb40b1800e114422b80b10197180c2b3401f800e007ca4684c3016225dc2c38986816316240a1401faa9e001e06481550196037c003801f002206a40608197016106a6228845309f212020aac007003e004470c846f0181047622a84570a021234141854721cd032e065948d0aea0472065d5c90f26001c00f801128f2030203dc8a10a8a14bc95740198d7a0f22003c01902aa171c2e885d3000e16cc30e80230c161864309801100060534a1186d3279e2b4cae7897b14fe29cc4fc83d501e900660aa801915a63864064893f0d1629dc23784ed0352268a00cc45308aa115c03d8a6712ee57242bf86d711ba1e4c3cc879f03ee07c40fe841f0be251e42d893e909be138449d8a6914da294410688b112ae123408e889902fe006203dc0cb14f6261c21f807a8197187430586190c26114c22a84570b1a25ecae4857f0dae032437e87930f321e7c0fb81f103fa107c4c185f128f216c426f87af09c224744bf89730c8612340638687140222543c7873b13160acc00c8313019513f63d693fe888f0ee4150400782aa001a141c45108a6115422b889282ab03240aa82831c321a2c27084ed09fa111c0ae85890bba16cc22a845714da199c49d8a51041202cc06386870a0629a42898585145229c420e817d102212da281c17f091a392444c44fd82aa0a0c70c868b09da115422b891d12e6111c4bb811d291a16144a9897f01661404246905c888f174408e41558b0e162c0aa89768193114422980c88507114422989870b1229bc2e8811d019313dc24040b18162261c2c484fc8163161c2c58502800f032406f8007023a0066a4685d112a60a0c4d0400781be57243c9845308ae15fc0f885f109c203243cf845503fa137c0fb87990b621b5c20f815900320c4c0cb80cb040e0a0c00385d114d22944536817f091a255c44c9479018e24ea003c0df032e006418980c901960a0cae4879308a6115c2bf81f10be207dc22a87990b6207f40ac879f0dae2b4c2b685b3088e001c5438a8328f2250c1e98df901622772223c4532b921e7c22a84570afe07f426f879314b6298ca3c893707a637e405889d2800f081c270841f09f2001a141c45308ae15fc0fb84552b921e642d8852b087e1762065c19708a657243cf845508ae15fc0fe84df03ee1e642d886d7083e1bf456985b300461144008898712fe25cc4c187af0d0e1cfc4b483e307d252ac4c585d10eee25dc0a78d128193114c28480de800f114422a848d050605fc2ed8447000e2304462889510da204ca8380c7124a252cafd875c800f05fc11388f90b361e1c0909587113222b406480cb000d15d6229850988ae57542bf450392a6174c4bb44fd94de174c4d740df81be15d44d1446fa91a047206fc0df14ce187430586190c2625ec2c68a7b1c3224fc34584f709da29dc0d4ca5509ce11bc10480b3035111be186830509f906a634380c70e6603dc53f87e90b0a2244539848d1401037e0d4850901be29ec53f87a907d216cc2e985c7134629cc39d817f0a0624fc10480b308de1b644fc40df8352142453f83e90b66174c3de85c7134629cc06f817f14aa1234a5593e314ee2314a34880d2ac224fa284c45108ae1ddc284856a838312ac96841a98ba6268c2d993bf01ea06a42e88a7e8353187430586190c260fec4fc897b0272517ca7581a883030fec9c394eb28bd00660c080190df6268c2e9948d0c3a) (ReplayFast.packedGroup 6 0x446a36bc2290456183430f86f304da1b5a376c8cf23251b7e207826e8daf302400780170fe5142601b86bb0a111ace3598961074a27aa359c399071a256a30ec7ab0c39091e3d682468a07150428146458b721b7a1b4c42b0c89027e1b4809e8c7b0fa442e462f87f618f22fac18b0be909e6706827884a318bc128451f853220d20c6c18d0a3d1a2e382938e8ce7001c16c8085286d199e1fa8b168c8716f4ad3461d860a364a1b9c5dd06e50b0e20f82c28c330fac982429191d20a4218ecf0704de187c0108229001e351cb3e8493039a50fc293941b170a0c744fa83648bfb10541374441810a1104180830514811106b38808484df1104a46826e88af13a467b44418882115a2e7c021001e0532248c13912351106a64826e86d3021417d82ff14810c5e0f8838685c71eb441b8f4b123d0b7e27693c684df0b7c13789790042003c1718a09062e26c41fb814d131204e430e431794122be404280df017a28c44a683eb06020da42fe42e388820c5c06f82e307f21242171caf9062e057c05e80df032e1eb41c480ad0b9e0da430c873d0eb6241c43682e311fd186657c80bd01be021449783010bfb124c90d436986d202141178229045608b433345cf810a27b449380c5060208442fe945b09c23c1c4fd43178f5a0e2457c80ad0c32173c10583170c8627ec245953f13d9190e1b48229045a0214117822b0c86199e98d8349222a0b6c88146438f5a243230ec085045608b484c908f05b642222e7c61906d21eb41c48af91322173c1db899305c60c5447f899710ca122c47789a50b7236222e7c991010a187c306822b045a1bcc2e789ac8c330fe41fd899087971f049c242e38422083c48d80bd12a10b7e1378441045e08b452582e30796288424583df0c32037c51e817b141a176c2dc844113320214010822b001e27bc4b6814d040e04e432c909905be42222eac22f045618721e5c441045e08ac1e58a0d0baa18761db88028bab11044f78a4b010a187c306822b045a291c37985cf8db2486c8d982db23c10f2e2208369062a27ba1b4c085045e08ac11691cd23d60b6c8ce42e395f2110452582e3126202f44cc83fd13dd0b8e2208a4b05c60da451042e381c62be406f966284df11042e782e314962884137836987e627ba137c441137608a4115836904de440c14391b084df0214114822d05b609bc88a4369845211041b489ba85c7173c2208085045208ac17182fb07962be405e8f250fc90f2e2ea82e286d308ac3f242e38b9e1104042842105b208bc115822d138626e430e87ad0c8619cc49091911dd6471c8f580c50422091c17183cb10d6218c0f688cb02b20da437e8387136d190e57c80ad0f5a02f44c6820b2a7d1756114822b0baa302230ec9c307de26e22e7c22f045a0f7c0c3822905ae183430d868328d2598a220c4410b9d17e6117822b0bf11866117822b045a0f841ef87992a71173e2e7815e8c2705f459545f9876a200a2eac017001e02322e7c7c31e1e115a2e4c229045630222e1c935016626722cbd5510789124e30f860d0b2d12464f78a0907de27b21e8cd0f0b961e44a3a43198e7a16e4246949a84ab09544ce8999003f084400f42558166082412a8687018e17e43998a4a84ab29846fc8a34835f0fa40d7840b07a2095405982090632298452b863d14690f4649a894d128252ac48f41af87a224d44a0891f126224bc2dd846f035e52521e8c2550166082418c8a57146a28942dd87b317150c6634380c70bf203dc51e945d0fd109564ce89a513321a1c063848d04220954a4a424787de20da0d2c4e309d224d20c0c2090b850216116822b010a0bc4ab581f30f2a4eac2f681810ba2057a0c0c085045608b49d5956b0f2a0bc40f985ed030217240af4181810a5714115822d275655ac3ca82f103e606042f696630bb208a4116877905ad06063ca94750baa057a042c085139e08a41168247131e082c0c081a513ce1eb41fd82d7062e02b44ed848b2a7e273218bc229045a0b5c056865c8303091c0d289e7131e02144e284170302122c4ed41a58cfe0692123cd2f0349084e96c915b0692498a0d2c15f034a52344c741a5938a0c5c0af8213034a2732109c22f045a102c83f41a5810a273c4e289df0f66084c0be81a502be1edc05994791245060604289cf02fe16f40c08958842702144e783a112b1037e117822d08121e02042c21d01be02144f340df8922084c4e48319048e037c4e6861f045e18343a9873d0926263c10a840f2a0a277c3d5875b120223ec4248855138a0c54765952924ca0f4409b89db0df205ec2e781d48927124c4e244918426272424889588927256410382131392037c78c89cc89230e3c4e2421392b208bc115878913ae084c1da858b13c5084e117822b07020dfc3c98212848f091c18cc0df139a27141f883f30632279a220cec72a22057a123c0df139a08bc00b800f048e263c4e2844113ce1b644f184911246124c1da83b91392256404689b5062a01dc2078fc689272714123898f0da608bc114840f13c112463df8fe88883091c18cc413131d091e4e28959048e279c0cb80210452003c09c814d063210448394319845e104438f4247832e0084007824712b2053406f89cd045e08a41158319076a0ee44e489c5136a0c5409c906f210e09bc84a4319845e08ac40189c9138a)) (q (ReplayFast.packedGroup 6 0x10bc433886b0ffe1fc40f6817901e6066409e89a92aa229aa0e4c4e9130106be114822b02da172403982a312a901ce137822f004208a410f822b045a003c039912f22360d2c836814d039207347f9912b035e12d489041af84de186c20a8faa80e701d403984bf035e47e48e58783029a054c0e481cd0a56408492580eb0122490c13192290ab2491c09087cf0d7a113c91d84c9246106be03a834906be18b48c69095029a054c0e4852b201a03ac8f9823704c620648f687c908ce11e48f7416d845e08a40b6414f84de104400b800f01ee02342fc80cd003a09bc04282290456053c17e86b3034a10e40d784ed1f79053e07b85f9019a09bc04289bf136e2554182838f034a10e40a781af89c23f020d2c22f0452482c88e834923d103de1dc8978819b03dc066801d0d2613bc7d9417d8d2613bc35a414f924202144df8689138609bc1f483d321ea263420789ba81ef057c3ba826e819b09bc30f93ca803b03dc00e80cd029d05b67d094d71f6905668c690fd0692466a0a7c4e109ca4eb451a40cd803a056407b85d7019a0074042830101ee1384137861f0042183400784152cfa3c1c6a3849308c205b429381cd2835033600e80850602053c06680f70042003cb3184e50b8625c40a681391fb905b62728a4e829f00740a780f6819b007406680f6829f13944ce40df8412171425b40cd89ca27ca00ec92701be247c066801d129a021430f822f004208a4306822b045a003c0a7844712921bcc48d814d0db204e412395f101e9053e066826f029e100c497415d8f1211da0a7c14f02fa24aa0a7c921010a08bc00b82290456003c1228315231a43fc046828481bf1b7c066c159128a1f0406680df125e24c400e894d126a03dc2708f570b6e2502066c91f08de24c40a7891f003a25343d68085126a033407b802f04de0fa4210891b02ba24e42e389410c8a05fc46088c5112a203443688132bd205b4219415d8b66247c4a6852b027617642458667125d053e0ac894501ee1384232401d81ee138400e88411271007649a80f709c209bc010801d0c36003c295849d27ce13d448f814f1282246c09d85c1091a1de48744159834a03da07dc085060a1a2413783e921ea27ba07bc0fb01ee1a8c0af40fb84de1044042815901ee0c1407d868904de0fa42fe90f51331056607d80f704de247c0ac84151299056635186df088224c40428689124e33bca2f891a81f7021407b86a30d1203ec0ae8935125e03340d7894d0f560954220815884ab021410e892702fa24ac18a850d1eb6252442d953510723254490417d845e08ac3c485f9127a246c2c5894882b305f404280cd0bbe09bc1f4822f045611bc498843510d6218c2ff939f1196056417386fd06d60e1c49541af82fa0214351826f07d21044220846f1262249c3d98435092221ac40588972bd10576137815d0822021407b8305032e08bc11481af13de173c12a909520da0d243ba878284ab04e44b641af810a0c14344826f07d243d20aec0f702ba021418281970042003c0d78a0904aa270c36b814d048e262212aca09032e187c010860d001e573c0a689890de6091e11782290272073e8539095069241b20d7c3d3010906ae0a6878282bb021407b8305032e09bc1f4825481f703dc24581970d4609bc2018441035d03de04281cf048e251407d8a8d01ee110417e93fb05c626fc1dc83b3145a2a2450b850d13fd03de5468945135205741718a2d0166082404280c501ee1fac40285c503550b8e201826e82bb2a344d4826f07d2105c520848b0f5a0b8c54088650e7616f4a3040fb848e29640e789a904de102c2088a2d13fe1104520817d128a26a410480850d1a09bc1f48981074210fc778886b0fe2225c2ff886f1cf605740ad807701f5091e33f81cf048e249c4c88a090f8213dc18c831d00fe1354a5a89ee89ab1ea413783e9010a0f460598f70863b13dc26a43199412021430f860d0df217a49d685c713de02cc4fd83010c5d091e3e0861f002e183430a82470de61be427b85e90aa615740f584770901091e11782290b9e13dc77141cf84de10542498247039e0c6449341cf84de1054249840f039e27bc18cc4f704de08bc11495631a8d073e04287c104de0c040e7826f082a186c00e849d09ee0c72123c61b003a09bc20a840f093a10244a28a59145a2a342208a41048e21ac43083d106322a02035c6312bed019e0358066913320dc0e94893a2be0d2c89940dd81ba0092309c73d0c25144e9cb85129057012c094855902a503ee41580fa892b191c9634007800e1252447c00715711e76003879c8dd3001c3744877800e518a42fc0072a410ae600382b88cb7001c32d41df800e077a283c0070a0d129600384a490bb001c43b4191800e064202bc00700ad215600394ba909b001c8cc4843800e524241bc00729c520d600394829023001ca6147f3800e34923f4c00717f51f960038a068f73001c762478f800e3bfa3bec0072abd1dde0038d5c8ec7001c7c04761800e4fb23aec0071ef11d660038c1c8177001c05d4749800e50aa3a0c00726dd1cfe0038f848e6f001c9ba4733800e4e8a0edc00703b51cae00387408c43001c9994167800e059a012c007004916e60038620819316e434387ab0e76032448287588e3f1f543a48d1729391c1e9d090068df711fca6d46658cca) (q (ReplayFast.packedGroup 6 0x1d6ca6a945e900709bc0eb81d9007e20da3ffc1f7015618823f8ce390ad11fbe2928d128fdb0f940c5844507c11cce2138621004a080c0978386831b0094418818c8763006c41843ad894e4b3a12ac2552a610e9ea54941d0b71032e06583ad073e0e9c5e143ad875a01fa0b1c1630e650eb61d883ad17211fae6bc92a9096240ea3edcb6f1962162c65547d9a01e480c25891fc8f9f342c7f947b3a02a12ac9154787a24248a41a491ec8647509c191405380aa014c8d443dd884e05a438a820307ba1e923c1cb6916da0e8c5ba4753885e12c425190168ea3209c1c144f5896a481a0bbc17302ee3e62233c4f508ce0d54877474f8c2a0e0a3a5c615070d1cce288857e8e5b3c4c28e86cc8dff0204a5c46f98cea0f9a370c61f21ed1b7ea4b86c70ad507fe3d081ff0b051b5e41a87288d1f1d44a0c43d5906a0f522ffc68f0bfd1b56a1d826a8d9303843994107a8061f6c19940ff820e03fc101443f8bea10fa359c6150f49019621482f3268a0194134455980261562351c6a901e22b5a34cc3bb26c5021634a82d9010a10a43dd88350f491a5e043848084d3500c134468da29a4524260914a8ceb19ac3a585b88ab300242ac4665aa161c442dc439595e62a5c1ca8aee8c8b12ac8bb4637967e2bdc59e8b050a1a2c42317c7c1294918aea5b83e70e9e16e2312c429092a4e9a252c4a5108d187e2a385490a864bc230ac7130e1e16e20b5c1b302d5064625281910b5d183616c80850d3a1a642ffc1df261117f63da82d9010a1c9408986e88bf31c9439387a48bbf19bc2dc45dba07a1c7481f4135826a19ca161c17f0585175e9fe8aa703c1175605080e08b931724391872125b5173e7098ed50fb23ce22e4d28b0e3a4a222e1c6510e5516f614e84888b3b167482345a99f6205c4844459d81de03a47ea459797023f2a2bbc24300561b241be80d10b71156600a884c8aa707e40f981d489eb119c83d44f38cea0efa26cd28b06be42e2196c32d0b7113563b5949689930dd49f544c586ae457a25fc9630e5e18c441a444b8896199225cc05d09b112de31b85571611124e24984b7152e04fc54844b7827604f4558449395422bdc09c8aba892348d49159195034a47c2245c1fd026911be1a98357225d11a625285a888cf0d4c1ab917c88970d7c3c14447826a0f9419844458d920cca220c35b068249e221fc18f004910d6225805b0dfd10ce2f585e903e2556a217d0132442129c90f43d182c204d21e7c697112641ca15fc2bf031e53921b5c633111d0c763db94cc8633189499a4301aa92058429442e78a9e23249e48f1e85c700fc9a6428f86be3e9a142c203106e4d32139c55b164109561c48ef9051e309a123c6c72619091641a872c8447189437088d70cbd06ae01682731d15025e31581aa800b11341118097000908a609381cd0331087e01a845c83db23c409e827e83930024a6341af807e39a20d5c34b08d106962b9816d0aee561a0ccc03f029905b62b9937282b300dc671414f86be01fa07dc89710a103de0bf848d0972221c44888bd098a1e1c2ce40f38cfa2152063c17f0bb6031c9a98644819b138c96940738016500200ec03d1739005e5228f10801f003c493800f003a282433f89ff04de10444f78415002e264200ec00f124e007400780f311be01cc27489fe80e727fc03980cc81e70074279875302bd033604283d3132101ce137840f01f5003e00e93d9001d00be3d58444802f1ecc13783e9010a13a41e8400f802e08a4115800f005e01cc0cc892080e700bc07b80f300e62524066822f04560efc3c4893d0b16246a066c26f076624ac066841112990336066822f004208a4007850d0db224bc89786d5035503de079802f00e625241378441076624ac2088403129a143449740f3805e01cc4a480cd12360ea40d293fb088101ce0178945019a0214117822b123601cc401892b071e069422082ff01ee2482039c02f1236251406680850042005c114822b001e01cc490808d05fe05b4079824512564e742fc814d0b2e054a039c389077200bc4a2844104de0fa44988e1110ce1ffc48d820f0baa24ac0ad822904560a8c0388179027a04e449c9551123d00be017814f02b2286c03983cf002e08a4115800f138206660468c0880e700bc0ac8985151206bc04280c5019a007452383a10f6606941e2826d00e6087a0acc1af005e0334117822b033207b40ac8789077d05660e480cd035e00740ac858b14e9056627484ed02b1072606681af033207b41c481c9010a0314114822b130225b43d782a300e2087e27493fe83db06941d183a912d907260cc81af005e03341e281c9075206920e4c017045208ac007808d181225520d7c14f010a110418282fd142e0f3c4df414f829e0666137841102bd0566117822923e6490c1a49126829f0d8c01780cd08824c941df81a481f33fcc8068349204103ce117822904560562017c14f0882021406280cd003a005c114822b001e06bc038808d05420e2401780f3130225b43d993fe81e700bc114822b002e003c00e80cd029e11040d7808d05420e242ea8071010a031413783e9045e083407c87ed0fde1ffc434842f141a056c0bc813709da3b8a017c2290456005c007801d019a053c22081af011a0a841c485d500e20214062826f07d2108401781c9041a13a450b8a4102b6) (ReplayFast.packedGroup 6 0x1bacb2a4945a75a0f124a1d309088a073a4a0d5f3292d0cbe2118445065e250419946138f56184a49fc32b070d24d684e923106ba483a018c031007200d47ee493389721b4245bc19b2ca921be5748d4c8fb71f6c27484e315e91f6e57e84e51a8911be237906d06aa429a3c1d12506be427a17dcd3b05f6335a303c60722591a362f296548b0748848939243051e4282065c0cb0f0621bcb0a8ca48083380402094770f26579445b80870b064eb447c80e7078a1edc275964f0902010c2fb8fab1c5619bc4998277070a0e6c3ed868d286a138c49a48b78082039c9d683c528ee1edc3c984eb2bca23e421780430bee3eac48d893300fe0e1499288b684eb09d48ca49398d161d8443244ffa24a47c41a4923a897304a40cc4201824e2d5a020c8f90082080404389390086023402f806109724eb449e884d0f3e1e542c185e9127e23541e28277286a13fc2fb846685fb0bf46468ac9060a31aa17ec94305fa0c2c66b494395fa0bfc56e4941940657ca49cc0410d2e0802020c04127a2248a100c8f9085e010c0468061275a24f449c93ad078a22dc0d396850f0608042748173214124fe9d689398f7a17a42fb8fc9261224e4397493d920e3984a6d819892774c243de872f1f9224e6aa383ba926f56242fc46438272190a447c35f2b49181e852835f24991376213870b01a1112e393888e839f112c0e743a7a90e0e9a24dc7bd0bd217dc98484dd093a126c30385c703d124d68eb90bf253a468cb3392ac9267183c53293809263407c2539238925f4c84818403b8e6e1cba01bc03b006d24b6068868283ff07fc33246b3884e1aca48fd1fd223a247c467428b885e11f414547b390b2233c32fd2970e3a4a62145c8131f4a1c8c490828b0c5208d440d887d0cbe18fc3d9921c92433fcc89084ab2249207e3cf884c8cef25d449042c18cee0b04190881e92571a2c43b49298d0221923a6d61b093a126c3a685f8922f308c61c8b5f18aa083c6014915922e24541848bea924f1ebc37849258bb238242b5424bac3616943d24201a1ca092c10049239cd6023201bc033006e3f8a477c63f11dd14268509127248647cc2a485089243207c1908146922f245c61f453ba3fa425c29d9204813f1f3404f491d923a363248fd47f241521360398907109a1152432c7b510c924762a28541244915d62ba906c923330bc62c83ef187124464889226914f2464453491b9aea482438e920a9233246417f830b15d5246668a82fd169d229e4538cc484f71d8417b4031a02600c484d424da5024a2494291a123a209ec354824c922f2fac17d8c06922b2fac17f8bfe8faf448c87e87d710e124468c982752241034eab980612ae2034c17a490d8b1632d2485d6550cde0b5a24bc617092d241e006940691f715bc2b585c70a5123e627b80068fdf14ac3f748ef850e540a46fc8df0956401246ec8cf11ba4492475d229247612ac81048dfa5c645dc467917724e60d1c87548dd919e12ac7f948d991b223748b384ad1ff5237625484ab200523667ff9163096a45d2447c72501a2077a389d469001e22b438787130fe5217e8a58ff70956451a409d201201e12ac8fe481183e207421b5c7cd06d5184e1f9861288371f3420d43c989c60f223cec7cd111d19863e6879c841f083c330405784de015a2ffc6910bfd0b9e01c82e68fcb55ac42f42b98c0e0ae23b1c7cd0ec51d063e687408c13012430442bf81ae0afa3e6d5c5001d1ab604480830116003c01246598486204a210c2070cb10f2618183c88023108400846a78cda1a9a330c6890cc1101e2038f10828b00dc0a2444d8f521ab2112c44d044908be11787e48ea7425c8fe911d051e482a0acc64102b100760e2801c800f51a40398007007a023403180c10cfa536c0f4401d83720072003c67d28d201cc00787cd0f76001c35a86110d26586c2ff81e908f61d4a3e6d3ad078a51a403988d908f6010c046805f00ba3cc4030934f27a24eb43e6882728d2003c408839b034e19e424e85830cfa118433f87c108ca4fa49f285c728b217dc10288b70c0a559445a87db0d1a13941af8ad515b22ab45528ada916f22dc90148d9a8d219e403993d9093a12043a9c087085f1d4c21792330956406246bc35906b6431a442c025057b062c15e46e18a7e1b8230fc61f11091b862a286e0919b14bc2a390c0919748a4890835f2135232691491ed2242142484d446788ce5592462c8330e6523061ad8345227d22fe1c195db0c411d3e3a7822b06fd182671c8609000522f68a68263252122de90084a7201d22d695284a7207d220e1318882916736a41fe8c389163236473448adabb62042455c5f5082d22861d183a117a922463f58891096640c215ec26f057a0f9244ac01b031e3a02140d46f050109ee8d091fb04f64a22449d1fd0962403a448c7eb2529221e81d84a7254120a61dc84168f5b1eb4414432dacb201fa15ec2bd065a0f8a24cc4991a51186630c88b28a3b4fac151416782ce1602052c203014a0b02010c0210a39093616d824c90df0ebcad846658cca1e92225c137089521b641a93a490d320d47564865906a1b5c3b287a490c3484c8ee92c92356456496a9667219d216e98c91fb08de4262423d289228a0a347e5483984860994409c02b280520363d688ea802f005c3c448058d1e585c291475b8f5a)))) (q (q (ReplayFast.packedGroup 6 0x3b72080c3c50201047e08f803b06c6109c040810301fa02f41719367078a032c90491fd212e189c01c82d504de47ec05d812d2a1214ec90291e908ba0d0c191411f823e00ec01e808d001e01cc310890702d705ac7614215a132486c1a591ea835342841ae924282d7017410a84130bde3c3ca2487931066125c19a411f807600f40468061001e01cc3108907084e0f1406584fb06fe22b48fe83350f32047c761803b007a02340308109003a4fcc84b9207058a15340d382632239047e2048ec2821300f40d881bd1739040601d803d011a018402f8073070a1c4c40f40418422187201dc1a900760c1c020811f010e1efc20c831d02020424040816b276d0c761838041120e3c3c0cc41a9807613e40d4428584560de414241a9860e108c020803f001e01cc4839429011a066402f805d042a23d4787840f2892080c1e087930f2a23142ac860903510c1e21688f9023e010401f89071cc22134b018198808300ec23f803b09f2010217ec3c507761ef43858728850f306460f8c130d56306a13acb6b07162db210cd113223106a602883db05ad05161eb81bb082d025604a821880d74c840d4892f095240d2020c11f010e23e4483804100d609d49fd936327b61cbc22a841d11aa1144214813d0f7a0514aa39497263e039c46690ba84eb01ac020811f11f24fec20e88d30b1a11420efd551082d033e8629151068e4962035c04111f2033c397806b019e0104397800f023e23e422a828703be09d415c42878e5e1bac1de40e7874a127a067c0410076241c039811f010e23e4067863101ce255419c40e78c62003c22a80e7050e13b41ce88311d4a17b41e681ef1d210a1e3188a7d0671039e3188e850de61d845518a7d0cf607fa067ce010082241c039811f010e23e435393fb0ad614ac46a80cb10be254c17f84b31e224df411840419c02010447c803b023e039c18e830709da241c3de8419065e4efc758877905963c3c34683bd26121ca4a0282f30e0a0bf4067931f04620a1c07a8d1304c631d41c6c2db20d10c1e3de800f08aa0eec49d84290c62137449c868c8083039c3de800f023e021c47c8709028a010439442878f7e10642118719010e4c247e484451eda08c47708edf060e4cec733828710a50c7607388f92b120c74392872707190c76ac480e7120e4c242b7856b0f7a171ca0886df0a51092e25584f481cf039c1e288f9073d039e24d803b023e021c483807311f2380412540cf819e039a125c3c11e220f14276821d1d621f141258d130a464c7c18e849684970f1421183c110de0784285837706ea092c1e1890d1971142e1188edf09661c1c255883109eb41e48bc834b227112ce14382628937047c043890711f20f0478882fe88df403c27a91fc823f047c039842d89f200ea1c6c0d1129105ae01f83c10776108c3df8443267a0b8c0b581530e1253b40f28f3528210dce069925a86cf032c77341b588de447484b835f2415047e01d84f9023d04ae475871d1f49047e01d800f120e11fc0958423023e00fca148e610332023410a805f00ba1d64a2481b3036a10f422187930f7e0f041c38e27271a1592184c7ab0d0e0dca08fc38d025600ec23f88f9023e0c240358367103a3ac21b3c4230cd619a42f285f912a901ae211800f1292183c22593fa80831efc21193790fa6079438481f106ce1b0c020806b08850c2631883c1073a25541e6411f9c020e340958423007611fc48384e111f201c461883090e321efc9848fc912863db4222849b03c2321c68f8af71a9a083408f842d12ea334a24dcc310d4e2374464438d8256106447c838d073f3ac41cec81d0ee6066a1c6ce01007604ac20c847f061313b44188b8511d624844478fa485ff15bc2e8849711f50bee7cb864285930e941cf838d17410a2e88f8263241904ae01d812b09da20c2095ce01007611fc47c892117620b2449d8631103a1dccb54866b121624dc095828b10260d4c5c242c9878a032c4094275aae624ec3de82750c1e1374a0242758c621a0c39b814f8c9221920a2c7bd1e220eec3e9411f8f9e24447d28921095609d2020d3a50ade0ef4225403b8076010c02088f90b5a18cc420846081cf0bf41ce857b02722ab41828be6819f124c18585d680774eb401d409585f60c2417f8cce80771a5c164803b008223e40398095019620c433683891de61cbc4a89654812b241c039803b244240640209203078a339c1888e010cda48fc2ca91271e2e48f4491852f0bf602548508871023e0514452850b242617cc35b806b06c900ee47c804101ce00ec021814f019e01cc046806112ea4fec22a414f80764f4407385a50936010c807911d0966481c71585f7212e1cbc48d814f2415169601d804111f201cc2d6869b0621126e9fd8e19019500ee01d82c98082033e33680cf059100ee07388f9093600ec9fd894a8077126c039800f01ce010447c88930cda0c449fd893d01964d5401d85a51276184440b49578af62dca4aac7752aad254e94b90c5051e4ad24a8c6310eea1b8c13787b910c9253e8fe8547212d253688e9097068e47a224dc04100e620c2073d3ad128a039c24d45a58cda2524170c2e10add126e4a283bb0e16109c02080731f821ef42f481f304961694aa384d30902010c24d494b810e477c22a4923808223e4039866d12921a9c01f89229293) (ReplayFast.packedGroup 6 0x369c6f18b3d003e371235bcc5518722aec00f8c448d5718841c346a9982a16ec6a545c38ef61e6c2e1425384a2094a34bcda91bca371c00f8b3e8cef31545af8c3902023e5c67b466d80fe32446468c851916565c06443e19a6a35340668d4087bf0f841ef8791159d170660185039872315462283c918a5140628085028a8316fc2e085b518c50fae8318da907d6362a067c53f0a82033c8b5464d8a7e150495f46499a362ecc32445038a064bc429793008c974b642a292ba8c930f841ef86cb29cd16ae3448cf6831306242d545ef8bde2eca321c1d927ee38e22f7cd1b2719084e2f782128bf317e41318d0c8c7b108c3928eb101a220722a6cafd1836357c69682090a99187e5d98f0b271906060598180873f0e7c19895f329e10e7e1f287ed03f257cc1cf421f84a2087a0cec4ab033a41e21d2c3a518ad175e24b85d70bb11876318867b0efa00f2304c4ab22f117e68d392b724ba069495c45f38ad64df403c45ef9182461c1a0927a8bcb1e643cf87a10cc9029e33680a68baf346c19a45a59aa2334c60a8d4d07a62bda222d309088a01e20e2cb1907da2b0a0dcc243005607140dc930f0745167603f8b93075e34ca2cacccf19fa0ea45bf43a3838a06e4325439799022fa41f68c8287230e441cb83a3071635ca1c8c3971ac60e446d34539a52214e4953457b9c263ba40748e3e8ab347ec7e580e9205d0e5e03f8d35072e347a078c0f106ae0cfc85540f1a1aa0cf493240ef8b3a03bc0788f9081d7404490980eb1f711536059953c8a874ab481f84b1253114ce3f0862e8a1f3f4481f80e92415142e199801501c254221b3c42306cd13ee054867689b359ec42b8ab6893f07f43ff4067829206c4033802489371b9c37785b888a702fc05c88ac885b20dc3254413ac3e03021fac6c70a410f6e5638ad8879f47a488e891f0692482a1e6c1490eed0b26287856a81cf0b2407343c3a5461c7495243ad89ee122219dd1fb2632247a073c0e7067505de0bb93e0848f15ac47d956d048d0eae56c8ad10b1a2a4a1d2c58b18a10e7ea8483328647098c93f42fba6320bec191921a873b3e3c5739202873318541c24393910e4aa21b9c013002a346403341958026065498743478c2a0e0219cc5450a8e431a13ac45f0049039e073827485930b2419c8b9107262e3219cc3ab07323472034d359265a15f42bf864d00d10cbe1aa833f223504be09783e4864b13648a2432386aa447a18ed50906690bee98c91fa85c722443f59290859f11149be81270ad108663dc84d681eb114c4598d34816303d410c834706be473a011d0f10046150c05842c58dc2187a126c24d123236a41fa8d7e84ef0c84291424d92320fec1f68d8a84772cdc550858b1679070e4b58de2836f138c3c641a78a62152483e416d82da4c0c29990f882db14c42a490f280c301848b4416ba04e0d2482b411f823e05ac2c3858b105d05ae5e185891b4d047e6d78bbd0b1a368208acdad1b72162c5e041098e3a0562082c3ad2095040e7f084a7219904063448687180103f63d582fa81c724ac323886481a70d6c067c34124d502f633d8928813f027c8b540bb811a4afa04fc53122c902362a28531257101e631e83ce80e7377c5e9858b1bc5018697992e323ca23cc86f405d8ec21ec201ec76b0eca1aca01dc69f2c8100760fb8810800f001c70c803b007a023400e80070f7e3c3c761401d800e0174ace803b007a01cc00e80c080bb01cc01d803d01820174084805f884e0eea02ec03b00e600f406080bb08fe0234003805f00ba241c030809f00f21c341628fc927e60eec38583871626522a03cc03b00e600f40608007017611fc0568079003b0074aa7409f815a0b3c03c809e8177001c01d8073007a238204fc1c3036e080a030c03b007a01840468e19000f033c23f93ad000d02560da8081923601fa003c03b000e0204a3480cf08fe038c04f80d301760f1404a879728ed025601d810301fa04041cd933d2a1202f416982cd05aa0252080c4272a1254ba069c00701c600ec04080cf08fe0f14069803b020603f4ab99469013e02eca8480b70201038e01d800701fa040c04080cf08fe11ec01e83c506ce0414071839b23fe0b4c66c82d5034e09bc05d933d025a54240b1894d240a15cc64440e3816e038c4564105878a0d9c01d8007020a034e16680d2820b00ec003810301fa08ac04080bb2a1202dc067847f020300f445f80e38f2651da003c0cf08fe4eb401d803d011a017403080cf08fe001c01d803d011a033c23f83c506ce3b0c01d801d1e01033e08083c127f6047c01d81050d2e045204ac277010e51a40718373049a025448a9315019e0fdc3548ca2822b032c01d811f01fa040c040810107823b9c90491fd0c4e02f4171909700720b5413791fb0176045c09695090a7648148f4845d0d7a0d0c43888cf022a447419282c50475047e08083c1007600f4039811f11ea030208fc11f00e600ec01e80c102d621343ca87a3003a51d20b5c11f09ee00ec01e808d00c20174003c00708aa0b34178411f819600ec01e808d02020f0490482d523f63b0c8fe803b007a0234030918f00c647fc77381970212425c4a780391ece21c443c87c90ffa05b4902937d23d20d0c9bb41018076047c0438d7b023e00ec01e800f00e6241c046862102d60402183c3352be6)) (q (ReplayFast.packedGroup 6 0x54472b852b11b20ffc3a2c8d904a608dc13188190ffa050a325cce10256163c5c288bb0072208c11a9120818f056c063463997a62a84186882e8af737cc6de830d16a5029659e8da7061a378a013c0a5004e08ac0af857b05a60a8c02fc05f0c8915ee052822b02be125cb2a86450cde0b5c31c93cf2aa215ea052c027014a0b4c1fac2a305f9029617e8027054608f431a822b058e057c1de84970d0638ccb5487410cd602949f98b890c863d1c1c484850912138427683f50e8a192c3644745923a30c43898e5702a60054091847701c221ec0b34643842e55449c285d30c850fd613f88e50f7a56143948709108a0fd400a81531a251706478858d261502965c480a48383070495f40a58456009c15182c70af618d424b87411c66122405285c10d93404490684ab24211706341866b1c66125c1de810b17624d2c15e87fb0e95029624484850c6a0f74052827f0b8217562b7856502524f722e0c4ed0e9617842e08845282200540e488fa8b8323c41df930b0e2a5a221eed26f0f161362013c817004d03fe1f58736804f0bf43ea8026814b14ac0a888c6804f08ac3a280a5052e0b5c13682430056057c24484850b2250ec27684c9117e15c42478027042e02e405f86c8804f0b5c07f807900fe49bc67080cf1862042c1e3831f0182009c2e0803924521c7491340a585fa0b3416387450149033e906921b0a8a0a2a052c26d0cde090c0158489090a1644a1d84f91d7a13b49f584cf0992175405283dd123a033c93743dd97621e9493740a582d217842f183dd01491d163a28817848600ac115815f0c891d163a282fc8fab13e4244474b8bc224b23a2c243005608ac0af86450c4f095c1df87bd0e521c242c8c369091113ce31384f2807300e4131845d10ea22e42c8858f02e23ea22e0c4f320ea424486c8e9f046913ce131845d20d6251c83c424d849a0a2a259c7d5276108ae11587b728f21214007867b0d0213ca180c6111c120c02115c67b0d0212cc2e082d1054608ac3a245c1896619ec340826f0b820b4c15187458912121426788c08b8312cc137948d0f6e19ec34094790912121427684cf11820a8c16385c110da0efc3a5803d2a991706137948d0f6e05442e083bf10ca1a2c36b81f5102e17b22e0c26f084e1d0c30a86b3007a1ec43a288a30a0209fc26185c09183121424487b706d255d446044b38cf61a0421487cd1272204425982a290230b1c40848c192fa19923f5c7eb27d522fe15183b727d50b966468c8315920b9463548b398ea327465b82e515a10f360a583cc915b2a5c1868b90886335342188d3484ef1a04165822d04ee1b423eec3750fb9191624b83bd0c8a1a3207fd3692d1a048c09280fe914b1dac4a086f6829f090c015867b0d02053a259c243005612ca279c3c50776109c071414f829e24aa259c93909e50fc669a8d7f07e230e2112cee11dbe02c4118863f04a212cc11284f491274fac2414891a61e0de4add488f911e42c41ae9276911f0d0c1a290ee8da321dc39586d0910f3fcc13190128d570c7c355474b8c2a1d2a440c257054506a60d49212895f12bca42923e895f339c80984af20311d2e70593dd02460e1a377c2d70ed219ec34083c5077e0a8c30a825f06ea1bba173cf991f763ed41738fc28b9f29243a5457b8c3200ac0008ee90af6173a3a5c19b0e960efa09ac2f103f207f409a41d183f207cc0e84811878a0efc11e82970b3f167c408487985460edc89a4857979e2aac5e2801f17c5214e1de826a87af07dc1eb8386909b29249be856a8fa71f4c244464b87d6192a306c60d106719cc9a2428da25649241468fbe903f028c418432d865a310240ec71302a61884093838690231d0417881fd127e19ca3e9c7d309091ffe9eb87388c8b112c39c46198846109408540938c3219141ff8253119e08dc97191e520aa20644168092823b1c0408e46198c320ffc12988cf046e20643fec82d0e3a479c82b809325c9190e99186430f263882322d0050c8a45a230cc71d093318248b5436989da393a085c49902160da430c449986d2126408543fd87fa329a3f5c88128711b7e68690250dbe12ac0e0834924bd08e611c8d0c8f4b034c46c47058e0a1e9206ec0d901b91f4e06884cf0f491f3e2698dfc831741fcaa5818b2c79034e13180d30dbd0a0e3ca828281a7098c06947bf9ff2098c82047a184a211720aac79302a91e5e7698cf68f1b33a46fe43b18a424c7c1d895268eb3196443b46898bca1602127c24f0a5e151425592fc8b4733b4b1486890b4502ee04f80d3017507060e0904c8b4716842d183f707e235fa3a1c7890bdf17bc9ac473795ee3534274864a8e27002c98347058cb21a82379ccb718ea2b4465d8ca91cf61d0c017450381661bca105c71319da140c10583ed0e0a361a379c6f315411c4e6d18cf51afe56bc6ca470599ee1a243438d008de72c7c59d8b05041e2b922d1cc551872084467b45a1963e2aec1f68b108473098c11c90c887f700041318e9485df2f0c5f283fb16c9099e1de85d904ce168c2d082ee8c13182480345a78b4e46da377c6d110ed192e57b82139a6a334c6a682110b55033e32580cf04251b8603f8c1515ee334c4938d4c8c9b161c2c68b968c97193432546dfa2aa49741a492be8b8709bc34085c287c3354469a8d2b07de0f82365c6970db2) (q (ReplayFast.packedGroup 6 0x1edca4688410d3617a42f887730ece07c40f981f5000e125414e829b011202843e7842f059a03040108241138e160c6188073847613a4039408b8116001a18dc67b0d0210443b4877100d9021e0138087053a0a6c3db808700c619ec3408089291a11f404585f10bd2003c0f881f303ea02841b4837281431de423e80630cf61a0418d80a10fa2136a1b9c647004203921b4c79f01ca360415b872d00750c6e3b3876f0cca1254afc40a185ae11b46c8872b0142136c06c80dd057a0142187c47d004d0c2e43c82fc86071ed454a86d685b70b6c21b42ff97f230445ac820f18190b9e1fb83fc85c32e6c54b830516f10a4e985926f0db20a1a146c151098619da143c65515d909e633d8681084e185401e82e084df133c9f5897d0d65094e220913d068a460a115c27f24de0bfc78885f2843b231c1ee8c30841b2b8c59883031639081e131845d1a22448a0b5c26302d5071603f8093050e153405982090f5e1bc466a865d19b5008617984f305221e7c01041c38b8230c20dec5450a8e43b42558fee836f06dc59d84e51b8505a611d8639061a070a0afc30d18aa0fb46c3415d82ba2a742c68b2682bb07142c68a9107da2a6a077c3a516bd019e0de806681d703bc075408d811a1514298835b22c9051e33a83d706520f9a0a1c3290d5504ee48e9357186103ee26986a0814309bc0a380a9110901d6b32856e80db1acc1df40399b220b5c028806d00710006000827904c63a32036c8c3028d01a611581ce8073028426f4027804e4efc16a803909f24e4201cc02711124efc16882d505961044201815f00da0874211807500d203ec75883bd092e191424293ad09da00e409d856b271a0dcc0ae413b839238e40ae40ed97e62fd45fb8bed17e21b6406440398b8e13b46fe84850a560dd41bd836901da1d2c2b885550c46073c76f87f504620a4c01c40fb876a054407d8eb118121bd49d685b322f613b42428463075604ec104814302d2331464c8613197105a62268905112e573465b8eb51951050eae68cba82772fd45f7858d16a903ee1bd837902763ac2034c3b500da01dc0348c0880ef01fc5648b6917d232346488c81041a1ebc75885b3098d01a61da807f00da1f14211837506f60de406880770a563ac42e386450d0616cc24293ad06d2188c52284ed0ae201a416c871f0aaa03ec0cb854d0cae018207dc16916d1024e5588b0115fa4dac57a407780fe054437a813b028603ec03b85c50dea116c04994df10de0a320a1cb0115ee16fc06f413ba75a0da4a1d814300d1024e5b495ff012501de5cf8d5f1922354403b830b02763e6207dcb5917d2306c03b830b05cd037e54b8ab116022bc424982070f52199a03acd5500e9024e03f8ac917d2324464087a90412199a03ad3bf0806104416582d1043a1f14444842307823ac431e93ad090a1ca498484ed08c64cb4384884505e6302400a81c906e60bfc68986f280db35549d682a304860eccae7826d277e0fa42158423071213b424b86450662024c06f852b1d62171c2d9848506d237f423184b50ae20b64129830f01f6363c05995610b1e01b44438809117201f4445887500ea1e8425e430f82560c3c36c849904c63f5c0749056861f0c3c08e80b32a2a201c404884f1116546425d8d6f091a35da08ecc2b18c6319c627811d18690c3e2c8954117bd094e18d825315862d4c58c96b71615094e095830f1076206c2c386d909320ffc12982368b0f2c345a88b35163604745a640df8766573c1368151039e1fd41188eb10b66037c074870704c615142a38fee81bf0c6c249858702ea2b0c5a98b192cba2c2a049c4ed0766573c13693bf07d201fc2428eb108c616cc2d5852b289637f4304854d01261ebc3059567120a202c44b80df1d6a304a305cd491a4e04746ad45abacda15343d785ab030316345c78b5903022e7a2a0c5410d5118265778af515e22bf408e8afa8b5707841b6cc151a56354410684c6862b1c0c0e740fb989a319418a80fb1d690c565b28c2918660c541b64591976e55a45d645878c6e163418d451d8e821b34279c67305e10d2e44790cf25aa0d2c93044b5876614721fac6ed21f90c6e54c8aa91536143455542e18f62170a16fcbf501662b62133c21109d216aa0e0c1c10e3a412c3f192bc800b00a4320800484574c2c5a1858704fd088612788eb0a62488a101c7bd26121ca47e482f70e121892027d3a705ed009e115815f004e013c0efc4970c8a1a349e5842503bd013e3ea804e8147028c914404f804e0b441fa804f05f9065e46786090e3a237a0b4c03900c21c7487081711fad00e601c82631fb612ac83c41438bc2178c13340a3896a492a027c04f0c4e09b401382cb05aa0b441158389090a16449f584c90ae20b7c9ac8169032e102410b80a31862073c0a183e105c237f2051c243005607340d9891d1122080c44380a329f1065e24b84170d1e37f40a18e571761050e61881cf0c95013e31388f104da009c16582d505a208ac0af8485287616449f584c9117e0b7c9ac930b09e6050c027858d106e182c13f4143842e065c937816911e2090c01581cd0366080c44880a30e2614ac46c822104a60ffc11b82630e8a206441081430fce1c749358fd725ca415c18d881489e749bc4788497082e0f1c3478dfd0f163e243fa8edf046216340b884f28f17) (ReplayFast.packedGroup 6 0x16942c682e081eb0e241df84271e2203d4101852500d20a3207ac56b1a260a3413f88cb04c613b4365912e80af4efc01084970e7200ec01380070112020c14d826d005e12040458389077e109c788805701ea0704101c56f09da17842f185c7048d070624b87390ade003c6c882f30fca0ae415a94cf0ba60b34100810b00f2070403f40f5892e1ce4292931f0a4201e400d832100fe0a344ba82f3059a0abc08581c080af109c007856b1a2605a406780f509da20dc10b805728420754166862105e60e8a094c56b1a26245c13f8503110d00ee01084970e72009c003808901060a6c136802f0042125c045800f0076196c25c81292afa02e41e6852b0aaa05042078409012e0efc19a888706c6028c0e1871d00fe1e1c13187d7043d070e9138263225905060418217100500ee0138007053609b40458021071200ec16682d52d1a0bcc05c81cb0d5a01d428081270f024efc07fc27f01fe033a01dc027000e02240178481007613b4418801b0e2605342e9856481530b5c0a080a9024e1ab201dc03b004e001c0448083053609b40178021092e070c5d882290255070e16b812b265208bc71c412b82560884248807f110e03ee25587868077009c0038089053600bc2408021092e022c07d803b02820b2c1798097084610e4207934d099a207a0a0c4fb05ad03ee003808905364ca40d781271c720ecc0a984090c8500ee01380070112020c14d802f0902022c01d82cb05e6025c2118439081e4d340cc801b09da038204bc3bf261623c478896888077009c003829b04da00bc010849701164efc16b803b24de0a4c36f8097093100ee1df8f11056a00ec0b4864300c7042c2fc403b849e02ec326807e805f009c0458027000e022414d800f005e11f4334879b0f2a1e7c0109655261200ec4e380a10036059c28880628143022435682b709e5018e003829b00c62ce4787943d077d01ce259859a80c717c42f481f103e617642c082f10a360c6a01dc02f004219a4b2a9309092e009c003808905360a74136847d0c8e1e8c031803b01ca03ec217807300ce0a2a039c021005e009c23e86692caa4c24031803b275a01ca017c027011600ba04bc35b0682227a043c6351c6d013e0e7804f00fe1c7491488cf225d013e91390a5249a025c8fb402f805e0c3c010804f001e021c322404f804e001c01783b905360a74136830f00c600841c48497009e080c05087bd0e52504442288fb12ce006c35340a180c60a34489889b0f7a1ca4384884512ce02840a08d1305fd013e0108497077a00bc7e48027000e0edc18780632652013c489889b0f7a171c0cc8729003621141888966809f009c003808907720a6c14e800f00c60544abe87130bf620dc47b804f02221404998827f062214b2088d35703960442017c021116e00bc18793ac805f0904013800705360a74136830f00420e241df8073038615bc2d98497005e0a2e2c1852b001e018c14588cb039e098c25884a304023fcc28391248517160c29583f50fb6084ca6d846b119e12c447d880f1fe500be149926f11e24c2c14391bd29b60f74301858b1202240c5a1884911c61e24189836102722ffc61f802f156d070e187824100e60efc0138007053600841de81c280cf003cb4680b900cd070ea6d81af03321e2400d816100ea1124b2485c70f260c44aac4073877e009c003808905360a74136838905160a340e1827f0b060bfc16682d50e8601ca17fc27f110e160c25888ca851b49bc618873685170efc007881d02a21e4c9f24279a75a0efa120c30f00424eb40138007053602243f283bf13e20ef40274213a44e48a489081092135082e8be826325cd05a60b4811e83170bfc60d415781ea09fc3644023877e39a4b244021804e022c00781570f6a008433d868107121a2c43686d7029e12044958e370eea1dcc3b285fd09c2159c3d187b92d4e5234181815103e2001c1d3826d076e0ec43c681e31816082c24982cd0046084c0c585a30515082e0a880230519078e4788b430b1209fa0c6c733077d055e010848109da1384013948d2d4e022c13c87a30f361e5433d8681000e0a6c0448157059a19c4060880f06e6026c07295f30d42552c748818d1e7607c41df83072a910636166809b2a960b540138007053a09b434083890482078c2d98773019e30c41054157804e001c14d8021090213b4270948d2d4e022c13c87950d0a1e7c33d8389031a0394af986a106021dd43bc840b077e17b40f781f12a924e343c681570aca0da2180c67b04f2008424084ed004e063435095f3000e0394041808905360a74270948d2d4e022c00787a30f361e54342879f0d020e2416b927d26e23a441b485d11e7658940f883bf074e552411783011c790da6aa2811f0a422ec43cb8773025608846f1418d800e022414d829d2d4e022c00786810ec20da40c682cb06e5063604180890116003c3cd879505ae0bb415b86ad031a1df4b12418d89da1a043b0879b031a1a74a468795075617b43bd81ef03e21b14830964487571e7c34087730bc62a7c3f486d086e7167c1df436981121474366831b856e1ab2036c67b0d021da403642798042009c045800f06365a9c3db8007053609e41df40a1801e203c2834021804e008433d868108fa022c345800f1b0202f4043c1f51f81008604380270cf61a0423e808b001e))))) (q (q (q (ReplayFast.packedGroup 6 0xb44010882b009618cc2308e2b001e015c34183bd092e018415c82a308fe11ec44d809680c3090c14d802b00c20edc03a932900e501d60a481b3037e183443c4073829a105c092876c80c30efc9ac825711cd015e33d8771082a21b4036814d1cd20394b04876080a739a49f98e38800b008431980310d06003c02584610cde00fc15c882b1c5616b4136805700c207945a1807305a60a74aa8814d07ba045c03a80050ae64b2c82484ad25ad00167e992c523b6410c9608053000901d68d48573235901ce151847f1135018623c889a80af23c41df930b26b25a2201fc243052e00ac16b968d02921cfa018c00f0042012c31984610cf621b4715882b077e00fc018948d1cd100c62138155001e0e1c01881f703e207f403381d7269900fe1df913104be0554368403ba41e464490a81a523d500c614180308073486438e921a8063055432886d0805f042c15a83dc804f306c6af85c50a99008601080310cd259540138031005e008402b4027804e001c013838900e20084017808b006200e4136829d053602241dc83b30142006c3cf800f09025474270811714061a7c16c87951e1e125cb54880f00e60cc431193bf1d620fa416585b3007e14ac2e3807500c2073c112823100761aec131824b1fe901d629585b3026e155417880c305b204ac03a803b010e01f404681e7169e2d2c59994ab16a502366198c2918d2317c3af8c60810f1b64043403b893205ac1318033046e4b9401d8818810f0474031858680eb01fc049806316b2162c60b4063816606b201fc151007e078431b83a503ce0186030807e807f00fc0de82308073008401c8031005e015eb5884ed090100e601880390042009c045802f000e09b414d808900ae0282011c1230292008a02bc01b0d3e5aa431a86692caa125c3cd87950f3e003c98480752a3a0ec42f694750a0207cc17882cb056a05a41264039804200c433496552612009c003829b004200c433483bd005e12047cd803900ae018c04580a10ba6203a02bc0310cd200841de8027000e0a6c01784811f3600e416a82cd2d5218d4b2a879b0f3e0e241df8f1100ae018e27696b080af0224045800f103a09b46c880a10bea0584b2487ef02d2033c1f583e08073009c010802f006219a41de965500720b2c02b8481000e022414d84970f3e022c00783bf093e59249d982010d5a028405584d12d6101860cb85a700c21c7424c92e520ae10d496f405b8af601f4a3e8f970f5a36e46ce8c41295636d202bc3e909021384003808905361e7c045800f00e20e249ab84ed0d420bc406b80c303fa54741df96490fde1a5c08f816909fa08ea01fc1bd00c200fc01d90d90a924b9201fc81911a208d479184990e3a0c6201dc82d267220fc8f1895f231500e60178481004e008401896a90c6a19a41de82d7000e0224041829b0f3e022c00784ed0bc61a8415b82ed031900d61658147082d00c6013803b0042125c0178481007200c416882d5059600fc2c98409009e001c045838904da0a6c1db82f30662554414680b1039e3b8476f823104fe18fc1288034807f138400384970116003c136829b07720edc41482f3084a19147e48129112a4df4356813107cd00c60138007004200bc013808b007600fc0278039071209b414e829b076e00c2027c4972aa21fe2018c04f0b261c6424b83bd1f92015c9be8333066215ac68982bd27e60a3413f8623059a232c49a86070062128202bc59300f25544146404f85e60bdc16681d0807f009c0038039004e00ec0108497077a022c007802f071209b414e829b01120ee41db803f0ff2112c295861907f500fe24084e10e32125c045803f05ae0bcc40780c1043a0ccc18f810b0456033a01fc497059a19bc3418623007e4df419882b5025100fe03c84fb007e14ac2b5804f24de062c06780310386221c1fa8ce5033a084a027c52b1b221f9420281170a2a042c04987bf016608e201fc079051a101408588c70862033a01cc0270076008424b83bd0116003c00383b9076e4ca401c82cb007e0734aa7403f8332105c092862b07ce18c47e440398042125c01d8027000e0edc99483b901060a6c14e826d0116003c0178389009e00e416b82f30f02072c05c86ad0cb60524346850101fd00e6013808b001e00fc0038083004200bc01d829d05360ee424b83b72652013c41b826d0e320e24166866f09f60504b2a86831f92188c1f180390ba61c4cabe811105b2015c02d83eb01a633ac3df405b8176023429782531049015e02b843107c1015e110824f013e08d440d887d00ae14c482b92df25e600cc4774057a5d615b48da404f84da022cb4684b902a2066416b80a90a56049433796551f920f8c031403b804e021c01784810042125c013808b000e09b414d803b0e72015c1f482d505960bcc07a8423076610ec201840f29e2016c29581c119c200c40e7804f00fe0fd42c582070425070629584970e7207040588ee11dbe08c431f82630e0e087c4388873267221f49f8871d2c7e44420e0c4970e7215bc2d9852b090201fc2a687af09da512c0498dfd038a0c140cb871d0e361a9466d8ccd17f23d54aeb405b80b630c40e785a480b707040588ee11dbe08c431f8251006a07841318707043e21c443987c910fa4fc42c5871d26e6444201ac5470a8a3fbc8459083006a016c16d41c180fe) (ReplayFast.packedGroup 6 0x3da05ecac5161a2d341618b46815f024c04f80af182234746998d391722082420f80c6815f3b4c18687ad0e76355a04fcd5f061a34fa037c47b117d018601487bd00c2008404f85ad000a18cc9aa889b0bda553c2708fab03de07cc0fa96a9077a0bf47e4866f09ba0f942d7934529e2042c05780471d86203c02b806e815f02bc2618215031502be050926f050e23c409c85c521a5027604e93450aa6030204fc06100521ed47e4877a80c300a438c8005004218cc03080af015216b4b548683092e19ac33787bd09ba027c66c82d329b6203cac28967066611143ed8508813f0eec13687bd0e320b5c749863b1a06190c29595850fda042ca7892192436464410a8641013d02be03080210052001431980a92d521a0c24b866b0cde1ef426e83bb017a336416980470aa256147e087ed03de02ba05ec0610052008431980a90d061ef426e866f0cd6125cb5485ad000a003c16b8e930c760ae432185c72b0a3f04478926f07ba1fb40f9833109b60d2c0508139020502be1db833100f249bc3b1848b0c1902a60108633015e00a2030c021005218cc05480bd2d521a0c1de866b0cde036466c80470a56154423c95850f7a174caa38ec3101e1fb402b94f100c103660108633005202f4341866f0cd65aa4054800f05ae4f44749863b1a060edc15c84790a561ef42f185d309da56143f6839f00c102f631980af801e19ec43440a9804200a4002800f0c6602a466c82d3059a011c9849585017a1a0c3de85d309ba203c222860d24dd02a6010847f00520014007863308f24c247e49585017a1a0c24b866f05ae4f44749863b1a060edc15c852b11e249bc3de85e30c86171c27683dd073e16a40508139215643440d290ca814302840548a27187d02a618696808143083455f8ac1156e0f2455740978d060ef424b82b901b61e72046c7f5062a3b7c3518ee280df11fc668406980d213a42728dd680d32d3c2718b3280bb05c40d5404dac520c340ae4029878a0084002806900ba02341df8097009a0b4c168829d0142125c31986830b5a0b1c213826d001e02a4014848700de4d644f887890e2a11cc06c938c80df0084002806904da017404683bf012e0b4c16382d1053a013405085ad0c665aa43418497015200a4a6d806f035202bc99f84a7242102be26c84e92c460452037c07f0072042ca7b81f909b61f6c3fb4029809a003c24f84790c8601bc085933f2432486c7dc9099241e00a4057406fa9ee4d2c0f781f9031e0ddc03787328153109c007930b11e202a4243858b168627c43c4871508e60cd406cc0d1263a0092054c07d2d110286319800f0cf61854420800f08f201d42e882830ca1025e1df8427011a01741368069000a008431982a3008611fc23d80831e2202842d696a90d06125c26b866b0cde239ca6d809706ee034405482d5082e0f1c05d89310fb6033c3c1871d01a7034c18c88d1105a1f249ea8e632391034e842835f21f9033e91d84a7204102ee8509243224e49048cb835f021102a616b80c1101e4c7419a4097801e073c04b841702161f6c43040a180420234151847f108201a204fc2230d721aec8fa408f811e1544219408f8afa15fc3c994d2811b090c015829700ba01a4002800f004218cc22f83bf04ba0dd41bd825f06f2023434184970cd619bc0688097011e0b5403c807f24de027ca6d810b0071027e00784ed0bce10b4209408f85ae023ca6d8416812f10fc3bf408f8b5a117c319807d0e96179c2b48191113222ac294408d848600ac33d88410f6e1cac276870480bb01a4002800f004218cc2148811077e095c15182b901421a0c30a8161070e04cc195805d0ad101d63db872b2c4901a61e28069004218ec319846100860a8c006800b19b200141c483bf29fa0dd412b837b00ea16b434184970cd6343c29388e5039e1cdc03f85810c9901d620a840d00a101a6010863b0c66118402182a319b200141df913104ae097c0468683092e19bc16b84170efe1a3c0f794e70bb217ac2ec863b00fa01a4370926f0a8201d2046c3bf06f644c4121802b004218cc007867b0e5602343b88779265e1c12046c63b0c66003c395867b048600ac230800d0016336416b8051058209dc8bf81f900fa52643db870480fb11e47884075a48a428c29e924a80db01b42c68b5b15222d7400f8b6280e715ec2c6885680db2b0c6208c65003e3132002c00505f9014e63281010f2e310201fc06d249100c67348072805b477c26b930901c9008e1f58430800b00c416582d505a20014010882b009618cc2308e2b001e008c2d68683077a125c01682a308fe22c43418f0100e500b674d824300560a6c295800f00e605240d981bf00ea4c3c1df802526b20a1404780d908ee00fc8fc9247225e48c47e182270d7a0484016844e807f00fc02980f900fa44b41a491f680fb1c74256806d9f7e44ac23a922e80a701fc38e9249095a407a01fd23909fe5692011c2cb05aa0b4433d8771082a21b4036814d0dde1e7c0114031804218cc01886830cde19ac24b804b00a6008431980310d0619bc01f847f0f0a0b5c52e968c807f008431980310d0619bc9a5804b08c200fc715882b0b5a001415182d300fa0234aa8810a811b4cfc043d217095a484203ec52b001e0efc24f83870f2617a49c2847900c3042c01d40578eee09aa002c0050596)) (q (ReplayFast.packedGroup 6 0x3ac2e49685010d04de2138489026e1c543a54141924a08742e3815681df08fc9ef812b2696042cb1b80ee805f001402d804d028200ba090d38d024200920a3c1370ade04420a0d45501010426193931d04ea175a040c1090282216c040414185260f749454109ad0a03fc082885a805f01340a08083000a125c1de82a104d60514017810919fd05161998331101e2ca20a0c005054d04ae19982bd0661016e002804d00b604acb4680cb1c1e00bc0938e690332002c025848509121b3c035412b809a016c715968d019604aa09bc485091213b423b412b9c1e001424b802f05ae0cec71c8125856a1152090d31d1a3617b42f481f309da37f4278405b80b60134b4681af0332049400283bd001e00bc11f82c728261a0c37c82b92a5e042c9ef85c9010f4c2c8fd402f800a278416b807f0b9200bc48d405b809a016c002812128aa5a34153823f058e382c71983df0216172498580872021048600282a7047e0b1c719968d000a125c99493df07be042c9419287095a40ba02dc1c902a2013424b83bd0b6638ac2aa85c7090a1224276847726b24ca49ef81c9000a003c15382a5047e0b1c9ee826b024a18ac08585c900b647ea08ed2b30e3a4ac2084c9e1063e042c077c5c900fd01363db93bd009901d622a891a809b001434087b7001e042408e8121009a01d4b1285d10c221d1c9a889e1271a1fc2026c00502a203bc07a82c727a201342284121823a042400286810cf61edc0078121058e08f40958f3b108201d4b1285d103e207cc0fa86110f321e6c2ea941f0ec611e42e1825f059e239c098d1fb24160d148f4412b801e054431d80f501ee23a4026863902d2179409581290c920afc0b3412ba17204e435b404d82a2344c46386490099048600286810f6e003c4f080ef1e7601d4b1285d103ea1e6c167825f054103be00289e105f61a0433d800f02a20c9407b861f009a0ad49fc82d703ee3364344828901dd0136094804d02420cb2094c5a102be0fc2090c1510db6013476890c6823b001403f811d023f235448d411d80fe0014340891b001e49bc08c8f3b00ea07cc34e8e648233045408bc58d086104564568b9a82130014340867b001e4f7cb4280cb0c2a045407f810505f60b1c08482fb27be0544088863b1862228408f41159ab2095c15b82c7053e0e14044862081df047c1fb80ee822317bc9b041099e7601d40f8825f0709041e08390a7069e486a083c35106ae4262082d693261503fe03f80f90f5e03fc37881038b2a0ebc5bc40ff98220ebc5ac40f9a4aa34ea07bd30b04fe07b4ae940db82a2036c07a841d08a2234c09e95d281eb47ec905835d212d036e46a91fb2416403c84b91fd0a9e38ba06cd0bf255a45341479290802f101c78884c9002d035623f82a281a700140108e2b1d61033e238857c817b02f482684a725a10336555858b16a5031e27484e51bb102f6034871d020902ae9d3943905f102a663f88af0e7a2c52049c11901a101960c280aa80c30cc4213837701a100b66ab8d391a422e641078cd4800b018416582d10052008431980a90f7a001444d85ed2a9e11fc7d581ef03e607d420b83bd092e3f2417e84dd0eda1e7408382a2800b00a4054806105a200841de8065000a071c2e981bb2b1e561418540058052008405485ad0c665aa4057802d00ca1ef47d584dd00c20b2c16a82d107d21c640028389082e0f1c04983bb04da01bc243829b01761f6c49880cf01a61e0a049c4971f5619ac44a84250b6613842f1850b0efe1a3c0e7817b0316024c06d80c701662032057c4ed12cd00b603280a900420ef4014806105a21154ac2802d038e174c0dd958f10f100b601080a90b5a00a4032845500c20b44037802d0f7a1ca437e8fab09ba2b7c478815b24de0a1c16583e90c660e2420b8f97015e3f0424381e903de01c42e3876d06260dc4428884b1002218c0bc945f02725a0c07c40af8152018420b80210b5a00a4032845505a201bc01687bd0e521c245a185dd2b0a23c493780d51f56137456f83bd0b660b2c16a83e90e32001423f85e310f205ec0a2819300aa02c405082dd084100b6276802c80cb00a43de802101523eac26e866b092e18ccb5485b30b5a018416582d505a21c64002800f08b20e2416c842911d20ae49a2806501a2090c14d8259018607e40f9826d0dfa1c244228f891f82138405780bd0812174c2e594f10a42073c1f0857502da08cca8188190c7e20b48e4883f245502f61f484170eda0c4c9be85b1017a03d407c80c701fe1cec0818209016605fca4f40c7982234cc69c94ab1a7502f642b8f97017a036406380cd297a02cc62740db9abe34fc0668d48815f13842d983e9015e10242e985cb29e2148406d80f700ab3e240588edf0fea3b8423a80550e0e13d407487df107d03de21880f71a6e16245c840f781ee0c3410894e10f5903de57d8af10b6e2bd206dc8570d2e027c76f87f51dc204f423a81a72105027e04f8b00815f0fa420b876d06264df42d880af01b603d407c80ff0e76040c10480b301ee19743d58d9a820730fc61b8c3b0612308207fcbbf187a02cc09c81e71fda3f6c23a8fe481f32adc5928b2329562c7207aced311fe1eb4433886b0e76213c446836f097a30940598b0681b7215c7cb80bd01b20c34063cd9f1886031c6db40d998ce37646f880c78166) (q (ReplayFast.packedGroup 6 0x334099855f026e11920a2d26325ae4b0c0d291ae819b04cc077800f026e12040a280cd026604dc24480830a6612020a2c0dd026604dc2448089010619f4007887f0cb639a43c7862e81bb04dca6d80ee819b0b2423887f2817f052406e40b9819a2d1a012c0bf017220dc012851707a103be0778019288a03bc09981450c7613dc2de4145826603bc00c84f7028a020c14d93bf0cfa07a433c83bf080e14ca0a2c1330cfa03bc27b81e9028a051e329869509690516099867d003203bc27b848908c2002c1518cd91efa0efc898888100a22acc1f140ef82660aac00c81450196001c27b87c127ca05440778cd907590516099867d001e051431d84f7104e12240f480830f8218bc23293e927ca21543f085d903e214120a2c1330cfa003c15382a1010604dc0f481418c9e1fcc7be8827048600ac3e0862f00b211949f2961d0fc2176428c9358826f13dc099c0110033003c09880190e5d04c633e867907a904be33e8679106a0aca093cc8d192231ac5f483d3159104066408c9107de320a029c053020231742c58b62805b062c2dd802c8203040467b8b5b0b1630ea092c6e70eca1dac3ac41238ffe042a090c7cd04f5033e38880ce823f1f3415c4119845a177a08bc525100904461fc875a8213393c1524107a6be0a9a081c58d022903fe24f839881f3224c15140f181e2068c0d08fde80cb01940a58149004903de199812f066103c685c9287033e40ba077c39d0926136485c40c580fe5a1407f80f90b3a03143d784e70d5d020624f838280f70a6c244402f8c221c3c0b240238ce61d849a2401d917a14e49564011802200669df8004802300bc04082c701de18d4341866b27e610f471982d3092e0ef4007801d009238e4008807f003203d43ce88430c7655f4011891a80333d1c21e926f0032042499180f6803310f493785d31cae054c09180f7240a47ec8e29201003247a2008c0ef092e00bc04082c70c6a1a0c33593f3077a0b4c00e8e390092383c21e8e33001e004407a879d0262210c31d957d01e2008e03d80230b9103c62bd80a51b061b749454011892e38e410b843d01e24c5c99181d700ca05ec0c186ad02a6536c9c284ed0f4e1e4c1c193df026223c4143930b05262b7c85a928b25663f440ad87010a1a35f4b51875502ea0042078c4971c7216cc7158103020a23c4143930b052646f4945853507e65a8c1828b0e803b3d1c10b843d0c6a07640e8801d29f6174c3ce83350a4e18ec078926f01ee14ec39b40f181e201e2081c1310d920d4447540dd848600ac39f408181de125c017808101ba040c21e82170222041c08488d5022e0b3402280b9036223a441881191a1e06243c893852af9046610b85ed0f2a3d941e68e4b281a1404218411788520b5c98b82a7056e4cf43564109a3f6482c90387571a7e357c580821109d2480c67b84ed0d0e3522083c1110852085c21e81cb0ba6041c08482d6822310f493791fb2416041c903875719b634fc6af82671601042646a82a705420ba430041079c560cea081c08101de125c01789e11c72049c9948337087a0bec08182bb024a1ab4153410385ae4fcc39f879908a5037601780dd00fe10f4065968501ea03e407f84e90f5e152c12182a081ff040c03f40dd805e10f417d80f5020902060778497077a00bc02d807f087a037410b82af28420c4404082d901fe0b3405f8107022a04240ee809c821301fc2e98116820f44749059097240223cc8e240ff855e085c21e805b03b20744a7d85d306d6149c3a982890861020621e805b01010376017843d00b601fc0778497001e4f7cb4280f901ea109c75f84e9042e508407f82cd017e188407b80dd063a0cd40fc801503aa0e8c2e984ed19b2160a06ed421001e02fc310944927e6061c19380dd0f3207540dc845281ff50842cc40f780fe4f7cb4280f906fe13a43d782430a96040a02dc0f700b603fc262907281ff0d441a7908281ef0c9446b915306ba41c207ac0cb28aa4f7a078c10501ed03bea46802e81db01fc07696ae814f346c053954a81db1c8439192fe81b718542dc87b904be11b432840b586464512055c1af054d021e07f9684810349bc48d4079820e03d202dc353069a0d5486a404d823201fa017d3bf000a013424b805b005e032c043842700f218d416982c727a23804b54848901b6020405a820280f300bc003802f009a016c03c4081891213b424283bd2d5202ac0888473026e586203cc00504aa020403c80bd823e01fa040c0050102032c24b80bd05ae19bc15a8683066a18cc10080da817b001424b880f059a0cd44748f0b057e0304023833b11aa03b41738324810f00bc02d804d017a18d47008086817b00bc003802f009a016c0658005092e021c0408633028a0cec03c88d4810f0014007839b012e115448d91fb02ee0bba017c05b000a013424b83bd001e00bc11f82d3058e08f434196a91c6619ac0778d59093e03c404394132c9636c43c980bd043a05042ea8156817b11fc23d85f109ae07bca7b810b0b9201fc98580bd0351021e026800500b600bc163823f0d06125c16983bd0cd603bc11e800f01e20a9412e8087028e18ec2b48133024103c69a5810b0b9201fc0789636810f01341de802f047e125c002805b058e1a0c33580ef05a65aa400782a504ba04dc6ac842706fa15dc3a581090216) (ReplayFast.packedGroup 6 0x19fc01080230ed61dcc3189445004a3364230873500160144567917e804b00040078011024a03544204023802200043b58773001e008c012803b0c760494152847f0bd100ee0008025002219ec318800f0076012641a873080770004012802305a600443b5867b0cfe1dcc318800f0076147c02980490bda17a40fa84ed1149014e11e82d3058e19ec31886152c960e0407f8161014e389a024c00f0936555c3b993df10823ceca4684e109da08140f8941f0092156c3c6806a8093239c2618052808347a48fd8343212d00ee3b587650cf619fc31882a50486049401581db0fa5009601182d3002200043b587650cf619fc3b98631001e0e24010870d115218ec0ec86eb09361b9c2ab80cf277e0efc213803d01b6125407284870986138479d820500a5008e16980010cf619fc00880232aae11549e887732aae18c40078025106a1732012c0cb08dd008e9e8802080030004049801101de008c012809b054e0224016c5f7113500960088023096e009400080ef012600b4a2a82c7047a1a3420d86e50c1a158c0fc81fd27b6111a011c0010126008c1538089054200b40668429004a004431884972d521a340248763023207cc0fe82d70826174c04e4023800203bc049800f005a009400882c7047a23a431884970d1a1d04011829911fa0422016c011005a22a4016800101260094008803b0542010412f80498c62125c346811905ae02fcb464041854e020c42982a080770044012868d002203bc372802d0ac2012416982c704e6000404980250c62003c1de8e330d0600ec3858efb01020194705403b801e11a49ed827126c614ac09586d500824d2c0418065021617340578845028a00ec14385c50141019698b806480831b54152402d804a0044346809300020104016809b002200942ae889b116d00b616980110082000411e85f703b20b1c0078025012612dc2d68631092e0ef4b548683116e11a433588ed04e204ac9a5810b0059010601280110d1a0004049802500220ef445b804100cf0a84022c8ed0da901060088025116e5544000823d05a6004401288b70c621a0c3358497077a0464049804111da03da020c8b704e218c424b83bd02321a0c71996a9001e4d2c085802f0daa0a940418045032200b603380af11361384020802d23f6426419e91ea80cf4a1c90b90d302e623c2022c8b7077a003c3188e33092e046401782710d064d2c08596a90b8e02bc3648041a4de23c40508adf02720e3c85c402f8e160202000c0ef001e00443188001004a1a0c04b87bd09b9000606e8093004a004400380010dea1fe42bc82710d8a00bc22a826501ce09f48fd911d23d20d0408082e505524f5a000c00701ba024c01280110a5601042b180eb008a22dc13884550002019c242404181ba024c01280110c62125c1de88b7023209c416b80ad008103be01288b7002103ae06e80251216004206ec011004a024c31880dd015222da06ec01127a20b4c04980250c6238cc34188b704e211543de84dd01ce204a066c25b0541032666c863b05ad03065df8bb9178203245e24041800e095402040a9801e23b404b4041800e11540bb8b7716ce2db4549804116e5026e23f82a68127009400880210d1a18c42ae8683116e1c943938092804b026c01286790022003c25f86f48137026c008855d14a5026e008809b0ac2294a04dc011004a003c33c807b097e1ce436086bf0c62026c15082430056161424087c100b205f43f5409b804a003c33c807b097e004431896190e721afc75183ad05560b1c169829907024f7c27b85d3024649fc94284b1205d01ee00383ac804b009433c80110c6201ec04d87bb02fa1fe459085790d82021427b81e9015201bc05dc1eb2bf102a631d85bc813701ec37a801081330a6cb10811b01f101ee00784f700f617fc7d9407b801e009427b8011277e01ec2ae846480f718c403d95d50b9d009633c80110c62003c01286f50ff22c840ed86c509ee4efc31793e903d607a41dd869303e250e41c34025801e4efc31785ff078900662ec846480230064012867f002101e627b805b8c5e1f842434039998632946648cb10b6e3262012d3bf004a001c06e802501de04cc33c8019078a032c04c82d3059a5a3402d807f0072016c03c8255104e3df402c8604807300e422f83ac8133009400c80cb078a0374099809909ee0e7426c85972516543454b4099804a006406583c501ba04cc70784f7073a1364423928b15922b6c36c8ad88073016c35884ef123609542e4848f190a18141d681010786123404e85510a26322a012c0ef026619f400c800f019a117c0a680a905a60b3401280c101360264a3680bb08fe3df41f2810b08ca18bc2a8883d0f1e01e484c92192436447c3ee803906be05648c840bb801e0a8c15384f708ca18bc89885510f1d009637d82d305460a9c89883bf04be097401287f2815305540a680ef019a117c09986790cfa00640078137104e1f049f484650c5e171c0be80f303e2154441e8dfd0d1202a423d8079053a0a6c1df80bb0286042c90892150072483c26085731b9901e648d807900fd02a609987c1001e19e433e80cd01de04dc232855127d207c434480190c5e20f42d981ef040a05f42e388271efa01640aa84870fd60a8c16383e5021603ac01c80b901522c9a0aac0ef029a174c0ec414d81de)))) (q (q (ReplayFast.packedGroup 6 0x14cc0f4400b8002001c27b882700221bd433e82d1001e0a8c00581e90c9e1fcc0a39131094a1f049f280188017001c00082d109ee004437a86790cfa0b2c00782a31efa209c31780590d260264a1c83b306ea120c3c78461022e002c0068417093a343c2914011800e19f4000800f09ee209c00883bf00260a6c31786910e92536c01a401380220efc003800109ee0b4400782a304ba097c3f98f2100b5004600880008013014436a4007800e00a40008013082a002401d804f0e5d00a6000801308121054207800905a2095416a80cb00860e74004800105a20954009840f082a102402180cb00760b5445b84ed042e00a42f687910f2a02f401c917b0a1d00e600082d500120b4412a8013081e105420480cb007622dc24b82cb2a560cd402085ad08be281441980750071010612a805d079d00a62e985cb007219b448d95b91211004e004800105a2095401d82d50596003c02484110eea19ec3bc840b0d021dc412280cb00821154469842911d204742ed84ad0bda0f0c0f881f30f1a1274178938d002600a2024c04d00120004168825500760b540078497077a4fec39786310d1a0434054804908aa22a42b08bb0809b00ec45b803b001200041688255009a032c20b82d50596003c24b83bd00821154469841d00ba0dac2c686331f5607e406b8451012e1d043bf845f0eb90176469841d10b21634131865e809b00249fd4049815211540bb8b6d16ee2a4c5aa8df916e5010e56d8acb15262b645648acd0db21cf4088404192360b7c807403b8cf2002400784bf0076000400383ad04c2294a01dc4f700120004168800704aa19fc16a800f025e4fec065839d0f8217a456d8a9315b22b2456685b3237900a63a782f48047157432281fb03a5005e33f8028801300240008029001e005c207805f0009005e00480010052005c00480230c665aa4341866b007624dc004803fa75a001201dc0230c66002434180170002001c1e083c5007622dc069403b884e125c1688403087622dc03080d106f6047c6048127011a073a00bc0090002005c014c4110eea001200bc023001200f40048023077a125c7d585ad00521c6423c86330002001c16a82cb05a2003c3de801709ba18f42018097066209946048127039e3b7c05887f51dc201544ab817108ea0e32014c02300120004014803b007b22a4069402988221dd4014403b804600041e0807d084e002400382d505a23eac24b8017080610ec45b806101a20dec08f8c0900ee073c76f87f507b6229c4ab80258e3a03a40b88fee802f003c0ef8004801300943dd8679004618cc003800f09ee3df435a80850bfe118400493ad00f2005c34c402589ee2512011c07b0041004621c93e8800713dc3e080f28003003c0088631000219ec3b2876b004610a4012803b000600f437b84d5007e18ec064846105d6010c14f403f801e009400880010046000c01e805d007e003c01280110c62000433d87650ed6008c01d9557000603d43b9803d0dee1844361842909aa1a7c3c684690d8a243c136867f291a012490380410a761aa2024c0490a6e0134b50835900c9012609480b4807f003c01280110c62000433d87650ed6008c01d9557000603d401e86f70d861dcc21484d50d3e1e3434286c5121e19fc16382d300920b8c270803f00bb52340a84049847a0a64a878135262e054201fc1d9007e3b4424985592c520c343cb403fa18642ec25490bc807b19ec318849b024a1b9c06682c70e81000e00780110c62000433d87650ed6008c001803b8dd220d40894003800e00040128023002219ec318800f0092000c01e86f70d3e1b141a3936105d650e406484848007001c00880010eca19fc011842900920094aab87730c62003c1cd86f70c221b0c36284d5121e1a7c3c68469000622a49e88cd904aa076401d91fb00820e5a01dc1d908a2235404080f10075000e00880010ee6003c31880070eca1dac33f802308520124012955707361bdc30886c309aa1a7c3c684690d8a000c134828100ba00fc22888d5010216d456a8cc1061a3282040d287229e0d0492b40658a6e5a841a090a880bb0b4c03540038dee1b14361839b000e002400a800302a6095401f845111aa107429b96a1068204f48544049804600040088631001e0494373812103e63cea012c001002219fc0108765004619ec2fe876b0ee618c40078025277e20441df825701aa17a2012c7650cf617f433f80210ed618c4012803d0c2a187439a80c9078a0bac18b8442804b1d9433d85fd0781008e00880010cf618c400780250092008a028d5bd08c1008e00780110002008c012805100ba18c433d876b0ee60a8409286f70d8a4d6c3a7405d80220004011802500a21dac3b28053854e0a84041865904d5014600080252aae008c008876b0eca19ec33f8631001e001c12a845500a222a4029803d0d0a032c88e91fb1f6e425c1ac8ac916d23234641816f08ad014e003839b107244748fd92091f6e425c8c7862906b20172028c7650ed619fc1b380070c620954aab867b0ee600fc30a87d2807f0e6c88e920723fa14fc131402580460044000876b0eca19ec33f87730c62003c1c480211152009438c86eb0dc618f40a78cd908c203240ec800b00860aa446d82a3181222cc4a880e30e9a0eec22a8f112a4e00fc261803b8b6a2fc2012c0010022) (q (ReplayFast.packedGroup 5 0x446a00ac00b0012000c00082d5059600549fd801305c60ab42a18293002223a42e3871e802b000c24b800b0012001c136800105aa0b4400a801301b2007417182490559005616a82d1081e100c00a801925ce082c2a3852b28f5006624b959108ce0d5419f8e392275005606c801d05c615540a840118526004447481b6802703d4082926e8023537c04f86db0af5003624b8e330431002e00188b7000600fc004c003116e0004168800700060024005800d0022026c16a871302a24d5c0d984ed28ea125c41887910b5e5034280801301ea01aa009c27f176100462078150801b14ac000800705a2000c004800b0542090c04d826d05aa0b2c24b83bd27f613b40068409270a174c0df81b30292052c71c8795262220cc02b936111ce221c23780a3065e0312006c0030002001c1688009001602ac276800910fe20c40e480010006002c9fd83bd0a56001c16882a1013609b416a8011002603d4006401384d64d84473888701f613fa005c03d00410026001800704da000416883e90012026c45b800b002613b424b8015036a006c6898025058a172c00c4025976614849b0823127be0ce200dc0a50c721b2c1d4888322a5006600a800105a206d4003800305960fa420b85d90d1e00640368d1300e604fc9be86dd28aa04148634019814a18e436594810d6d0056001800105a201fc00a84311a6a2e541d78752802b040c09d401380124fea005c00300020b440038009013622dc1508243005609b416a852b0ade125c9fd84ed0ba617842f185c7082e37f400580110026090c01583d9109a51541be80d10e09004e9b093df00190046001800105a201fc3d980f5010d002e2b785c71bfa15ac295800704da000416a82d111f6382400d8015025a038407a800d0f6601fa004c003000e09b400082d505960b4400780210c6611fc23c85ad1f56035430786170cd2066c12180050056103c20183b3087210ec03080d10e2e15c4005800905b23ac42d98f890022004c3fa81cf1dc23b7c02a858d08025682009c07f004e060406f40118c6e078400887f5039e3b7c0128054802301fc6a687af06da2e52005c2430056117c42e8163032a015a001c001000e19f427b800303d20b4400582a1054e020c00781408007001c00084f71efa209c168800b054e003c0088003079611942b081af12650046003800109ee3df4413800b0cf219f4168800f00221f04001805927d20f2c02981f1082e0ca43a740118ca6004441e8a49012900467be8f5d0f86194c0f886950ea2014a006c85f04c64a641a492508017001c33c867d09ee002c14d800d080e09e2006c0110cfa001c005808309ee) (ReplayFast.packedGroup 4 0x1c00082d100420a841538089010638cc1de82d50596003c346800d002a09ac1e693fb0061005620c802f1c3a00c2006c00b00121a34295800105a2001c0018021054e11f427096550c620a8403886631c660ef4369826d05aa0b2c1f4800d002223a4a2a841b018607cc9fd87bd2aa217b42d985c7113a005400c80c107162a6400f8ba280330e841c78d6b184203f46b24015913a0e5400a8b85110e05cc0598b58802b0454186817300c63042008c00105a2001c001800b00420ef4033400d8e32011416c800d10be00dc14a8236801b206440d882d10fa003441f82b1012240d2006d1d523a656648ec400b80061eec0be800f001213dc7d980f30d221b0c05d400980060024010872e8013000c00781308007002400188b68013000416882d5000e09b4004800b002a35a4008801900060b2c319800f0d0600343ed93fb036a38ac0258f010061006689390192486480c916862d00661c8411b881b10fa1f2c920401180020b44003800b002a35a400185ad0c66002416a82cb001e003400c87db00d24fec00988b500221b6404780c7017100660058015000616b4004801927f6004a00cc00105aa0b4481b929d095a0e4c715846701d9005600a800b0012001c00082d505a212bc3ec8365054e246c044807f036a0d5419f81cd1cd2))) (q (ReplayFast.packedGroup 3 0x41c035871f106257ac3898753058a05a2002c2a10cb2001426582430056196400786b30d8e09ac2b2850126fe0e4413f8752800b003c150826f048600ac27695f303fe1acc36393df0aca078c4094003800e000416880030012003400282a7011200b43974005800e000c1dc800f00020b44004800d0022001416a868d001622a40fa8425004620a2008c6332a6e3ecc03785ff03d10036001800100120b44003809b07720354121802b09ee002e007864500090026003800300020b2c16880090c62002c0108497077a5aa41538089001a12040088661052220cc0fe87c711fa2c82006c0090006002cb2a86312d52) (q (ReplayFast.packedGroup 2 0x1182000c00f0002000c3ba867b0d021dc400b82450002000c00b87710ef2001c1688005013617a2002c00105aa000c33f84110ef2005c00282e3002612ba002c0010006005c3b487710d021de433d8775082219fc20a800705aa0b2c168800f0542196443b800511d251542f693df03de07c40f993450f3e) (ReplayFast.packedGroup 1 0x128d2022ca3c94c909f2086c3c98795090e122427586330b5a3eac9e1860f0c36022c08786ff008e02dc23b81670aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35328 : (runProg 6 (evenMask 217) (s35328,get4 s35328 0) p35328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z6911,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4413 u90 90),(R Z7504 u88 88),(R u79 Z754 79)⟩,⟨(R Z1526 u22 22),Z5094,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2521 49),Z5958,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3647,(R Z7050 u116 116),(R u100 Z174 100)⟩,⟨Z980,Z4698,Z7634,Z980⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5223 u90 90),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6158 u116 116),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z386,Z3876,Z7176,Z386⟩,⟨Z1190,(R Z4825 u90 90),Z7839,Z1190⟩,⟨Z2084,Z5481,Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z6406,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4110 u76 76),(R Z7280 u116 116),(R u15 Z634 15)⟩,⟨Z1389,(R Z4958 u76 76),Z1389,Z1389⟩,⟨(R (R Z2238 u108 108) u111 111),Z5660,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3234 63),Z6698,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z6958 u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4470,(R Z7524 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5116,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6014,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3692,(R Z7088 u88 88),(R u65 Z232 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4744 u76 76),Z7663,(R (R Z1018 u88 88) u116 116)⟩,⟨Z1923,Z5263,Z1923,Z1923⟩,⟨Z2855,Z6203,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3982,(R Z7205 u88 88),(R u1 Z426 1)⟩,⟨Z1257,Z4853,Z1257,Z1257⟩,⟨Z2130,(R Z5516 u90 90),Z2130,Z2130⟩,⟨(R u44 Z3087 44),Z6466,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z690,Z4164,Z7332,Z690⟩,⟨Z1406,(R Z4980 u76 76),Z1406,Z1406⟩,⟨Z2327,Z5732,Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z6750 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,Z6982,(R u65 Z64 65)⟩,⟨(R Z914 u90 90),Z4542,(R (R Z7549 u88 88) u116 116),(R Z914 u90 90)⟩,⟨Z1655,Z5146,Z1655,Z1655⟩,⟨(R u49 Z2598 49),Z6062,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3738,Z7112,(R Z295 u102 102)⟩,⟨Z1075,Z4765,Z7697,Z1075⟩,⟨Z1978,Z5304,Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6255,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z481,Z4030,(R Z7224 u116 116),Z481⟩,⟨Z1293,Z4889,Z1293,Z1293⟩,⟨(R u44 Z2148 44),(R Z5559 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3151 127),Z6535,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z710,Z4246,(R Z7392 u116 116),Z710⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5009 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),Z5818,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z6803 u88 88) u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7019 u116 116),(R u65 Z117 65)⟩,⟨Z960,Z4646,Z7581,Z960⟩,⟨(R Z1763 u102 102),Z5185,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2673 u36 36),Z6106,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z349,Z3827,Z7136,Z349⟩,⟨Z1141,Z4802,Z7742,Z1141⟩,⟨Z2030,Z5436,Z2030,Z2030⟩,⟨Z2989,(R Z6338 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z550 79),(R Z4070 u76 76),Z7248,(R u79 Z550 79)⟩,⟨Z1311,(R Z4915 u76 76),Z1311,Z1311⟩,⟨Z2181,(R Z5586 u90 90),Z2181,Z2181⟩,⟨(R Z3202 u54 54),Z6586,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),Z4360,Z7443,(R u15 Z731 15)⟩,⟨Z1495,(R Z5054 u76 76),Z1495,Z1495⟩,⟨(R u112 Z2494 112),Z5842,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3359,Z6890,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z6918 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4418 u90 90),(R (R Z7509 u88 88) u116 116),(R u15 Z760 15)⟩,⟨(R u86 Z1534 86),Z5100,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),Z5966,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3672,Z7057,(R u100 Z183 100)⟩,⟨Z984,Z4722,(R Z7640 u116 116),Z984⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5229 u90 90),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z6170,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z397,Z3880,Z7181,Z397⟩,⟨Z1200,Z4835,Z1200,Z1200⟩,⟨Z2107,Z5487,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z6415,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4118 u76 76),(R Z7291 u116 116),(R u79 Z648 79)⟩,⟨Z1394,(R Z4964 u76 76),Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z5691,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3239 63),Z6713,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z6962,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4488,(R Z7530 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5125,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6027,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,Z7095,(R u65 Z239 65)⟩,⟨Z1023,(R Z4749 u76 76),Z7669,Z1023⟩,⟨(R u38 Z1929 38),Z5285,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2878,Z6218,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),(R Z3996 u90 90),(R Z7209 u88 88),(R u65 Z441 65)⟩,⟨Z1274,Z4858,Z1274,Z1274⟩,⟨Z2135,(R Z5521 u90 90),Z2135,Z2135⟩,⟨(R (R Z3118 u108 108) u116 116),Z6494,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z694,Z4178,Z7344,Z694⟩,⟨Z1410,(R Z4988 u76 76),Z1410,Z1410⟩,⟨(R Z2342 u111 111),Z5737,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3265 63),Z6763,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z6986,(R u65 Z69 65)⟩,⟨Z926,Z4548,(R (R Z7561 u88 88) u116 116),Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5167,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6069,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,Z7118,(R u15 Z315 15)⟩,⟨(R u86 Z1110 86),(R Z4770 u90 90),Z7705,(R u86 Z1110 86)⟩,⟨Z2004,Z5312,Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6278,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z492,Z4042,Z7229,Z492⟩,⟨Z1297,Z4895,Z1297,Z1297⟩,⟨(R u44 Z2152 44),(R Z5565 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3162 127),Z6547,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,Z4318,(R Z7402 u88 88),Z714⟩,⟨Z1452,(R Z5030 u76 76),Z1452,Z1452⟩,⟨(R u112 Z2377 112),Z5823,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z6817,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7037,(R u65 Z128 65)⟩,⟨Z967,Z4656,Z7591,Z967⟩,⟨(R Z1789 u36 36),Z5192,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6122,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z365,Z3832,Z7148,Z365⟩,⟨Z1167,Z4810,Z7755,Z1167⟩,⟨(R u38 Z2046 38),Z5442,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3002,(R Z6358 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),(R Z4076 u76 76),(R Z7254 u116 116),(R u79 Z557 79)⟩,⟨Z1357,(R (R Z4923 u76 76) u90 90),Z1357,Z1357⟩,⟨(R Z2185 u108 108),Z5606,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u118 Z3212 118),Z6599,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z737 15),Z4368,(R Z7489 u88 88),(R u15 Z737 15)⟩,⟨Z1500,(R Z5059 u90 90),Z1500,Z1500⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z5855,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3392,Z6894,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z6948 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4444,(R Z7514 u88 88),(R u15 Z766 15)⟩,⟨(R u86 Z1541 86),(R Z5104 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2531 113),Z5982,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7072,(R u1 Z200 1)⟩,⟨Z988,(R Z4733 u76 76),Z7645,Z988⟩,⟨(R u38 Z1879 38),(R Z5234 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2837 127),Z6182,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3884,Z7187,(R Z403 u88 88)⟩,⟨(R Z1205 u22 22),Z4842,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2113,Z5498,Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R Z6438 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4134 u90 90),(R Z7309 u88 88),(R u79 Z659 79)⟩,⟨Z1398,(R (R Z4968 u76 76) u90 90),Z1398,Z1398⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5705,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3248 127),Z6720,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,Z6972,(R u1 Z40 1)⟩,⟨Z864,Z4510,(R Z7538 u88 88),Z864⟩,⟨Z1628,Z5135,Z1628,Z1628⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6035,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u38 Z256 38),Z3724,Z7100,(R u38 Z256 38)⟩,⟨(R Z1046 u22 22),(R Z4754 u90 90),(R Z7682 u116 116),(R Z1046 u22 22)⟩,⟨(R u38 Z1937 38),Z5290,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u118 Z2888 118),Z6230,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4006,Z7215,(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),Z4880,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2139 44),(R Z5531 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6510,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z702,Z4186,(R Z7350 u116 116),Z702⟩,⟨Z1414,(R Z4996 u76 76),Z1414,Z1414⟩,⟨(R Z2347 u111 111),Z5742,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3271 63),Z6768,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z6993,Z88⟩,⟨Z939,Z4624,Z7568,Z939⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5172,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),Z6079,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z7122,(R u79 Z331 79)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z4777,Z7711,(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2013,(R Z5423 u90 90),Z2013,Z2013⟩,⟨Z2961,Z6298,Z2961,Z2961⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4050 u76 76),(R Z7235 u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1301,Z4902,Z1301,Z1301⟩,⟨Z2167,(R Z5571 u90 90),Z2167,Z2167⟩,⟨(R u127 Z3166 127),(R Z6559 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,Z4328,Z7423,Z718⟩,⟨Z1470,(R Z5036 u76 76),Z1470,Z1470⟩,⟨(R u112 Z2386 112),Z5829,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z6828,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7041,Z141⟩,⟨Z972,Z4672,Z7606,Z972⟩,⟨(R u100 Z1799 100),Z5211,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),Z6134,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z372,Z3848,Z7159,Z372⟩,⟨(R Z1176 u88 88),(R Z4814 u90 90),Z7765,(R Z1176 u88 88)⟩,⟨(R u100 Z2063 100),Z5452,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3012,(R Z6366 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u44 Z580 44),(R Z4090 u76 76),Z7265,(R u44 Z580 44)⟩,⟨Z1364,(R Z4930 u76 76),Z1364,Z1364⟩,⟨Z2189,Z5635,Z2189,Z2189⟩,⟨(R u118 Z3218 118),(R Z6642 u116 116),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4380 u90 90),(R Z7493 u88 88),(R u79 Z743 79)⟩,⟨Z1506,Z5068,Z1506,Z1506⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5867,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3397,Z6901,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z6952 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4460,(R (R Z7519 u88 88) u116 116),(R u79 Z792 79)⟩,⟨Z1553,(R Z5110 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z5994,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R Z7084 u88 88),(R u65 Z221 65)⟩,⟨Z999,(R Z4738 u76 76),Z7651,Z999⟩,⟨(R Z1918 u102 102),Z5256,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z6195,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3930,Z7201,(R u1 Z408 1)⟩,⟨Z1239,Z4847,Z1239,Z1239⟩,⟨Z2121,Z5508,Z2121,Z2121⟩,⟨Z3071,Z6451,Z3071,Z3071⟩⟩,⟨⟨Z676,Z4146,(R (R Z7317 u88 88) u116 116),Z676⟩,⟨Z1402,(R (R Z4974 u76 76) u90 90),Z1402,Z1402⟩,⟨Z2316,Z5727,Z2316,Z2316⟩,⟨(R u127 Z3253 127),(R Z6734 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z6976,(R u1 Z44 1)⟩,⟨Z888,Z4528,(R (R Z7543 u88 88) u116 116),Z888⟩,⟨Z1644,Z5141,Z1644,Z1644⟩,⟨(R u113 Z2576 113),Z6050,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3729,Z7107,(R u86 Z281 86)⟩,⟨(R u86 Z1053 86),Z4760,Z7691,(R u86 Z1053 86)⟩,⟨(R u38 Z1946 38),Z5296,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2920 49),Z6242,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z471,Z4022,Z7219,Z471⟩,⟨Z1289,Z4884,Z1289,Z1289⟩,⟨Z2144,(R Z5537 u90 90),Z2144,Z2144⟩,⟨(R u63 Z3126 63),(R Z6522 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z706,Z4206,Z7361,Z706⟩,⟨Z1438,(R Z5004 u76 76),Z1438,Z1438⟩,⟨(R u38 Z2356 38),Z5750,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3294 127),(R Z6795 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,Z7008,(R u1 Z102 1)⟩,⟨Z949,Z4638,(R Z7575 u116 116),Z949⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R Z2668 u36 36),Z6098,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z7129,(R u79 Z341 79)⟩,⟨Z1129,Z4782,Z7729,Z1129⟩,⟨(R Z2025 u111 111),(R Z5429 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2978,Z6311,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4062 u76 76),Z7241,Z512⟩,⟨Z1305,(R (R Z4907 u76 76) u90 90),Z1305,Z1305⟩,⟨Z2171,(R Z5579 u90 90),Z2171,Z2171⟩,⟨(R Z3198 u54 54),Z6571,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z722,Z4348,(R Z7431 u116 116),Z722⟩,⟨Z1480,(R Z5042 u76 76),Z1480,Z1480⟩,⟨(R Z2399 u102 102),Z5836,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3351,Z6880,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3641,Z7045,(R Z163 u36 36)⟩,⟨Z976,Z4686,Z7622,Z976⟩,⟨(R u100 Z1845 100),Z5219,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6142,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨Z378,Z3868,(R Z7171 u116 116),Z378⟩,⟨Z1181,(R Z4820 u90 90),(R Z7800 u116 116),Z1181⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5459,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R Z3016 u90 90),(R (R Z6390 u88 88) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z586,(R Z4097 u76 76),Z7271,Z586⟩,⟨Z1375,(R (R Z4952 u76 76) u90 90),Z1375,Z1375⟩,⟨Z2229,Z5650,Z2229,Z2229⟩,⟨(R u118 Z3223 118),Z6670,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4400 u90 90),(R Z7500 u88 88),(R u79 Z748 79)⟩,⟨Z1513,(R Z5088 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2512 49),(R Z5943 u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3417,Z6906,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z6913,(R u1 Z6 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4414 u90 90),(R Z7505 u88 88),(R (R u79 Z757 79) u111 111)⟩,⟨(R u86 Z1528 86),Z5095,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3649,Z7052,(R u100 Z177 100)⟩,⟨Z981,Z4700,Z7635,Z981⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5224 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6159 u116 116),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z390,Z3877,Z7177,Z390⟩,⟨Z1191,Z4827,(R Z7841 u116 116),Z1191⟩,⟨Z2096,Z5482,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6410,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4112 u76 76),Z7282,(R u79 Z645 79)⟩,⟨Z1390,(R Z4959 u76 76),Z1390,Z1390⟩,⟨(R (R Z2240 u108 108) u111 111),Z5661,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3235 63),Z6699,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z6959,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4472,(R Z7525 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5120,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6015,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z233 65),Z3696,(R Z7091 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4745 u76 76),(R Z7664 u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z1925 38),Z5265,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2859,Z6206,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R Z7206 u88 88),(R u65 Z434 65)⟩,⟨Z1259,Z4854,Z1259,Z1259⟩,⟨Z2131,(R Z5518 u90 90),Z2131,Z2131⟩,⟨(R u44 Z3091 44),Z6470,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z691,Z4168,Z7336,Z691⟩,⟨Z1407,(R Z4983 u76 76),Z1407,Z1407⟩,⟨Z2328,Z5733,Z2328,Z2328⟩,⟨(R u127 Z3261 127),Z6751,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,Z6983,(R u65 Z65 65)⟩,⟨Z917,Z4544,(R Z7551 u88 88),Z917⟩,⟨(R Z1656 u88 88),Z5147,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2606 49),Z6063,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z300,Z3739,Z7114,Z300⟩,⟨(R u86 Z1107 86),Z4766,Z7701,(R u86 Z1107 86)⟩,⟨Z1999,Z5305,Z1999,Z1999⟩,⟨(R u113 Z2946 113),Z6258,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z483,Z4032,Z7226,Z483⟩,⟨Z1294,Z4891,Z1294,Z1294⟩,⟨(R u44 Z2149 44),(R Z5561 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3152 127),Z6538,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z711,Z4250,(R Z7396 u116 116),Z711⟩,⟨(R Z1445 u76 76),(R Z5010 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2367,Z5820,Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R Z6805 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7021,(R u65 Z118 65)⟩,⟨Z964,Z4648,Z7584,Z964⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨Z2700,Z6110,Z2700,Z2700⟩⟩,⟨⟨Z353,Z3829,Z7137,Z353⟩,⟨Z1142,Z4805,(R Z7745 u116 116),Z1142⟩,⟨(R u38 Z2033 38),Z5438,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2992,Z6346,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),(R Z4071 u76 76),Z7249,(R u79 Z551 79)⟩,⟨Z1341,(R Z4918 u76 76),Z1341,Z1341⟩,⟨Z2182,Z5601,Z2182,Z2182⟩,⟨(R Z3203 u54 54),Z6587,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z732 15),Z4362,Z7444,(R u15 Z732 15)⟩,⟨Z1496,(R Z5055 u76 76),Z1496,Z1496⟩,⟨(R u112 Z2495 112),Z5850,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3372,Z6891,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z6929 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4420 u90 90),(R Z7511 u88 88),(R u15 Z761 15)⟩,⟨(R u86 Z1535 86),Z5101,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),Z5970,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3675,Z7067,(R u100 Z186 100)⟩,⟨Z985,Z4724,Z7642,Z985⟩,⟨Z1871,(R Z5230 u90 90),Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6174,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3881,Z7182,(R Z400 u88 88)⟩,⟨Z1201,Z4836,Z1201,Z1201⟩,⟨Z2108,Z5491,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z6418,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4120 u76 76),Z7297,(R u79 Z656 79)⟩,⟨Z1395,(R Z4965 u76 76),Z1395,Z1395⟩,⟨(R u44 Z2252 44),Z5692,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3242 63),Z6714,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z6965,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4492,(R Z7531 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,Z5126,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6030,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3704,Z7096,Z244⟩,⟨Z1037,(R Z4750 u76 76),(R Z7670 u116 116),Z1037⟩,⟨(R u38 Z1931 38),Z5286,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2880 u54 54),Z6219,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),Z3998,(R Z7211 u88 88),(R u65 Z446 65)⟩,⟨Z1277,Z4876,Z1277,Z1277⟩,⟨Z2136,(R Z5525 u90 90),Z2136,Z2136⟩,⟨(R Z3119 u116 116),Z6495,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z695,Z4180,Z7346,Z695⟩,⟨Z1411,(R Z4989 u76 76),Z1411,Z1411⟩,⟨(R Z2343 u111 111),Z5738,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3266 63),(R Z6765 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z6989 u116 116),(R u65 Z70 65)⟩,⟨Z934,Z4550,(R Z7563 u88 88),Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5169,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6070,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3765,Z7119,(R u15 Z318 15)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4772,Z7706,(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2006,(R Z5418 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2955 113),(R Z6282 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z503,Z4044,Z7230,Z503⟩,⟨Z1298,Z4896,Z1298,Z1298⟩,⟨Z2153,(R Z5567 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3163 127),Z6554,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,Z4320,(R Z7410 u88 88),Z715⟩,⟨Z1464,(R Z5031 u76 76),Z1464,Z1464⟩,⟨(R u112 Z2378 112),Z5825,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z6818,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7038,(R u65 Z129 65)⟩,⟨Z969,Z4662,Z7596,Z969⟩,⟨(R u100 Z1796 100),(R Z5208 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6126,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z366,Z3842,(R Z7149 u116 116),Z366⟩,⟨Z1168,Z4811,(R Z7756 u116 116),Z1168⟩,⟨(R (R Z2055 u36 36) u48 48),Z5443,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3003,(R Z6359 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z562 u76 76),(R Z4077 u76 76),Z7256,(R Z562 u76 76)⟩,⟨Z1361,(R Z4924 u76 76),Z1361,Z1361⟩,⟨(R Z2186 u108 108),Z5607,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u118 Z3214 118),(R Z6619 u116 116),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4370 u90 90),(R Z7490 u88 88),(R u15 Z739 15)⟩,⟨Z1501,Z5062,Z1501,Z1501⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z5856,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3393,Z6895,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z6949 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4448,(R Z7515 u88 88),(R u79 Z786 79)⟩,⟨Z1542,(R Z5107 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2532 113),Z5986,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3682,Z7081,(R u1 Z201 1)⟩,⟨Z989,(R Z4734 u76 76),Z7646,Z989⟩,⟨(R u38 Z1880 38),Z5236,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2840 127),Z6186,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3885,Z7189,(R Z404 u88 88)⟩,⟨Z1235,Z4843,Z1235,Z1235⟩,⟨Z2115,Z5500,Z2115,Z2115⟩,⟨(R u127 Z3062 127),Z6446,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4138,(R Z7310 u88 88),(R u79 Z660 79)⟩,⟨Z1399,(R (R Z4971 u76 76) u90 90),Z1399,Z1399⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5706,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3249 127),Z6721,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z6973,(R u1 Z41 1)⟩,⟨(R Z885 u22 22),Z4512,(R Z7539 u88 88),(R Z885 u22 22)⟩,⟨Z1629,Z5136,Z1629,Z1629⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6038,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3725,Z7101,(R u38 Z262 38)⟩,⟨(R Z1048 u22 22),Z4755,Z7684,(R Z1048 u22 22)⟩,⟨(R u38 Z1939 38),Z5291,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u118 Z2899 118),Z6231,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4008,Z7216,(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z4881,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2140 44),(R Z5534 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6511,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z703,Z4188,Z7352,Z703⟩,⟨Z1425,(R Z4999 u76 76),Z1425,Z1425⟩,⟨Z2348,Z5744,Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z6776 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z6995,(R u1 Z91 1)⟩,⟨Z940,Z4626,Z7570,Z940⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5173,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2654,Z6087,Z2654,Z2654⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7124,(R u79 Z334 79)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z4778,Z7714,(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2015,(R Z5424 u90 90),Z2015,Z2015⟩,⟨Z2965,Z6302,Z2965,Z2965⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4052 u76 76),Z7237,(R (R Z509 u76 76) u90 90)⟩,⟨Z1302,Z4903,Z1302,Z1302⟩,⟨Z2168,(R Z5572 u90 90),Z2168,Z2168⟩,⟨Z3177,Z6566,Z3177,Z3177⟩⟩,⟨⟨Z719,Z4340,Z7424,Z719⟩,⟨Z1471,(R Z5039 u76 76),Z1471,Z1471⟩,⟨(R u112 Z2387 112),Z5830,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3633,Z7042,Z146⟩,⟨Z973,Z4676,(R Z7609 u116 116),Z973⟩,⟨(R u100 Z1800 100),Z5214,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),Z6135,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z374,Z3854,(R Z7160 u116 116),Z374⟩,⟨(R Z1177 u88 88),(R Z4815 u90 90),(R Z7767 u116 116),(R Z1177 u88 88)⟩,⟨(R u112 Z2064 112),Z5453,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3013 u90 90),(R Z6374 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4092 u76 76),Z7266,(R u44 Z581 44)⟩,⟨Z1366,(R Z4934 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2191 44),Z5636,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u118 Z3220 118),Z6659,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4390 u90 90),(R Z7494 u88 88),(R u79 Z744 79)⟩,⟨Z1507,Z5070,Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R Z6903 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z6953 u88 88),(R u65 Z28 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4462,(R Z7521 u88 88),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5112 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z5998,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3689,(R Z7085 u88 88),(R u65 Z225 65)⟩,⟨Z1004,(R Z4739 u76 76),Z7652,Z1004⟩,⟨(R Z1919 u102 102),Z5260,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),Z6198,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3974 u76 76),(R Z7202 u88 88),(R u1 Z411 1)⟩,⟨Z1241,Z4848,Z1241,Z1241⟩,⟨Z2122,(R Z5509 u90 90),Z2122,Z2122⟩,⟨(R u44 Z3079 44),Z6454,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z682,Z4148,(R Z7319 u88 88),Z682⟩,⟨Z1403,(R (R Z4976 u76 76) u90 90),Z1403,Z1403⟩,⟨Z2317,Z5729,Z2317,Z2317⟩,⟨(R u127 Z3254 127),Z6735,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,Z6978,(R u1 Z45 1)⟩,⟨(R Z889 u22 22),Z4532,(R Z7545 u88 88),(R Z889 u22 22)⟩,⟨Z1645,Z5142,Z1645,Z1645⟩,⟨(R u113 Z2577 113),Z6051,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3732,Z7108,(R u86 Z285 86)⟩,⟨(R u86 Z1057 86),Z4761,Z7693,(R u86 Z1057 86)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5297,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u49 Z2921 49),Z6246,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,Z4024,Z7220,Z472⟩,⟨Z1290,Z4886,Z1290,Z1290⟩,⟨Z2145,(R Z5539 u90 90),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6530,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,Z4210,(R Z7374 u116 116),Z707⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5005 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2357 38),Z5751,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3295 127),(R Z6796 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,Z7009,(R u1 Z104 1)⟩,⟨Z950,Z4640,Z7577,Z950⟩,⟨(R u38 Z1729 38),Z5178,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2669,Z6099,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z343 79),Z3800,Z7131,(R u79 Z343 79)⟩,⟨Z1130,Z4783,(R Z7731 u116 116),Z1130⟩,⟨(R Z2027 u111 111),(R Z5430 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2981,Z6314,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4066 u76 76) u90 90),Z7244,(R u15 Z518 15)⟩,⟨Z1306,(R Z4910 u76 76),Z1306,Z1306⟩,⟨Z2172,(R Z5580 u90 90),Z2172,Z2172⟩,⟨(R Z3199 u54 54),Z6574,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z723,Z4350,Z7435,Z723⟩,⟨Z1490,(R Z5045 u76 76),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5837,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3642,Z7046,(R Z164 u36 36)⟩,⟨Z977,Z4688,Z7629,Z977⟩,⟨(R u100 Z1848 100),Z5220,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6146,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨Z379,Z3873,Z7173,Z379⟩,⟨Z1187,(R Z4821 u90 90),(R Z7805 u116 116),Z1187⟩,⟨(R u100 Z2075 100),Z5461,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3017 u90 90),(R Z6398 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z618,(R Z4098 u76 76),(R Z7275 u116 116),Z618⟩,⟨Z1376,(R Z4953 u76 76),Z1376,Z1376⟩,⟨Z2230,Z5651,Z2230,Z2230⟩,⟨Z3226,Z6671,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z749 79),(R Z4402 u90 90),(R Z7501 u88 88),(R u79 Z749 79)⟩,⟨Z1516,Z5089,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z5951,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,Z6907,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R Z6914 u116 116),(R u1 Z9 1)⟩,⟨Z758,(R Z4415 u90 90),(R Z7506 u88 88),Z758⟩,⟨Z1529,Z5097,Z1529,Z1529⟩,⟨(R u113 Z2525 113),Z5962,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z179,Z3651,(R Z7054 u88 88),Z179⟩,⟨Z982,Z4704,Z7636,Z982⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5227 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2806,Z6166,Z2806,Z2806⟩⟩,⟨⟨Z392,Z3878,Z7178,Z392⟩,⟨Z1192,Z4831,Z1192,Z1192⟩,⟨Z2104,Z5483,Z2104,Z2104⟩,⟨(R u127 Z3045 127),Z6411,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4114 u76 76),(R Z7287 u116 116),(R u79 Z646 79)⟩,⟨Z1392,(R Z4960 u76 76),Z1392,Z1392⟩,⟨(R Z2241 u111 111),Z5662,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3237 63),(R Z6706 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z6960,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4482,(R Z7527 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5122,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6018 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,(R (R Z7092 u88 88) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4746 u76 76),Z7666,(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1926 38),Z5266,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2866,Z6210,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z437 65),Z3992,(R Z7207 u88 88),(R u65 Z437 65)⟩,⟨Z1260,Z4856,Z1260,Z1260⟩,⟨Z2133,(R Z5519 u90 90),Z2133,Z2133⟩,⟨Z3101,(R Z6482 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z692,Z4170,(R Z7340 u116 116),Z692⟩,⟨Z1408,(R Z4984 u76 76),Z1408,Z1408⟩,⟨Z2329,Z5735,Z2329,Z2329⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6752,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,Z6984,(R u65 Z66 65)⟩,⟨Z922,Z4545,(R Z7553 u88 88),Z922⟩,⟨(R Z1657 u88 88),Z5165,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6066,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3741,(R Z7115 u116 116),(R u15 Z308 15)⟩,⟨(R u86 Z1108 86),Z4767,(R Z7702 u116 116),(R u86 Z1108 86)⟩,⟨Z2001,Z5310,Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6262,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,Z4038,Z7227,Z484⟩,⟨Z1295,Z4892,Z1295,Z1295⟩,⟨(R u44 Z2150 44),(R Z5563 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3153 127),Z6542,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z712,(R Z4314 u90 90),(R Z7399 u88 88),Z712⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5011 u76 76),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2368 38),Z5821,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6806,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7026,(R u65 Z126 65)⟩,⟨Z965,Z4650,Z7587,Z965⟩,⟨(R Z1786 u36 36),Z5190,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2713 49),(R Z6114 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z356,Z3830,Z7144,Z356⟩,⟨Z1153,Z4806,Z7747,Z1153⟩,⟨(R u38 Z2034 38),Z5440,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2994,Z6347,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z555 79),(R Z4072 u76 76),Z7251,(R u79 Z555 79)⟩,⟨Z1343,(R Z4919 u76 76),Z1343,Z1343⟩,⟨(R Z2183 u108 108),Z5603,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u118 Z3208 118),(R Z6590 u116 116),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4364,(R Z7450 u116 116),(R u15 Z734 15)⟩,⟨Z1497,(R Z5056 u76 76),Z1497,Z1497⟩,⟨(R u112 Z2496 112),Z5851,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z6946 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4426,(R Z7512 u88 88),(R u15 Z763 15)⟩,⟨Z1536,(R Z5102 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z5974 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3677,Z7069,(R Z188 u76 76)⟩,⟨Z986,Z4726,Z7643,Z986⟩,⟨(R u38 Z1873 38),(R Z5232 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),(R Z6178 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z401,Z3882,Z7184,Z401⟩,⟨Z1202,Z4837,Z1202,Z1202⟩,⟨Z2110,Z5493,Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z6426,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4122,(R Z7307 u88 88),(R u79 Z657 79)⟩,⟨Z1396,(R (R Z4966 u76 76) u90 90),Z1396,Z1396⟩,⟨(R u44 Z2258 44),Z5699,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3244 63),Z6718,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z6970,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4502,(R Z7532 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1617,Z5127,Z1617,Z1617⟩,⟨(R u49 Z2550 49),Z6031,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3706,Z7097,Z247⟩,⟨(R Z1044 u22 22),Z4751,Z7672,(R Z1044 u22 22)⟩,⟨(R u38 Z1933 38),Z5287,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2881 u54 54),(R Z6222 u116 116),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R (R Z7212 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1280,Z4877,Z1280,Z1280⟩,⟨(R u44 Z2137 44),(R Z5529 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3120 u108 108),Z6498,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z696,Z4182,Z7347,Z696⟩,⟨Z1412,(R Z4990 u76 76),Z1412,Z1412⟩,⟨(R Z2344 u111 111),Z5740,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3268 63),Z6766,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z6991,(R u65 Z71 65)⟩,⟨Z935,Z4552,(R (R Z7565 u88 88) u116 116),Z935⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6071,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7120,(R u15 Z320 15)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4773,Z7708,(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2007,(R Z5419 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2956 113),Z6290,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4046,Z7231,(R (R Z506 u76 76) u90 90)⟩,⟨Z1299,Z4897,Z1299,Z1299⟩,⟨Z2154,(R Z5569 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z6555,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z716,Z4322,Z7412,Z716⟩,⟨Z1468,(R Z5034 u76 76),Z1468,Z1468⟩,⟨Z2380,Z5826,Z2380,Z2380⟩,⟨Z3320,Z6822,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7039 u88 88),(R u65 Z130 65)⟩,⟨Z970,Z4664,Z7597,Z970⟩,⟨(R u100 Z1797 100),Z5209,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6130,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z367,Z3843,Z7151,Z367⟩,⟨Z1171,Z4812,Z7758,Z1171⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5447,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3005,(R Z6362 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z568,(R Z4078 u76 76),Z7257,Z568⟩,⟨Z1362,(R Z4926 u76 76),Z1362,Z1362⟩,⟨Z2187,Z5630,Z2187,Z2187⟩,⟨Z3215,Z6626,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),(R Z4374 u90 90),(R Z7491 u88 88),(R u15 Z741 15)⟩,⟨Z1503,Z5065,Z1503,Z1503⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5860,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3394,(R Z6898 u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z6950 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4452,(R Z7516 u88 88),(R u79 Z787 79)⟩,⟨(R u86 Z1546 86),(R Z5108 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2533 113),Z5990,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3684,(R Z7082 u88 88),(R u1 Z211 1)⟩,⟨Z990,(R Z4736 u76 76),Z7648,Z990⟩,⟨Z1911,Z5245,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6190,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3886,Z7191,(R Z405 u88 88)⟩,⟨Z1236,Z4844,Z1236,Z1236⟩,⟨Z2116,Z5506,Z2116,Z2116⟩,⟨(R u127 Z3063 127),Z6447,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4140,(R Z7312 u88 88),Z669⟩,⟨Z1400,(R (R Z4972 u76 76) u90 90),Z1400,Z1400⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z6730,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z6974,(R u1 Z42 1)⟩,⟨(R Z886 u22 22),Z4522,(R Z7540 u88 88),(R Z886 u22 22)⟩,⟨Z1630,Z5137,Z1630,Z1630⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6042,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3726,(R Z7104 u116 116),(R Z268 u22 22)⟩,⟨(R u86 Z1051 86),Z4756,(R Z7686 u116 116),(R u86 Z1051 86)⟩,⟨(R u38 Z1942 38),Z5292,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6234,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z455,Z4018,Z7217,Z455⟩,⟨(R Z1286 u90 90),Z4882,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2141,(R Z5535 u90 90),Z2141,Z2141⟩,⟨Z3124,Z6518,Z3124,Z3124⟩⟩,⟨⟨Z704,Z4194,Z7356,Z704⟩,⟨Z1427,(R Z5000 u76 76),Z1427,Z1427⟩,⟨(R u38 Z2353 38),Z5745,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3291 127),(R Z6793 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z6998 u116 116),(R u1 Z92 1)⟩,⟨Z941,Z4628,Z7571,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5175,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2660,(R Z6090 u116 116),Z2660,Z2660⟩⟩,⟨⟨(R u79 Z335 79),Z3795,Z7127,(R u79 Z335 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4779,Z7717,(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2016,(R Z5426 u90 90),Z2016,Z2016⟩,⟨Z2971,Z6306,Z2971,Z2971⟩⟩,⟨⟨(R Z510 u90 90),(R Z4054 u76 76),Z7238,(R Z510 u90 90)⟩,⟨Z1303,(R Z4904 u76 76),Z1303,Z1303⟩,⟨Z2169,(R Z5575 u90 90),Z2169,Z2169⟩,⟨Z3187,Z6567,Z3187,Z3187⟩⟩,⟨⟨Z720,Z4344,Z7425,Z720⟩,⟨Z1478,(R Z5040 u76 76),Z1478,Z1478⟩,⟨(R u112 Z2390 112),Z5831,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,Z6832,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z152,Z3637,Z7043,Z152⟩,⟨Z974,Z4682,Z7611,Z974⟩,⟨Z1808,Z5215,Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6138,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z375,Z3861,Z7162,Z375⟩,⟨(R Z1179 u88 88),(R Z4818 u90 90),Z7775,(R Z1179 u88 88)⟩,⟨(R u112 Z2065 112),Z5457,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3014 u90 90),(R Z6379 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4094 u76 76),Z7268,(R u44 Z583 44)⟩,⟨Z1369,(R Z4935 u76 76),Z1369,Z1369⟩,⟨(R u44 Z2193 44),Z5644,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u118 Z3221 118),(R Z6662 u116 116),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4394 u90 90),(R Z7495 u88 88),(R u79 Z745 79)⟩,⟨Z1510,Z5071,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z5887,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6904,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R Z6955 u88 88),(R u65 Z29 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4464,(R Z7522 u88 88),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5113 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6006,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3690,(R Z7086 u88 88),(R u65 Z226 65)⟩,⟨Z1010,(R Z4740 u76 76),Z7660,Z1010⟩,⟨(R Z1920 u102 102),Z5261,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z6199,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u76 76),(R Z7203 u88 88),(R u1 Z414 1)⟩,⟨Z1247,Z4851,Z1247,Z1247⟩,⟨Z2125,(R Z5510 u90 90),Z2125,Z2125⟩,⟨(R u44 Z3085 44),Z6455,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z688,Z4158,Z7321,Z688⟩,⟨Z1404,(R (R Z4977 u76 76) u90 90),Z1404,Z1404⟩,⟨Z2319,Z5730,Z2319,Z2319⟩,⟨(R u127 Z3256 127),Z6747,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R Z6979 u116 116),(R u65 Z62 65)⟩,⟨(R u86 Z902 86),Z4534,(R Z7546 u88 88),(R u86 Z902 86)⟩,⟨(R Z1653 u88 88),Z5143,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6054,Z2594,Z2594⟩⟩,⟨⟨(R u86 Z287 86),Z3733,Z7110,(R u86 Z287 86)⟩,⟨(R u86 Z1058 86),Z4762,(R Z7694 u116 116),(R u86 Z1058 86)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5298,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u49 Z2932 49),Z6250,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z475,Z4026,Z7221,Z475⟩,⟨Z1291,Z4887,Z1291,Z1291⟩,⟨Z2146,(R Z5540 u90 90),Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z6531,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,Z4232,(R Z7380 u116 116),Z708⟩,⟨(R Z1442 u90 90),(R Z5006 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2358,Z5752,Z2358,Z2358⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6799 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7010,(R u65 Z115 65)⟩,⟨Z951,Z4642,Z7578,Z951⟩,⟨(R Z1736 u36 36),Z5180,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2670 u36 36),Z6102,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,Z7133,(R u79 Z344 79)⟩,⟨Z1132,(R Z4799 u90 90),Z7733,Z1132⟩,⟨(R Z2028 u111 111),Z5431,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2984,Z6318,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4068 u76 76) u90 90),(R Z7245 u116 116),(R u15 Z519 15)⟩,⟨Z1307,(R Z4913 u76 76),Z1307,Z1307⟩,⟨Z2179,(R Z5584 u90 90),Z2179,Z2179⟩,⟨Z3200,Z6578,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4352,Z7437,(R u15 Z726 15)⟩,⟨Z1493,(R Z5049 u76 76),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5838,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R Z6887 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3644,Z7047,(R Z165 u36 36)⟩,⟨Z978,Z4690,(R Z7631 u116 116),Z978⟩,⟨(R u100 Z1851 100),Z5221,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6147,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z380,Z3874,(R Z7174 u88 88),Z380⟩,⟨Z1188,(R Z4823 u90 90),Z7807,Z1188⟩,⟨(R u112 Z2076 112),Z5462,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z6399 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R Z4100 u76 76),Z7277,(R u15 Z621 15)⟩,⟨Z1382,(R Z4954 u76 76),Z1382,Z1382⟩,⟨(R (R Z2236 u108 108) u111 111),Z5655,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3232 63),(R Z6690 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4404 u90 90),(R Z7502 u88 88),(R u79 Z751 79)⟩,⟨Z1519,Z5090,Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z5954,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z6908,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z6916,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4416 u90 90),(R Z7508 u88 88),(R u15 Z759 15)⟩,⟨Z1530,Z5099,Z1530,Z1530⟩,⟨(R u113 Z2526 113),Z5963,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3671,Z7055,(R u100 Z180 100)⟩,⟨Z983,Z4708,Z7639,Z983⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5228 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),Z6167,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z394,Z3879,Z7180,Z394⟩,⟨Z1199,Z4833,Z1199,Z1199⟩,⟨Z2105,Z5486,Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z6414,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4116 u76 76),Z7289,(R u79 Z647 79)⟩,⟨Z1393,(R Z4963 u76 76),Z1393,Z1393⟩,⟨(R u44 Z2245 44),Z5690,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3238 63),(R Z6707 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z6961,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4486,(R (R Z7528 u88 88) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5124,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6026,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R Z7094 u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z4748 u76 76),Z7667,(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1928 38),Z5267,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2877,Z6211,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),(R Z3994 u90 90),(R Z7208 u88 88),(R u65 Z440 65)⟩,⟨Z1273,Z4857,Z1273,Z1273⟩,⟨Z2134,(R Z5520 u90 90),Z2134,Z2134⟩,⟨Z3110,Z6490,Z3110,Z3110⟩⟩,⟨⟨Z693,Z4172,Z7343,Z693⟩,⟨Z1409,(R Z4986 u76 76),Z1409,Z1409⟩,⟨Z2330,Z5736,Z2330,Z2330⟩,⟨Z3264,(R Z6761 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,Z6985,(R u65 Z68 65)⟩,⟨Z925,Z4546,(R Z7556 u88 88),Z925⟩,⟨Z1659,Z5166,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,Z7117,(R u15 Z309 15)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z4769,Z7704,(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2002,Z5311,Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6270,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z485,Z4040,Z7228,Z485⟩,⟨Z1296,Z4893,Z1296,Z1296⟩,⟨(R u44 Z2151 44),(R Z5564 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3154 127),Z6546,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z713,(R Z4316 u90 90),(R Z7400 u88 88),Z713⟩,⟨Z1447,(R Z5029 u76 76),Z1447,Z1447⟩,⟨(R u112 Z2375 112),Z5822,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,Z6807,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7033,(R u65 Z127 65)⟩,⟨Z966,Z4652,Z7588,Z966⟩,⟨(R Z1788 u36 36),Z5191,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z6118,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z359,Z3831,Z7146,Z359⟩,⟨Z1154,Z4807,Z7753,Z1154⟩,⟨Z2040,Z5441,Z2040,Z2040⟩,⟨Z2997,(R Z6354 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),(R Z4075 u76 76),Z7253,(R u79 Z556 79)⟩,⟨Z1355,(R Z4922 u76 76),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z5605,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u118 Z3211 118),Z6598,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4366,Z7452,(R u15 Z735 15)⟩,⟨Z1499,Z5058,Z1499,Z1499⟩,⟨(R u112 Z2500 112),Z5854,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z6947 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4428,(R Z7513 u88 88),(R u15 Z764 15)⟩,⟨(R u86 Z1540 86),(R Z5103 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2530 113),Z5978,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3679,Z7071,Z194⟩,⟨Z987,Z4732,Z7644,Z987⟩,⟨(R u38 Z1874 38),(R Z5233 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),(R Z6179 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3883,(R Z7185 u116 116),(R Z402 u88 88)⟩,⟨(R Z1203 u22 22),Z4838,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2112,Z5496,Z2112,Z2112⟩,⟨(R u127 Z3057 127),Z6434,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4130,(R Z7308 u88 88),(R u79 Z658 79)⟩,⟨Z1397,(R (R Z4967 u76 76) u90 90),Z1397,Z1397⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z5700,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u63 Z3247 63),Z6719,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,Z6971,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4508,(R Z7535 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1627,Z5131,Z1627,Z1627⟩,⟨(R u49 Z2551 49),Z6034,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3719,Z7098,(R u38 Z251 38)⟩,⟨(R Z1045 u22 22),Z4753,Z7677,(R Z1045 u22 22)⟩,⟨(R u38 Z1935 38),Z5289,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2883 u54 54),(R Z6223 u116 116),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,(R Z7214 u88 88),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),Z4878,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2138 44),(R Z5530 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6503,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z697,Z4184,Z7349,Z697⟩,⟨Z1413,(R Z4995 u76 76),Z1413,Z1413⟩,⟨(R Z2345 u111 111),Z5741,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3269 63),Z6767,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z6992,Z87⟩,⟨Z938,Z4622,Z7567,Z938⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5171,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6078,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7121,(R u79 Z328 79)⟩,⟨(R u86 Z1119 86),Z4776,(R Z7709 u116 116),(R u86 Z1119 86)⟩,⟨Z2009,(R Z5420 u90 90),Z2009,Z2009⟩,⟨(R u113 Z2958 113),Z6291,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4048,Z7234,(R Z507 u76 76)⟩,⟨Z1300,Z4901,Z1300,Z1300⟩,⟨Z2156,(R Z5570 u90 90),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R Z6558 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,Z4326,Z7422,Z717⟩,⟨Z1469,(R Z5035 u76 76),Z1469,Z1469⟩,⟨Z2381,Z5827,Z2381,Z2381⟩,⟨Z3323,(R Z6826 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7040,Z139⟩,⟨Z971,Z4668,Z7604,Z971⟩,⟨(R u100 Z1798 100),Z5210,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6131,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z369,Z3847,Z7157,Z369⟩,⟨Z1174,(R Z4813 u90 90),(R Z7763 u116 116),Z1174⟩,⟨(R u100 Z2062 100),Z5449,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3008,(R Z6363 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z576,(R Z4080 u76 76),Z7264,Z576⟩,⟨Z1363,(R Z4929 u76 76),Z1363,Z1363⟩,⟨(R Z2188 u108 108),Z5631,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u118 Z3217 118),Z6627,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4378 u90 90),(R Z7492 u88 88),(R u79 Z742 79)⟩,⟨Z1504,Z5066,Z1504,Z1504⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5861,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3395,Z6900,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z6951 u88 88),(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4458,(R Z7518 u88 88),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1549 u90 90),(R Z5109 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),Z5991,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R Z7083 u88 88),(R u1 Z213 1)⟩,⟨Z998,(R (R Z4737 u76 76) u90 90),(R Z7649 u116 116),Z998⟩,⟨Z1917,Z5255,Z1917,Z1917⟩,⟨(R u127 Z2846 127),Z6194,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3915,(R Z7199 u116 116),Z406⟩,⟨Z1238,Z4846,Z1238,Z1238⟩,⟨Z2119,Z5507,Z2119,Z2119⟩,⟨Z3068,Z6450,Z3068,Z3068⟩⟩,⟨⟨Z671,Z4142,(R Z7313 u88 88),Z671⟩,⟨Z1401,(R (R Z4973 u76 76) u90 90),Z1401,Z1401⟩,⟨Z2300,Z5726,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z6731,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z6975,(R u1 Z43 1)⟩,⟨(R Z887 u22 22),Z4524,(R Z7542 u88 88),(R Z887 u22 22)⟩,⟨Z1631,Z5140,Z1631,Z1631⟩,⟨(R u113 Z2575 113),(R Z6046 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3727,Z7106,(R u86 Z276 86)⟩,⟨(R u86 Z1052 86),Z4757,Z7688,(R u86 Z1052 86)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5295,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2912,(R Z6238 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z459,Z4020,Z7218,Z459⟩,⟨Z1287,Z4883,Z1287,Z1287⟩,⟨Z2143,(R Z5536 u90 90),Z2143,Z2143⟩,⟨(R u63 Z3125 63),Z6519,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z705,Z4202,(R Z7359 u116 116),Z705⟩,⟨Z1429,(R Z5001 u76 76),Z1429,Z1429⟩,⟨Z2355,Z5746,Z2355,Z2355⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6794 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7000,(R u1 Z100 1)⟩,⟨Z948,Z4630,Z7574,Z948⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5176,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R Z6091 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z340 79),Z3797,Z7128,(R u79 Z340 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4781,Z7719,(R (R u86 Z1123 86) u88 88)⟩,⟨(R Z2024 u111 111),(R Z5428 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2977,Z6310,Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4061 u76 76),Z7240,(R (R Z511 u76 76) u90 90)⟩,⟨Z1304,(R Z4906 u76 76),Z1304,Z1304⟩,⟨Z2170,(R Z5578 u90 90),Z2170,Z2170⟩,⟨Z3196,Z6570,Z3196,Z3196⟩⟩,⟨⟨Z721,Z4346,Z7427,Z721⟩,⟨Z1479,(R Z5041 u76 76),Z1479,Z1479⟩,⟨Z2393,Z5835,Z2393,Z2393⟩,⟨Z3327,Z6847,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z7044,Z158⟩,⟨Z975,Z4684,Z7617,Z975⟩,⟨Z1817,Z5216,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6139,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z377,Z3866,Z7169,Z377⟩,⟨(R Z1180 u88 88),(R Z4819 u90 90),Z7797,(R Z1180 u88 88)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5458,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R Z3015 u90 90),(R Z6387 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4096 u76 76),(R Z7269 u116 116),(R u44 Z585 44)⟩,⟨Z1371,(R Z4936 u76 76),Z1371,Z1371⟩,⟨Z2215,Z5646,Z2215,Z2215⟩,⟨Z3222,(R Z6663 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z747 79),(R Z4396 u90 90),(R (R Z7498 u88 88) u116 116),(R u79 Z747 79)⟩,⟨Z1512,Z5072,Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z5915,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,Z6905,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3493,(R (R Z6956 u88 88) u116 116),(R u65 Z30 65)⟩,⟨Z811,Z4468,(R Z7523 u88 88),Z811⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5114 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6007,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,(R Z7087 u88 88),(R u65 Z227 65)⟩,⟨(R Z1017 u88 88),(R Z4743 u76 76),Z7661,(R Z1017 u88 88)⟩,⟨(R Z1922 u102 102),Z5262,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z6202,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R Z7204 u88 88),(R u1 Z415 1)⟩,⟨Z1248,Z4852,Z1248,Z1248⟩,⟨Z2128,(R Z5514 u90 90),Z2128,Z2128⟩,⟨Z3086,Z6458,Z3086,Z3086⟩⟩,⟨⟨Z689,Z4160,(R Z7329 u116 116),Z689⟩,⟨Z1405,(R (R Z4978 u76 76) u90 90),Z1405,Z1405⟩,⟨Z2326,Z5731,Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z6748,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,Z6981,(R u65 Z63 65)⟩,⟨(R u86 Z903 86),Z4536,(R Z7548 u88 88),(R u86 Z903 86)⟩,⟨(R Z1654 u88 88),Z5145,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2597 49),Z6058,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3735,Z7111,(R u86 Z290 86)⟩,⟨Z1063,Z4763,Z7696,Z1063⟩,⟨Z1977,Z5300,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6254,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z478,Z4028,Z7223,Z478⟩,⟨Z1292,Z4888,Z1292,Z1292⟩,⟨(R u44 Z2147 44),(R Z5541 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),Z6534,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z709,Z4242,(R Z7385 u116 116),Z709⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5007 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2365 38),Z5817,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3297 127),(R Z6802 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,Z7012,(R u65 Z116 65)⟩,⟨Z952,Z4644,Z7580,Z952⟩,⟨(R u100 Z1753 100),Z5181,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2671 u36 36),Z6103,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R Z7134 u116 116),(R u79 Z346 79)⟩,⟨Z1135,Z4800,Z7740,Z1135⟩,⟨(R Z2029 u111 111),Z5432,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2986,Z6326,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R Z4069 u76 76),Z7247,(R u15 Z531 15)⟩,⟨Z1308,(R Z4914 u76 76),Z1308,Z1308⟩,⟨Z2180,(R Z5585 u90 90),Z2180,Z2180⟩,⟨(R Z3201 u54 54),Z6579,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),Z4358,Z7440,(R u15 Z730 15)⟩,⟨Z1494,(R Z5050 u76 76),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5840,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3645,Z7049,Z173⟩,⟨Z979,Z4692,Z7633,Z979⟩,⟨(R u100 Z1857 100),(R Z5222 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6155,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z383,Z3875,Z7175,Z383⟩,⟨Z1189,(R Z4824 u90 90),(R Z7831 u116 116),Z1189⟩,⟨Z2083,Z5463,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6402,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4104 u76 76),Z7279,(R u15 Z622 15)⟩,⟨Z1388,(R Z4955 u76 76),Z1388,Z1388⟩,⟨(R (R Z2237 u108 108) u111 111),Z5656,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3233 63),(R Z6691 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4410 u90 90),(R Z7503 u88 88),(R u79 Z752 79)⟩,⟨(R Z1525 u22 22),Z5091,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2517 49),Z5955,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3434,Z6909,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35328 ok35328)
