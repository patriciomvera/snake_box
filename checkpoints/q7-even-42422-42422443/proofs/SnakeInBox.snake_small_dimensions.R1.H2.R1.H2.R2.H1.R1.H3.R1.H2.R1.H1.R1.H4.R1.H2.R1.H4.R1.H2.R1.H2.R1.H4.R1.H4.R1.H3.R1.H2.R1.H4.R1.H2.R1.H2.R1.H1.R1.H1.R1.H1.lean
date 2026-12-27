import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023663) (lf 108861583835156) (lf 57349)) (node (lf 1564815) (lf 878304192388087836) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 963883575726948376) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 1080987063388209216) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3522845) (lf 107764756545596) (lf 900799099506311300)) (node (lf 11068532865973856059404) (lf 98966985769012) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12322920488879339946054) (lf 1008916278163537948) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449960527) (lf 1099000913752653832) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 3227987) (lf 7969876248729490063420) (lf 1812111379)) (node (lf 1499191) (lf 1117005970372755534) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 1117010363385823272) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 15839256684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107144219) (lf 3383707) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 85764591550488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304989) (lf 9297996781644673400884) (lf 15101304989) (lf 15101304989)) (node (lf 16980599027) (lf 76974940848136) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1204359) (lf 8657969217) (lf 8707836061681529323540) (lf 1204359)) (node (lf 123156108116112) (lf 10939105320) (lf 123156108116112) (lf 123156108116112)) (node (lf 128106595147973) (lf 85764860084252) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 1080983770759037018) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3359023) (lf 115462009143366) (lf 13624500363)) (node (lf 16107552912) (lf 1116999922186387510) (lf 16107552912) (lf 16107552912)) (node (lf 1974473) (lf 98959536521256) (lf 1974473) (lf 1974473)) (node (lf 13577380161132323242088) (lf 1044912086343999500) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1080987068958376032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1008905279020367916) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 1004421476105519154) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 109962102702096) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 119852807553048) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 8265105214304626065460) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 111059801817096) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 101166478721066) (lf 9463472261)) (node (lf 127005338427527) (lf 138549404860456) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 927827290380140572) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 8265123247394833252438) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3154255887) (lf 3391803) (lf 127558113624156) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 13423108160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134419) (lf 1135006070465789992) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1044916484390510612) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 3260777) (lf 12147925125) (lf 12147925125)) (node (lf 66524279119913) (lf 702640709660016656) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 113254932676652) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 1004421477313478724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638229) (lf 107214463729688) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150149788) (lf 98960341893144) (lf 138551150149788) (lf 138551150149788)) (node (lf 1892581) (lf 9150548930943806783542) (lf 1892581) (lf 1892581)) (node (lf 141304224522429) (lf 6936642381429482881036) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 115460666966066) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 123156241842220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1941707) (lf 900822190524940316) (lf 1941707) (lf 1941707)) (node (lf 9224444023324234301610) (lf 9298276037806919712880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 3342661) (lf 8707691962986127622194) (lf 1187857)) (node (lf 103916265447603) (lf 117661167280214) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836757) (lf 123151745286184) (lf 14832836757) (lf 14832836757)) (node (lf 9224480056519836713138) (lf 13154115652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346057) (lf 3342709) (lf 48929945346057) (lf 48929945346057)) (node (lf 67623924949035) (lf 109960826978320) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1135026961187029036) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641107641) (lf 1062960569982378058) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 221207) (lf 131952334995480) (lf 221207) (lf 221207)) (node (lf 614467) (lf 1008908577555300376) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 9298167921729048674362) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 6789149493632830849036) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 548869) (lf 1958079) (lf 120956211920916) (lf 548869)) (node (lf 2214830097) (lf 927831143905607708) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 981902372551442456) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1135039055815114816) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3490079) (lf 118759872987196) (lf 1138699)) (node (lf 61026049777679) (lf 927848737702264884) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 9298086840443081441308) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 14966423564) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570256915) (lf 3359063) (lf 7748542341442337062972) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 1008923977362178134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 1117012562409111592) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 16376389748) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107389979) (lf 107212852977692) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 963856087935844376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810589) (lf 1080962874132135988) (lf 1810589) (lf 1810589)) (node (lf 16846315739) (lf 8117197971152999383048) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 101166210285606) (lf 1335435)) (node (lf 1368227) (lf 100066497314856) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 927827290380107804) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803303) (lf 1135030264822464608) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3162419) (lf 115462277578826) (lf 24740957921293)) (node (lf 32439284441139) (lf 109963646361658) (lf 32439284441139) (lf 32439284441139)) (node (lf 1974417) (lf 13422133288) (lf 1974417) (lf 1974417)) (node (lf 1657395039200706664) (lf 14966489108) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 29139004497941) (lf 3473761) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 1117024662070427760) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769369) (lf 109963377033260) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 1004418177973239864) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 963877532305375248) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 138546786926616) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095537184) (lf 963870381587300406) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672121417788) (lf 129751499767816) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3260681) (lf 111062083518506) (lf 13221666949)) (node (lf 1035923583015338118) (lf 100066497314860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607051) (lf 1080949679992438812) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960523) (lf 8855446079352376918102) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154239495) (lf 3375425) (lf 134155988795496) (lf 3154239495)) (node (lf 64325255864371) (lf 117658683621440) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832836819) (lf 1008906378532012072) (lf 14832836819) (lf 14832836819)) (node (lf 7986896947) (lf 12819152934) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691192343) (lf 3260781) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 79169132494864) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 138546787123244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 1099000917779185732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572181645) (lf 107214866432024) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 1008905279020367896) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1080966172667019322) (lf 1876131) (lf 1876131)) (node (lf 139104127525053) (lf 97865930522636) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 129754318340146) (lf 13356032135)) (node (lf 129204361715851) (lf 136350381572140) (lf 129204361715851) (lf 129204361715851)) (node (lf 1941701) (lf 9150422815860589019164) (lf 1941701) (lf 1941701)) (node (lf 13429734148749317144620) (lf 666607518017028104) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1224996691971768328) (lf 3260743) (lf 9002920936257845018680) (lf 1224996691971768328)) (node (lf 134702859460787) (lf 123158725681248) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443482309) (lf 113263120072744) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867061) (lf 14966898758) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48929945329673) (lf 3449251) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648923) (lf 981894679593959440) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287716380) (lf 1117024657037197356) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136904835801273) (lf 1062964968028889170) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778255) (lf 138551552344088) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 119852807749656) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 123158724870208) (lf 7852630117) (lf 7852630117)) (node (lf 909407) (lf 7453331359479384997900) (lf 909407) (lf 909407))))) (node (node (node (node (lf 286739) (lf 8658067577) (lf 6789149498030877360148) (lf 286739)) (node (lf 4362346521) (lf 981891931620196380) (lf 4362346521) (lf 4362346521)) (node (lf 118210990497927) (lf 1135024762163740696) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1117005970708299854) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3326247) (lf 134153036005436) (lf 5033517067)) (node (lf 11745452175) (lf 1080971125033140276) (lf 11745452175) (lf 11745452175)) (node (lf 1843407) (lf 8265123215508996046876) (lf 1843407) (lf 1843407)) (node (lf 16040943791) (lf 1004403881369075724) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 3211609) (lf 9002956967253887303740) (lf 10403094675)) (node (lf 101717107859607) (lf 1117010368419266646) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1135030259721961512) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 909818390569893926) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698127515) (lf 107212047581200) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 1134992876326060056) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 963880283500363828) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 8117233999950018412552) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 111061815083046) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 13423108136) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 1080949679992406044) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 8043744299713359953998) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720907) (lf 3391797) (lf 129755928952906) (lf 86321394720907)) (node (lf 102816619602099) (lf 981886984287633466) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 123151745122344) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 1004403881905946644) (lf 1974511) (lf 1974511))) (node (node (lf 10182836931262867980292) (lf 3162467) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 79167521751056) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956297240) (lf 102258876825644) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 66528440393833) (lf 1099000916973879352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280084) (lf 1116999919636250640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 13422133272) (lf 139100906021045) (lf 139100906021045)) (node (lf 9445746397716005191840) (lf 1116992771199598646) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245757) (lf 7231952413996934955016) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 127554758180906) (lf 2617319431)) (node (lf 57728185999399) (lf 13423108140) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519691862294538) (lf 810733699129049116) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 9298276023513268551766) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 3506497) (lf 8117396146029278461990) (lf 9731956871)) (node (lf 33538930286613) (lf 131952334995520) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787653) (lf 102258876825640) (lf 14832787653) (lf 14832787653)) (node (lf 16846332147) (lf 12819251250) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3457393) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 1008885487810969616) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675210) (lf 123158724870188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 1044943972181205062) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414157133615939732) (lf 13423108120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806208975238779568160) (lf 100059853537304) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 981894682412531770) (lf 1892515) (lf 1892515)) (node (lf 9445872513899808129212) (lf 108861046964236) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 22541666164741) (lf 3375385) (lf 108863999754296) (lf 22541666164741)) (node (lf 1053944578863022218) (lf 878300895061114926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1941645) (lf 981870486714056732) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 14966390792) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940489) (lf 3244363) (lf 8560262128882793775160) (lf 9731940489)) (node (lf 134702591025301) (lf 136352865214584) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854691524) (lf 131954818023464) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13724936101522781798452) (lf 14966997074) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 8265069165716397735952) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810651) (lf 8265105211006091182126) (lf 1810651) (lf 1810651)) (node (lf 9187586568371679461560) (lf 1004423677678944344) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319055) (lf 89620667007004) (lf 1319055) (lf 1319055)) (node (lf 178125514752004) (lf 138546787123224) (lf 178125514752004) (lf 178125514752004)) (node (lf 16443580645) (lf 963883575726948416) (lf 16443580645) (lf 16443580645)) (node (lf 2105591) (lf 9002857861673805905932) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204357) (lf 8658034801) (lf 6936804515414115024916) (lf 1204357)) (node (lf 6510092321) (lf 1116999920441557020) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 1080987063388209176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 1080981571735781462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3326251) (lf 127556503011396) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 109964250497078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174932169) (lf 9150593952646429409308) (lf 16174932169) (lf 16174932169)) (node (lf 8855513644349823500462) (lf 945832893937762316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3490139) (lf 8707854103567829532742) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1117012562409111587) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 109962840096812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 1004403883919212594) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 878300893047848976) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 4295295000) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1117002670831239220) (lf 1843423) (lf 1843423)) (node (lf 70926889558109) (lf 97865662087176) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 127554489745446) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 123156241842216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270217) (lf 819740897712635932) (lf 14564270217) (lf 14564270217)) (node (lf 1117024664621465828) (lf 8855419053356566134862) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537279629) (lf 3424567) (lf 120960775323736) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 1116994973108994106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512451469747699730) (lf 819754091852234792) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952553) (lf 1004411578487455764) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147925139) (lf 3309923) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 963849490866044944) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 1080966172666970156) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077785) (lf 909834883244310596) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186389) (lf 13086556184) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198964) (lf 136347495268376) (lf 138551150198964) (lf 138551150198964)) (node (lf 876647) (lf 1117002670965456950) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 8117414143935113560072) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 103366038880306) (lf 9597689991)) (node (lf 1333122668064743432) (lf 117658683621420) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 14698504331) (lf 9297969746852769595420) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 9298276025712291807322) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3195205) (lf 8117414162626811232298) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 138549404860480) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14161584277) (lf 1135009369000722472) (lf 14161584277) (lf 14161584277)) (node (lf 16577880243) (lf 12348809272) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 3178869) (lf 14429642887) (lf 14429642887)) (node (lf 16644513972) (lf 1116971880478507024) (lf 16644513972) (lf 16644513972)) (node (lf 9224371956382669815962) (lf 1008919572671741996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283609) (lf 972888576562495562) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270363) (lf 117660831105048) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 1080963973643681816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 8265105217603160948794) (lf 1990851) (lf 1990851)) (node (lf 1056879) (lf 120955675049996) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9740061023700435124228) (lf 3375389) (lf 120958627840056) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 1008913530592428078) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1134992876326354972) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 909801897895477256) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187981) (lf 3457359) (lf 9003056044246666379320) (lf 1187981)) (node (lf 9002857885867424759956) (lf 1008919577168183374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269451923604) (lf 1008919572671741992) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905641320629) (lf 14967079004) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107210760) (lf 3473789) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 8855446040869469945872) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 8855256909476329340980) (lf 14832853149) (lf 14832853149)) (node (lf 8389615707) (lf 1044956066809110620) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 878300893853155356) (lf 1564827) (lf 1564827)) (node (lf 1646789) (lf 123158724870168) (lf 1646789) (lf 1646789)) (node (lf 1099008067021611204) (lf 1080981565829988416) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056439) (lf 97866467393556) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 90117) (lf 2023647) (lf 111060607123476) (lf 90117)) (node (lf 1826959) (lf 89620667170844) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 981897974504865816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 1117015860944044096) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3359007) (lf 108864268189756) (lf 109960357789828)) (node (lf 1433647) (lf 107214463828020) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 1080973872201596956) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960495) (lf 666609717040283660) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 3277139) (lf 7453376421863937851452) (lf 3422724115)) (node (lf 31339772796967) (lf 1135020368882270286) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 1135024762163740712) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 15838576735) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959644179) (lf 3441023) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 85764859985944) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 109963242897460) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 6124949611188743929864) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335431) (lf 8657838145) (lf 8707854076080038838292) (lf 1335431)) (node (lf 319523) (lf 4496654376) (lf 319523) (lf 319523)) (node (lf 14564270279) (lf 837755296490520604) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605860044900) (lf 1135026966287581274) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 118760544075846) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 1135007172595253302) (lf 16107552912) (lf 16107552912)) (node (lf 1646737) (lf 100059182366760) (lf 1646737) (lf 1646737)) (node (lf 1657386792662171752) (lf 1062926485121916940) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944596496403) (lf 3375457) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 1117015863829921888) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1080962874132037676) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 1099000916571226162) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521677) (lf 109964250185744) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 123151745089560) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555800609) (lf 9298122882434240004148) (lf 53332555800609) (lf 53332555800609)) (node (lf 68726792364093) (lf 118756383326216) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 103365502009386) (lf 10000343173)) (node (lf 127005875298439) (lf 138551552344104) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829979639883) (lf 963856087935975452) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 8855419057754612645974) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3473723) (lf 129757136912476) (lf 5301739535)) (node (lf 1482805) (lf 13423370304) (lf 1482805) (lf 1482805)) (node (lf 16309248211) (lf 100059853537320) (lf 16309248211) (lf 16309248211)) (node (lf 7852679251) (lf 1062930883168428052) (lf 7852679251) (lf 7852679251))) (node (node (lf 810733704834072708) (lf 3309929) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 702640711002193936) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 123151745286188) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 990899676537126980) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506840682645) (lf 100066497314840) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 109963242799128) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 109963645550650) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 8707529812508821061644) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 118759201898546) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 123158389325868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663117) (lf 7600896313666168111132) (lf 1663117) (lf 1663117)) (node (lf 1941613) (lf 1826879) (lf 1941613) (lf 1941613))) (node (node (lf 18143082815497) (lf 3162439) (lf 9002839868166017318962) (lf 18143082815497)) (node (lf 101716973740181) (lf 117661167542358) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449541) (lf 131948912050216) (lf 16443449541) (lf 16443449541)) (node (lf 2007157) (lf 14966882372) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 963849490866372624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1080987063388209196) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185305) (lf 1099000918181838922) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 221199) (lf 131954482479128) (lf 221199) (lf 221199)) (node (lf 680003) (lf 1116994970222805016) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 113263120072768) (lf 7315726437) (lf 7315726437)) (node (lf 1007679) (lf 6936777489418304241676) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 90119) (lf 1827007) (lf 127553281785876) (lf 90119)) (node (lf 4362346525) (lf 927848736091652124) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1008923970718318616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 963883583377424462) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3522847) (lf 120958896275516) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 963877534721294388) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 8265105201110486532124) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 765688908842614796) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3424599) (lf 8707773033276978577468) (lf 5570453523)) (node (lf 101717107957927) (lf 1080981569252753494) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1135026961187029032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 1004400584578973734) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361555) (lf 107214463729699) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 981870486713761816) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 1116991671687970868) (lf 16980353181) (lf 16980353181)) (node (lf 16846315707) (lf 81372987424776) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 17249018097) (lf 103365233573926) (lf 1597579)) (node (lf 1400995) (lf 102265520603176) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 963856087935942684) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 1117024662405972080) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887580933094851559428) (lf 3309875) (lf 118760812511306) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 109964250529850) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101141137) (lf 113254932512808) (lf 15101141137) (lf 15101141137)) (node (lf 132507192107241) (lf 747678908379611156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182728842672787832836) (lf 3490145) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 1135039058432458864) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956297302) (lf 1008906378532012076) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 972882535221231672) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 1008895936393117712) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 98959536521240) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 981884780365217846) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 134149546344456) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 882786900221427845) (lf 3293449) (lf 115460130095146) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 107214597963820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519692063694914) (lf 1116978477548273692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 9150593984532266614870) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 3408193) (lf 134156257230956) (lf 5301723143)) (node (lf 33538661834773) (lf 119859854393408) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564352197) (lf 1080963973643681832) (lf 14564352197) (lf 14564352197)) (node (lf 8255332403) (lf 14966636582) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838675991) (lf 3285391) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 109960826781712) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357895706) (lf 113263120072748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 909835982755938374) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730837) (lf 10939269144) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 1080962874132037656) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1116994970222854202) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 101164465455116) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 134152364916786) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 136352529055788) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1613965) (lf 9297996768450533867548) (lf 1613965) (lf 1613965)) (node (lf 13429788191944845590572) (lf 1004384089891045384) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956877) (lf 3293511) (lf 8117513249515194957880) (lf 9731956877)) (node (lf 134702322573461) (lf 131954818441328) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832672917) (lf 117661166649384) (lf 14832672917) (lf 14832672917)) (node (lf 13724936103172250681444) (lf 13556768842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48932092846101) (lf 3506553) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393267) (lf 1008916277358231568) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305051) (lf 1135039055815114796) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302812360920) (lf 1098993765584617535) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614215221262) (lf 89620666974236) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 123151745286168) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 131954818023488) (lf 7315693637) (lf 7315693637)) (node (lf 909375) (lf 7748479264659274694668) (lf 909375) (lf 909375))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067569) (lf 6789203541226405904404) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1008895937198424092) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044231) (lf 1008926169741606936) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 1135020369217814606) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3424553) (lf 108864805060676) (lf 9597722763)) (node (lf 16040452267) (lf 1135014320561684532) (lf 16040452267) (lf 16040452267)) (node (lf 1974479) (lf 9150566931048665137180) (lf 1974479) (lf 1974479)) (node (lf 16040911055) (lf 846753702135431180) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3277145) (lf 8560262131081817030716) (lf 12013707411)) (node (lf 135802102669479) (lf 1135024766928781398) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1117024657037197352) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513076) (lf 1004421475300212774) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550627475) (lf 734172510832263184) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 2953117720) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 981894682009878580) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 8707529810309797806088) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1089541) (lf 3187075) (lf 115459861659686) (lf 1089541)) (node (lf 30239321546759) (lf 13423370280) (lf 30239321546759) (lf 30239321546759)) (node (lf 13490495625) (lf 1134992876326158364) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 8265105228598277226574) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940491) (lf 3424565) (lf 118761349382226) (lf 9731940491)) (node (lf 100617462112403) (lf 1008908582051905594) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033618214931) (lf 131948911886376) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 882786897200971796) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931263069331460) (lf 3195235) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772715033) (lf 79167790186512) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 109963645501484) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393817) (lf 891816085010505788) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663781805736280076) (lf 1135014318145765392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 113254932512792) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 1135007169977516086) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 8117396129536604045320) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 129753781469226) (lf 4764803079)) (node (lf 57727112241161) (lf 13423370284) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 900818891990007836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 8855446081551400173658) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 3522881) (lf 8707691956389057855526) (lf 11745239183)) (node (lf 64325524332597) (lf 131954482479168) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482323) (lf 109963645501480) (lf 16443482323) (lf 16443482323)) (node (lf 16443662547) (lf 11946156082) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 3482023) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475188) (lf 1080943082922639376) (lf 136351858475188) (lf 136351858475188)) (node (lf 8191345281055680184474) (lf 131954818023468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 1062958370959122502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615939724) (lf 13423370264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601592) (lf 109963377033240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1008916280176803898) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 111060070252556) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 111063023042616) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 109962841055278) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 1008892084880932892) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 1004400582565707784) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940489) (lf 3260747) (lf 8560280143281303289912) (lf 9731940489)) (node (lf 134702859460757) (lf 138551888470140) (lf 134702859460757) (lf 134702859460757)) (node (lf 990910679371776148) (lf 136352864600104) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13724936103172250566708) (lf 14496292952) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 84628054144109948558278664) (lf 3375485) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 102816351084699) (lf 8265105194513416765456) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 819754092523339828) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302006923448) (lf 1062968266563772504) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1826977) (lf 85766403620892) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 113263120072728) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241477) (lf 981897974504865856) (lf 15638241477) (lf 15638241477)) (node (lf 2105583) (lf 8707854071681992327180) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335429) (lf 8658034785) (lf 8560117993903508357140) (lf 1335429)) (node (lf 10805813393) (lf 1134996726765027356) (lf 10805813393) (lf 10805813393)) (node (lf 8486466154191170060422) (lf 1117015860944044056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1117010368754810966) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3375405) (lf 129755526299716) (lf 11476787339)) (node (lf 16174669969) (lf 963877534855512118) (lf 16174669969) (lf 16174669969)) (node (lf 13893181585) (lf 9298167905236374257692) (lf 13893181585) (lf 13893181585)) (node (lf 1974385) (lf 1004418175020449804) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 3178845) (lf 8707854110164899299410) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1117012567442522202) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 837768490630152236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1004410480989077554) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 837759150552727568) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977645) (lf 13422100504) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827035) (lf 1135017069340753972) (lf 1827035) (lf 1827035)) (node (lf 70926889492573) (lf 101164197019656) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 129753513033766) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 123158389325864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012041) (lf 837755296490553372) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 8855446074954330406990) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537246853) (lf 3506487) (lf 127557845188696) (lf 10537246853)) (node (lf 8929061901273753084066) (lf 1116999922454822970) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512453668770955282) (lf 98960341893160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952553) (lf 909808494965243924) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626117) (lf 3342691) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 1008885487810838544) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711950553) (lf 1116994970222805036) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 1004413780731969604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 10939105304) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429913244) (lf 109962840096792) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942187) (lf 8043708257722201391158) (lf 942187) (lf 942187)) (node (lf 141304224719037) (lf 9002857859474782650376) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 107764085456946) (lf 10134560903)) (node (lf 1400875) (lf 117660831105068) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 819740898383806492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 9150666047623862812768) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3227973) (lf 8707709972986590625834) (lf 11745222791)) (node (lf 11363716799950966136882) (lf 138551552344128) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443400341) (lf 13422297128) (lf 16443400341) (lf 16443400341)) (node (lf 16846315731) (lf 14966784056) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 3228021) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 7896017190651223769104) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1117005965339246636) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 1004421477716131914) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270359) (lf 119859854393368) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 1116992771199516696) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 9150548933142830039098) (lf 1990819) (lf 1990819)) (node (lf 1056863) (lf 127552744914956) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9740061028098481635332) (lf 3391773) (lf 127555697705016) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 1116999921649516590) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197556295) (lf 927851484870721564) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 1004421473286946824) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187977) (lf 3490127) (lf 9003074058645175894072) (lf 1187977)) (node (lf 1098979476296319124) (lf 1008919579315667022) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269854576788) (lf 981902372551442472) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549875) (lf 15570821224) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252200188107194376) (lf 3506557) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7010609527555859234970) (lf 9150593946049359642640) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 9150404814656219037748) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 1062970465587028060) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 819744752848519196) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 131954818023448) (lf 1876165) (lf 1876165)) (node (lf 1892455) (lf 1117010363385823296) (lf 1892455) (lf 1892455)) (node (lf 2056431) (lf 101165002326036) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 2023615) (lf 115458653700116) (lf 155653)) (node (lf 8191210140627507527822) (lf 107212853215260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 1008919572671741976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 1135030259721961536) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960827576454) (lf 3408159) (lf 111063291478076) (lf 109960827576454)) (node (lf 25841409253391) (lf 109963243708468) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339913230) (lf 1135017067730141212) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 12818939916) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3293523) (lf 7748524327043827548220) (lf 5570207763)) (node (lf 30239992635415) (lf 981902379597906006) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1008926169741606952) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028021) (lf 15839518828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107127827) (lf 3506559) (lf 6107127827) (lf 6107127827)) (node (lf 1548349) (lf 85766202163224) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 963869282075672628) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 6936606350433440595976) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 17249050873) (lf 93469628776486) (lf 1597575)) (node (lf 352291) (lf 98966985670696) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 85766202261532) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040680) (lf 1080987069293920352) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1155085) (lf 3457327) (lf 129755660517446) (lf 1155085)) (node (lf 1966224) (lf 1135014320695902262) (lf 1966224) (lf 1966224)) (node (lf 1974497) (lf 102258474057768) (lf 1974497) (lf 1974497)) (node (lf 1657395039200723052) (lf 1099000914021089292) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 29138736029715) (lf 3408225) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953558581) (lf 1117015865977405536) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 1135006070465789996) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 1004410481391730744) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 927831143100301328) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 131948911853592) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695256) (lf 900822192269770806) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672658419772) (lf 120955406614536) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 107763548586026) (lf 13221568645)) (node (lf 819750800901554310) (lf 98966985670700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081278475) (lf 981870486713892892) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 9150566962934502342742) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154239499) (lf 3506491) (lf 134155183489116) (lf 3154239499)) (node (lf 33538930286643) (lf 113260637044800) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698569875) (lf 109963377033256) (lf 14698569875) (lf 14698569875)) (node (lf 7852679219) (lf 1062972117538930708) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 900805697044971536) (lf 35737953443865) (lf 35737953443865)) (node (lf 50033349713947) (lf 131948912050220) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943288) (lf 1044942872669577284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638221) (lf 107214597963800) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 927840484519739416) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 927843783054721082) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 91268860657676) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3391763) (lf 120958225186866) (lf 11208417415)) (node (lf 102816082649227) (lf 131952334995500) (lf 102816082649227) (lf 102816082649227)) (node (lf 13624713357) (lf 8264979100320919928860) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 122609640030271) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1224996691971784716) (lf 3211591) (lf 7969840217733447778360) (lf 1224996691971784716)) (node (lf 134702591025331) (lf 119860190797914) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564237461) (lf 136347495432232) (lf 14564237461) (lf 14564237461)) (node (lf 68727597867123) (lf 13289119814) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 48930482233365) (lf 3375481) (lf 48930482233365) (lf 48930482233365)) (node (lf 94905178124558541550600218) (lf 1008885487811166224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846489067610) (lf 1117015860944044076) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956185273) (lf 1004421478253002834) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778267) (lf 136350381572120) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 13422297112) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 117661166649408) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 8560117989505461846028) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155655) (lf 9445859000902036996286) (lf 129752305074196) (lf 155655)) (node (lf 6509830173) (lf 963877533110681628) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 1080981565829988376) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 981897981886939214) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3162407) (lf 127555966140476) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 981891933230809140) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 9150548916650155622428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 801717705861644300) (lf 16175194287) (lf 16175194287))) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 9002920938456868274236) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 1080981571400237142) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 1080987063388209192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 882796792805621798) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537361547) (lf 123158389325859) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 1008892084880637976) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 1135006070465888308) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 6789068426640514777096) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335443) (lf 17249018081) (lf 107763280150566) (lf 1335443)) (node (lf 1466531) (lf 10939269160) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 981870486713860124) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 1135039060915486832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652990688889487364) (lf 3326259) (lf 120959835799626) (lf 9887652990688889487364)) (node (lf 92487031301390908245950482) (lf 927843788759089210) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079569) (lf 117653515894824) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 801722103908155412) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836931263069331474) (lf 3514795) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953558569) (lf 1135043458626453624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054346977304) (lf 1080963973643681836) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577650871) (lf 1004421476508172344) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 1008913528579162128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 100059182366744) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450662432) (lf 1008906378532094006) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245805) (lf 7969759126551875895304) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3326217) (lf 118758665027626) (lf 1105927)) (node (lf 8486322024707295297670) (lf 102265520603180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1134992876326191132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 9298167937122211463254) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3440961) (lf 7453313359374526644262) (lf 5301985295)) (node (lf 64325524299827) (lf 123156241842240) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443449555) (lf 1116992771199516712) (lf 16443449555) (lf 16443449555)) (node (lf 7718199347) (lf 12819185706) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 3375473) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297269) (lf 963849490866176016) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855771) (lf 117661166649388) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554777) (lf 1004421477447696454) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6936696433977169445004) (lf 13086752792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 1116991671687872536) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1135009369000771642) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131196) (lf 103363488743436) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3293461) (lf 103366441533496) (lf 1122313)) (node (lf 1053944579064422562) (lf 138549404860460) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1941725) (lf 109961632284700) (lf 1941725) (lf 1941725)) (node (lf 16175177963) (lf 12818907144) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187983) (lf 3162443) (lf 8707809059874974351416) (lf 1187983)) (node (lf 103916265447573) (lf 131954818703472) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482261) (lf 119860189937704) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250681396) (lf 14966931530) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 48930482233353) (lf 3539321) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399583387) (lf 1117002668415320080) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 900822191732899886) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360888) (lf 1099000918718709842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319067) (lf 107212853018652) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 131948912050200) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 136352864600128) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 8560136003903971360780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 7305712375291212873748) (lf 1106053)) (node (lf 4362346513) (lf 1008913529384468508) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 1117012562409111576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 981902379933450326) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3162411) (lf 115461874925636) (lf 10403029131)) (node (lf 11745419407) (lf 100066497396790) (lf 11745419407) (lf 11745419407)) (node (lf 1695889) (lf 9298140883638609985564) (lf 1695889) (lf 1695889)) (node (lf 16040911023) (lf 882782499154460684) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3359067) (lf 8560280145480326545468) (lf 14161191059)) (node (lf 100617327796375) (lf 1008926174237950042) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1135039055815114792) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1099000915765919782) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 89619861700624) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 98959536488472) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1008916279774150708) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3195139) (lf 118758396592166) (lf 872488965)) (node (lf 56628540153895) (lf 117658683621416) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 783712100156801052) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 9150548944137946316878) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537246859) (lf 3359031) (lf 129756465823826) (lf 10537246859)) (node (lf 133602945179827) (lf 1008913531397734458) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668972421186) (lf 136347495268392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175177961) (lf 1004410478975811604) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626131) (lf 3228003) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136297) (lf 79169132363792) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384969) (lf 927843783054671916) (lf 14564384969) (lf 14564384969)) (node (lf 70926621122665) (lf 1004421476776607804) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736230924) (lf 107212852920344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100905971869) (lf 123151745122328) (lf 139100905971869) (lf 139100905971869)) (node (lf 876645) (lf 963880283634581558) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 8707691939896383438856) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4764852231) (lf 3293453) (lf 134151828045866) (lf 4764852231)) (node (lf 57728185999369) (lf 113260637044780) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698537163) (lf 7896017197248293535772) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 9150593986731289870426) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3547567) (lf 7969840207837843128358) (lf 13892722831)) (node (lf 64325255864341) (lf 136350381572160) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832787605) (lf 1008908577555300392) (lf 14832787605) (lf 14832787605)) (node (lf 16443662515) (lf 14966734898) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 3506545) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475188) (lf 1134986279256391696) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675162) (lf 136352864600108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775325369) (lf 1099000917913403462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414155484147122316) (lf 113262784528408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 963870381587218456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 1135017069743407162) (lf 1925315) (lf 1925315)) (node (lf 9445872510601273245884) (lf 115458116829196) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 115461069619256) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 109964250431534) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611341) (lf 1080949679992602652) (lf 15906611341) (lf 15906611341)) (node (lf 1135039063399416036) (lf 882780300131205128) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10805715085) (lf 3293515) (lf 9003002001051137835064) (lf 10805715085)) (node (lf 846777897163571348) (lf 963883583041880142) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1098999269854691476) (lf 138551887888424) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139104933028083) (lf 14967046232) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 9150548910053085855760) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 900819993112264756) (lf 14832853149) (lf 14832853149)) (node (lf 9445854496202495295672) (lf 1062972122102333528) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269911) (lf 107212853051420) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 117661166649368) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443613413) (lf 1008919572671742016) (lf 16443613413) (lf 16443613413)) (node (lf 2105567) (lf 91269397528596) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 7305757411287486660628) (lf 1597573)) (node (lf 15100813469) (lf 1135014318951071772) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1135030259721961496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 1135024767264325718) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476885643) (lf 3391789) (lf 134153572876356) (lf 11476885643)) (node (lf 1425552) (lf 981884785264377910) (lf 1425552) (lf 1425552)) (node (lf 16174932113) (lf 9298239962830412316700) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186217) (lf 1004421473555382284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161240211) (lf 3244381) (lf 8707908156658962727000) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1135026965952036954) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 98960341893164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 1004411580500721714) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 89619861864464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 113254932480024) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 7896134304032744914996) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 103363220307976) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 134151559610406) (lf 4630618117)) (node (lf 100617059360903) (lf 136350381572136) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906121) (lf 85766202294300) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 9150593980134220103758) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 702640716170477700) (lf 3522871) (lf 129756868477016) (lf 702640716170477700)) (node (lf 8929043885775664726162) (lf 1135009371618508858) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698602707) (lf 109963242799144) (lf 14698602707) (lf 14698602707)) (node (lf 1974505) (lf 1004421474092253204) (lf 1974505) (lf 1974505))) (node (node (lf 10537312389) (lf 3178857) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023605) (lf 1116971880478343184) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 1135009369000722476) (lf 16711885001) (lf 16711885001)) (node (lf 66528305946681) (lf 1004418178778546244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 13086588952) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198940) (lf 1008901980485435416) (lf 138551150198940) (lf 138551150198940)) (node (lf 876579) (lf 8265069186607118663734) (lf 876579) (lf 876579)) (node (lf 141304224653533) (lf 8707836055084459556872) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 108863597101106) (lf 11208302727)) (node (lf 32438747504683) (lf 119857706909740) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663173) (lf 8043600157037493141532) (lf 1663173) (lf 1663173)) (node (lf 16846250155) (lf 9298240000213807661152) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3260741) (lf 7748461271151486107698) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 113263120769102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836805) (lf 113254932676648) (lf 14832836805) (lf 14832836805)) (node (lf 16846315699) (lf 14966816828) (lf 16846315699) (lf 16846315699))) (node (node (lf 963870385950048390) (lf 3277173) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 900819990696345616) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 1008923970718318636) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238745) (lf 990902975072010314) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270351) (lf 123156241842200) (lf 270351) (lf 270351)) (node (lf 565315) (lf 109963645501464) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 8855419042361449857082) (lf 1597603) (lf 1597603)) (node (lf 1007735) (lf 129751768203276) (lf 1007735) (lf 1007735)))) (node (node (node (lf 79174032212100) (lf 3440925) (lf 129754720993336) (lf 79174032212100)) (node (lf 1351112876580225036) (lf 1135014320159031342) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 43435743043599) (lf 963880281889751068) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1044909887320743944) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319057) (lf 3162451) (lf 7305793462074738245692) (lf 1319057)) (node (lf 1098981675319574676) (lf 1080977171206242382) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1761367) (lf 1008923970718318632) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 15570108511) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9150666003643397701648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843421) (lf 837768491032854580) (lf 1843421) (lf 1843421)) (node (lf 8255332443) (lf 1062977062656868447) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237135) (lf 878301993364799516) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 136352864600088) (lf 1613957) (lf 1613957)) (node (lf 7449944167) (lf 1080983764853276736) (lf 7449944167) (lf 7449944167)) (node (lf 2056415) (lf 103364025614356) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 286725) (lf 1958111) (lf 118757188632596) (lf 286725)) (node (lf 2214830105) (lf 109964250284060) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 1117005965339246616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 1117024657037197376) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960827576452) (lf 3473695) (lf 115461338054716) (lf 109960827576452)) (node (lf 61026049810471) (lf 109964250480692) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893198023) (lf 8265069172313467502620) (lf 13893198023) (lf 13893198023)) (node (lf 16175194347) (lf 9396019212) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570224147) (lf 3342675) (lf 9002902924058358759484) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 1008923975214694486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1080983764853276712) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114405) (lf 16375513183) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959644171) (lf 3539327) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026805) (lf 109961631989784) (lf 35738222026805) (lf 35738222026805)) (node (lf 2072797) (lf 1008905279020466228) (lf 2072797) (lf 2072797)) (node (lf 16980598971) (lf 7305541231908302716936) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 17249050865) (lf 97867675353126) (lf 1204363)) (node (lf 417827) (lf 107214463729704) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 109961632088092) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757368004648) (lf 1117015866312949856) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 15944059559947) (lf 3506479) (lf 134153707094086) (lf 15944059559947)) (node (lf 1466419) (lf 102265520652346) (lf 1466419) (lf 1466419)) (node (lf 1843345) (lf 4295327784) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723048) (lf 9932890132) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944596496389) (lf 3440993) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772813353) (lf 1135030264486920288) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882073) (lf 100059853537324) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880247) (lf 1004413779926663224) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 927848735286345744) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 136347495235608) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600517664) (lf 109963377115190) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792889672658288700) (lf 127552476479496) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 108863060230186) (lf 10000375941)) (node (lf 1035927981531652258) (lf 107214463729708) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829174300683) (lf 1008892084880769052) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 9298140915524447191126) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3350935) (lf 129757942218856) (lf 5301723147)) (node (lf 31339638579221) (lf 113262784528448) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 927841584031383592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 1099000914557960212) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677910035) (lf 3244397) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023593) (lf 7895909104260166680592) (lf 66524816023593) (lf 66524816023593)) (node (lf 104575551798932480008470554) (lf 136347495432236) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950812216) (lf 1062957271447494724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386137229) (lf 102265520603160) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 963869282075574296) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1008908577555349562) (lf 1876163) (lf 1876163)) (node (lf 139104664395965) (lf 93467883945996) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 127555295051826) (lf 13355901063)) (node (lf 129205167055019) (lf 131954482479148) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810629) (lf 8855274910680699322396) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314408036) (lf 122610042732607) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1224996691971784712) (lf 3227975) (lf 8707746009480191049784) (lf 1224996691971784712)) (node (lf 103915996995733) (lf 123158725419104) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449493) (lf 138546787123240) (lf 16443449493) (lf 16443449493)) (node (lf 68727597867109) (lf 13288333382) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759285257) (lf 3424633) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 963880281084444688) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567305453124927516) (lf 1135030259721961516) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141303956054201) (lf 990907373118521426) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 188431) (lf 136352529055768) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 117653516058648) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 119860189937728) (lf 7047258181) (lf 7047258181)) (node (lf 974943) (lf 7231970430594467725324) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 134150351650836) (lf 155659)) (node (lf 2214797329) (lf 981874339434151964) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 1117010363385823256) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1008919579651211342) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3309863) (lf 129754989428796) (lf 2885902347)) (node (lf 11745452199) (lf 1008913530995081268) (lf 11745452199) (lf 11745452199)) (node (lf 1695945) (lf 9298122869240100470812) (lf 1695945) (lf 1695945)) (node (lf 16040943823) (lf 1004400582834143244) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3178841) (lf 8707809062073997606972) (lf 10134659219)) (node (lf 135802102669491) (lf 1117010366271782998) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 1117015860944044072) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 1004410480183771174) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550643867) (lf 138551552344099) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504365) (lf 1116978477548142616) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 927851486481334324) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 6936642379230459625480) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 1157563659344281824) (lf 108862791794726) (lf 1597587)) (node (lf 1368103) (lf 13086752808) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1008892084880736284) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 1135043458961997944) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997285959254020) (lf 3375413) (lf 127556905664586) (lf 9887652997285959254020)) (node (lf 92487031319405306755432466) (lf 963877535123947578) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1080987069697294480) (lf 119852807585832) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194345) (lf 1004400583371014164) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836929063844724740) (lf 3539297) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 702640708586242064) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248486510616) (lf 1116992771199516716) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2039929) (lf 1062972119954849848) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 1080953530431176720) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399665309) (lf 4295327768) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101305049) (lf 1080963973643763766) (lf 15101305049) (lf 15101305049)) (node (lf 139105067245789) (lf 6936804508817045258248) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 120957688315946) (lf 1006706695)) (node (lf 31338833174537) (lf 10939269164) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328513094792527882) (lf 6862999529118679597084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 9150666042126304673878) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3473729) (lf 7748461264554416341030) (lf 9731956875)) (node (lf 64324987412501) (lf 123158389325888) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564352149) (lf 1135007169977434152) (lf 14564352149) (lf 14564352149)) (node (lf 16577896691) (lf 14966669354) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 3408241) (lf 5838659603) (lf 5838659603)) (node (lf 12416630964) (lf 981863889644093456) (lf 12416630964) (lf 12416630964)) (node (lf 138003407790235) (lf 119860189937708) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 990900776048754758) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117288054694580748428) (lf 13422059544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 1135006070465789976) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 927851486883987514) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345000124) (lf 107761535320076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13745036271621) (lf 3326229) (lf 107764488110136) (lf 13745036271621)) (node (lf 1053937981793255562) (lf 138551552344108) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810573) (lf 927827290380304412) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 9127583752) (lf 16980484331) (lf 16980484331))) (node (node (lf 88520417976457) (lf 3195211) (lf 9002956965054864048184) (lf 88520417976457)) (node (lf 134702859493557) (lf 136352864952440) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443285653) (lf 123158724870184) (lf 16443285653) (lf 16443285653)) (node (lf 13724918087124272316468) (lf 14093639762) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 48932092846089) (lf 3187075) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393259) (lf 1135017066924834832) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 1135017068938100782) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854497302812229816) (lf 990910671653404760) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319063) (lf 85764860043292) (lf 1319063) (lf 1319063)) (node (lf 178127595151426) (lf 136347495432216) (lf 178127595151426) (lf 178127595151426)) (node (lf 15906709733) (lf 138551887888448) (lf 15906709733) (lf 15906709733)) (node (lf 2105595) (lf 8707709956493916209164) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 7748434233061047418900) (lf 1138821)) (node (lf 6509830161) (lf 1080953531236483100) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 1135026961187029016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1008923977697722454) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3244331) (lf 118760409858116) (lf 11476770955)) (node (lf 16040452263) (lf 107214598045750) (lf 16040452263) (lf 16040452263)) (node (lf 15101190345) (lf 8855446047466539712540) (lf 15101190345) (lf 15101190345)) (node (lf 16040714415) (lf 909804096918732812) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3391835) (lf 8707854098070271393852) (lf 12013723795)) (node (lf 135801968418983) (lf 1008926176385433690) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1135043453861691432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1099000916034355242) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 107212047745040) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 100059182333976) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 1080973873812209716) (lf 778319) (lf 778319)) (node (lf 68727732084829) (lf 93467615510536) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 120957419880486) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 117660831105064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 810733698323677212) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 8265123242996786741326) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86321394720901) (lf 3408183) (lf 134154512400466) (lf 86321394720901)) (node (lf 102816485367955) (lf 1080966176089964602) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470404365078690807826) (lf 138546786959400) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974509) (lf 891794096455729172) (lf 1974509) (lf 1974509))) (node (node (lf 10537312403) (lf 3260771) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 109960826650640) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885015) (lf 1008908577555300396) (lf 16711885015) (lf 16711885015)) (node (lf 70926621122649) (lf 891820484734795844) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 86322065875085) (lf 10939072536) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916332548252) (lf 131948911886360) (lf 103916332548252) (lf 103916332548252)) (node (lf 942181) (lf 1008916279908368438) (lf 942181) (lf 942181)) (node (lf 139105067049149) (lf 7969840191345168711688) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 101167015591986) (lf 4765048839)) (node (lf 1333096278779019272) (lf 113262784528428) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15772377291) (lf 8043591149838238384156) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 9298167939321234718810) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3178821) (lf 8117414160427787976742) (lf 11745222795)) (node (lf 64325524299797) (lf 136352529055808) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443400389) (lf 1080966172666970152) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 12819300408) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 3539313) (lf 12282159239) (lf 12282159239)) (node (lf 16644513974) (lf 109960826814480) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 138551887888428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 945866978798223434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117414157133615890572) (lf 117658683621400) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 1008906378532012056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 8265069188806141919290) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 118756651761676) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 118759604551736) (lf 9739988966106397196292)) (node (lf 59927477723179) (lf 927848737299611694) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970471896088716) (lf 1116978477548437532) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 1004410478170505224) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 3359055) (lf 8707908139066776682552) (lf 10805715085)) (node (lf 1098981675520925874) (lf 981897981551394894) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098997070428668052) (lf 963883575726948392) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712114419) (lf 14764728412) (lf 16712114419) (lf 16712114419))) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109979) (lf 8265123208911926280208) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 8264961099116549947444) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 1099000919121363032) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 878297595318222876) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 119860189937688) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 1008923970718318656) (lf 15906676933) (lf 15906676933)) (node (lf 2105535) (lf 93468420816916) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 8657969249) (lf 8707709960891962720276) (lf 1138823)) (node (lf 15100813457) (lf 2953117731) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 1117024657037197336) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 1008926176720978010) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 3457325) (lf 111063962566726) (lf 13624369291)) (node (lf 1966254) (lf 1008913531129298998) (lf 1966254) (lf 1966254)) (node (lf 1843401) (lf 9298275991627431346204) (lf 1843401) (lf 1843401)) (node (lf 13577380161132323242088) (lf 990868890211549196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161436819) (lf 3277149) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1080987066810892384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 109963242799148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1004418177570586674) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 107212047908880) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 117653515862040) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 8265069185507607035956) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 107761266884616) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 97867943788586) (lf 4630683653)) (node (lf 127005875364007) (lf 136352529055784) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262138234951729288) (lf 109961632120860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465800) (lf 9298167932724164952142) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1171471) (lf 3359035) (lf 134154915053656) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1135014320964337722) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16309215443) (lf 1008905279020367912) (lf 16309215443) (lf 16309215443)) (node (lf 2105585) (lf 990873288258060308) (lf 2105585) (lf 2105585))) (node (node (lf 12147990677) (lf 3211625) (lf 12147990677) (lf 12147990677)) (node (lf 31339638497305) (lf 702640709391581200) (lf 31339638497305) (lf 31339638497305)) (node (lf 1117015867454570696) (lf 13422297132) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 70926621024345) (lf 972885278027612228) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 88521223348365) (lf 107214061027352) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429913244) (lf 819754091852234776) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 106994141370981130044981282) (lf 8265105215404137693238) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653501) (lf 81373255860236) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 111062620389426) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 119859854393388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810635) (lf 837755296893321244) (lf 1810635) (lf 1810635)) (node (lf 15772246187) (lf 9298276029010826690656) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3293509) (lf 8117396152626348228658) (lf 13892968591)) (node (lf 11363716799950966136852) (lf 113263121031246) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443482329) (lf 117653516058664) (lf 16443482329) (lf 16443482329)) (node (lf 16309182643) (lf 13154902084) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945346069) (lf 3309941) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 900822189719633936) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 1008926169741606956) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 1044946171204460618) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778273) (lf 123158389325848) (lf 778273) (lf 778273)) (node (lf 581699) (lf 963872580610506776) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 9298140900131284402234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 134149814779916) (lf 1007727) (lf 1007727)))) (node (node (node (lf 900799099506311300) (lf 3490077) (lf 134152767569976) (lf 900799099506311300)) (node (lf 1351139265865949226) (lf 837768497676632116) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 61028197523471) (lf 981894680399265820) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210991) (lf 1062924286098661384) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3195219) (lf 7748515319844572790844) (lf 1204243)) (node (lf 1098981675520925844) (lf 1080977173353726030) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 48934106587207) (lf 1080981565829988392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 15571083368) (lf 16443662517) (lf 16443662517))) (node (node (lf 3959660571) (lf 3359103) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 9298275985030361579536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 900822192135553076) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 5460866824533992112136) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826967) (lf 837759151358033948) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 138551887888408) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1135026961187029056) (lf 7986815079) (lf 7986815079)) (node (lf 2056383) (lf 107762072190996) (lf 2056383) (lf 2056383)))))))
set_option maxRecDepth 524288 in
private def p33041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131a122c2290489106e1f3841a8a3f167428f451d8b3a147228dc59d0a350c661e68318863b0f3418e42c1845a0b0215dc22d05750afe11682be84e708ac139441d87ce107220cc3e7083110561f38414882f0f9c20b45178b3a145a28cc59d0a3116c62cc85b08ab3166c2ac45558b3615522a9c59b0aa5155e2cd8556a3df0f9c9104db1845647ba2eec5dd1b6145a62ce916883af08b40eb5177879a45da8abc22922ad48e62f88712a46f249c43ac96910e948d689d824b0c1a10fa124c6170491221644281eaa46700fc8bf5231a3ba45fa917c10507e9224e4b48892921b24b448648b992d222e2916c6ef22fe48ae46f895ea453040c1fa52278522026c137522590da257a911c05d00d210fa910c0690c2e107290fc22d0f0e1e04160521d81b6035c018521b8b9e00948d352198b22208c2d451f9a43247e45cd832f198947e61a291f8a4332f946d3833319b5485e105838b02fe06c290ac5ef0c79484e106892f0362220646a8880a413086490452118f0e0df22d6c5910b59483e306863c9f231a2434385de9f13249c4b3c96912cd3e167c28f8917320cc45cb4f8986920cdc6614f8586960cd41a38bd09eff3e147c481a903563dfa7c4cf91034a3e227c7c60d0c713e167c78f85034e3ee25f1c28f04d92e3e5c78be3072a2ee2906c2970d5e0a7a903c8a911ad34ee3f887f90f950fd61ee803f025e47741fa4ccd999a481a63bc3eb07ca13da634cd3b18ee31a41c48c4aa4172ff40398b6ca413164441185a91b97467489b4d3b9b96351c1c58d3a9b63173c012824a86ff0f2c1bf4899918e2262666cdb1068a0cbc6664db199ca0ccc6d8520797b62e9c1968beea40b0074012807ca407008403e520180ba092a8ffc6150c222032156c2270559372e1ca83a11b9547f63c3837ea3f7191c11282770cd5464e4139192a3f32f4c1968be49097250c490884aa29f08a430682469143453c45051f781820a328fac21b076616348f8438187960e028f9c3cb0f0e0e028f8c18f03a547be32f80a104e147b61118051047547ae2f38626a3d31a5434885dea3cf13fc297483384f220ca898d131087d362e29385251c4d35ee8a4884e979b44cc5e68d8b1ae60d246bd4d8b865e0cdc6c54bcda2662f345df8331178147963fc87ef0ee5478e40987a6a3c300f41fbc5eb07ed20ce2f5864707ba0894045803d1065237e49088de90db248443651df87ba069c8b7918f23bb2384437c8c710dd476e2e585cd0f2544ee30b913aa3b317bc30691a8a3af1ffc3fd87f9047e0c840fe8298a3ab1ffc3fd82410531474e33f83c901820a2a8e8c97512ee253a1ebc815078608641d183d6a39f19fc33286a4a39b205c1ea51cb8b22207c2d551c9a352209440651c78ea61d9440651c582d204ba8e1c09104bd22a64b788a8a38341bc127902ca37f426c2f4909ca37b047c2634307878e0c1a1f9c03907e601dc8ddc84511b146661e19198a37300e41f94249845201a414b8248a36f0c2c89d51b58b3a4504018818b040946ce46491b1930222828d7c925235b25dc43d51ab8d4e453c47b51a98f061e042ef51a78452092289dc229227546962f8875f0c71468e3c2857b0fa1152e0c0854aa34319fc353519f8b2208648cc85ab233b2344495c92d1255466e1e3832d233308641ec51978efe06241b1519587961e3c8c9c687101946462cd83cb0f2220328c1c7030f9d075e36f811f057907560ea81ed03ad19ae2df91830cd5463e1678103026146363028057081121164b88844a3170a0c07082a08eeb1e1c40647718eea1fc43b85189904e1f2a8c3c79d0cd5461647188d687df0f741f75183928a25bc49851818f3a1bc28bfc3dd07ed45f605e81b7037e08128bdc3f30cd6251e46d889592c6251a077c1c501de02f241dc83b12ba1bc2419c261112a20cc8bcc8d707ed45de396815b063945d607d808091db23b44b788d6a2e7007c00b917181e601fa8b7c5ed007e0fda8b6c6dd0f220afa8b5c105026145a6396815b0a35459e10681eb0b52220c4c08922a2cb0f8c3618105097521ae4a5886aa2c707ac48b8977110945863a587571019457e43b892d12d5457621e8084a2b71e142aa4087812e02f2042c087002a02128acc7510ec620328abc60d0622019412551558c8a19aa8a9c097051e09ba088c143004e043c07a80bc821f04440878204a25f22a44b789588fab167c34b848c8fa71f4c3f787d4912308b4175912e9083210444848eb924223aa8a8c28f0541453e4c0894ca29b25bc47648e39066238a8a5c6470c8a41228a4c96f1129240e41d8902927f18042034837906e24fa472c83711c9451e2f885f3213923d635e863a907f20fc47a488d92de223244bc963112d451630186268013002400284b8a28724a442fc95310bd45060aa8159006144fe0ab8153006144f63c281910aa944ee034824aa27322fc4c08972a26f0f0c1eb513585c6044c15e5133a26644d41a1832b17a144d68998db106522fba899c33d064a0cec5ed51318836123c20e512f82261b5415e512d83de07d40e9512b8fee1fd40dd81c3040944a60f881f703a5449e892912722524242892d12505a60b14835512985924162893d06d224b41fc1669056a2470cec19e89e687e30f741f85121a242448c01a8fbea2473e2c890c03700763e0288fc21907a9) (ReplayFast.packedGroup 6 0x11640cc855690e700840a141ad90e606b2973c813041219948c7c0a9231d4b9603680e6a5c721fc46252e19182228a96fc2550d4d4b7602380bc90f7158c43d4931906e24c296dc4bd22d14b6642b88e0a5af20dc46c528da51a0f628dcc043237200c296ac043237201f2969c8cd07b14b4646381810ef207ac2818548a59f46b40d952cd9216249a965c91712494b2689b81b3258f21fc46852c581860392961c909124616b28dac0b723694a9e0bf92a69143228435252c18316063401852a787324a9a441c85f110547ce0c791f2a57f062c09b81d091db23b48bf52bd89de11da95dc7f10ff21f4295cc72510194ade34284828db31b6440652b58d0a0a2a959c8d1256324ac2d652af8f0a15b43e85279874a49e2956c0c101c94aae2b188150b554686494895110be248c8d880c10cfe46844bf825301cd4a261d29288a55305fc953c77b06c94a9632a826ca547205c950d137253f1ea494ec94b11954a6e49b890b0a194a6641b8850a52f215c44451c584324712928d2510d494a563318476a46f16b491b8178a52702ec09e81cea50320849405291a28616b2947d1b110b14a369278178a51744fc18f52618ac64982944c20b0ac64712943c7910ab1498610680a923aa498449481e310be0392942c0c1250744dc93480e4a50349b493fd2530d4949f643e887502e92206440897ca4f706243bf8364a3ef47dc2d55279902e44da93bc1910aad49d625e8550a4e719f424152718c2e106a932c18f077149861069260a49b49942414ccd8ef6333433f825d129b25348d888bf249a0a2a937c4550d53066c3c885568d471aa43ec86a2a4db082c935c821226d36666cc84a1054a128c6cc526990c22342933c823226d49962208476a4c719cc38587caa4c3475492fd1af0365471641191c4a4bb217c073525b903e19f492886a6a4b317c431e525792a21a9a924c8232491495689b925391a6255a439d1ad10e5494692185aca49f21dc468524d83c60d92925d1b9010149261a28918a48f19f435352458b56490e4958954a48303ec042428d8d0a0a3291fc60d240148f6073886390c61a9a91dc90311b948d63bc8548a44f1a6c15251f78f52477e4a58924a3b3450c07351c5a38a44da8e7c0b9039d47361ea91c591a224ac2d54899913222228e1c83d124503a603980a901d146e602c805b0409467e0098886a33717bc31c519383d624e28c7c0e50d4a218e4318956a30f17b4916454b8ef2152a8c1c0c301cd460645f8362a2fb047c36f82bea2f317b48bc4111808e04428bdc04722f9459e2c89166a2a70f748bd511f845248d21f9c3dd07e53e1601b91c4999b204c8e74be38bd246024c3c5e9230d26161e1919e93071e0c8c9498184522f8a4bfc3c923ed25de7c28ccc92eb08a48ec4971878647321fbc3dd07ed25be1ee91b892d300fc8ef49638c9a470a2a5c5930a9524fe1ef893e92bb208c8cd40ef808203ba4a9c03f231d24b64129182924308ac8a943d987860f62145c3c905150986112826084c70894131425f844a097a229c3e108a516ae2c885aa88070f7c201440987be1022184c3c7061108e61118238846f088c11b423b844608ea146c3c90519113e1f0844e855f089c15749198786447a1eac3c307a90f4e1e183d287a30f0c1e848d5807e0fc225cc3e3097110161ef8404880f0f7c203440b87be102a25ac3e3096912de1f184b68a8f164c2a344838b2e120a432c8d510c9234e46a88d2917b235445e486391aa218a0f5c92d03d521fe496887e91f724b447d48c7925a2462430c92d10c121de496887690af231c42b484d918e2132456c8c71159004e490801290ab248442a4905924224124a8c95312a123e64a988f8914b254c452489f92a6227a459c9691165242e4b4890a821b25dc086494b92ee25d248bc977122d23064bb88c0916325dc458489d92ee227249ac981126920f64c0883c922b260448a49099302242247bc98111ed22fe4c088be916b260445a493b9296257248fc94b123d244e4a58912923b258c48e48f192c623c2429c96310a524464b88910911725bc445483192de20c247ec96f11f91fb64c387ec927326143f6493793061fb249ac97f0fd916fe49b85be926724d42df4931926616fa445c9310b7d222649d85be910f24e42df41eb911207aa441c88703d5219644581ea907b220c0f5410d90ca0432009c83d002520e641c8012906b20d400948319062004a43dc20d0b2216ac492897710f605fc0d889750ef61e9c4918981117e0b3c1b1c3c506c50d961e283648a93164c2a4450b8b2a142a286c5950a1912062cb8480890b165c242444d87c21132228c3e108a1112e1f0844a89770f8c25d45a98b2216a22d2c5910b49169e2c885a6a44308ac913521984324862908c3cb2421456e2cd915aa40308a490051fd879647f28fac0b923e946de30b91b6a3ab085c8e551999046466206dc0db23a946f636f91bca2df0f748b7516d845a45b28cbc3c5232d46361ef918ca27b15ec89e4299879e0a62246c59f091909ae115826a84df08ac137426d845609b22a8c59b0aa1116e1f4845aa26b08b489a431b879a0c6a18fc3cd063d0c861e6832087070f2c1c1437d87960df21bdc3cb06f5092e114824a848f08a4123424d84520932138c22b04e10ae611682b8857b08b415e44c787d6)) (q (ReplayFast.packedGroup 6 0x116aa04c367076d501e38787cea44b04bc60bd2250de12e2e5c594071826158c60b54078abe158460e5405827e074295ac0cd256910ae21593e4a8070834a00d2430b554ffe8ee812a90a7244446c484790a6211a9fec8210cfa08549fdd25707b14fe640f91d52487490c35353f781f20a929fac82107a5495e92b88cea7e7086441187790aba0e7c9ae93f1a53a1e9a6b0c72f0b3216742948d60a7df03ec03e53ed822a131a9f5c6230d3619d29f4c5271b414f9e1f591bca7cb017c20b47ab902a1eaa2c2c8290b0a4cfa9f1c79103360e02950c8170ef24a82938c06924e12e461d891fc97172e2c5c88b8ca7c320ac3b94775904e1dd29efc5e7095e1a6c1f78625a5ae18929eec5e727b71d04128862696f72dec5ba53878bca4e1a9ecc6ef0e5e18f29ebc28f234d19a60468668a7ab3e641678f8aa7a716ec25d53d18c1610629e7c5d304e122ae48288aaa79b1e142a853cb851e47ca9e4c7390c454f1e2e591a6a78b023405653b5811a4ed29e0c60100a6101a9dac645089d4eb63019308a7471804313539786160af29cac86f025d1c363fc87f10e1a1f329b0c72d26594b261cc86f0a33f20741ea823592da1d1a119c223046608d48cf51b384164b22780c10b0d9a12ea77dd39912713b960b4807a9bc30e3468e496d91a625b26efcddf1bc2157c63549499276252276fc21107b13b4646983d89d9b20741ec4ec9874a34f2742d2310261373e2a184ba9b4b059c1fa4d6d8b2a12e203ac05102ce01d25afc6bd0c6d261e39d86ee92bb00640109174928b191c4c346698a861142155c4cd0ee5080676493610556080473680351d090aae9da8201278211ac76f4201a75a3b7c23483cb079e3b241e682470b96091400f8273275a3b3402693951df64e5c7728edf08d63a1404593a31da2089c1ef85fb1012080478085e30c8e09e422e848d278a1a6c25084a9094a19a44ae82ab128925761e583cd079e2d7c6698dc31b4a35b46e98dcf0d0a25fc8d9895c855720c4155888aa75b4e5477d83cf1d920f3412385fb0bce45fc46c8837278a1a6c311872f27594f161e7829ea787041409753c1807239b29dfc75d0c6d4ef601c917f237601e2475c8eb110d4eee47188d722fd4ee612a803911c22364426883700f60cdc8f553b7866e0d2469353b5a6c23b229d9c10b10614ec608982c0a75f03cc021843900fd457e8af8174a75b0f344bb83571dad4d8e384876c99734d8c65c53ab80a601ea9d4c73b1b314e9e2738772a74b174c389536f906e4dba9d1c3cb079a0f3c12280210582173412353a180a6059c03d49319262189a9cfc64711154e569ca8ec8a73b193422752b1a56222ea9cdc90311d12dee293852916e52dd65ba8b3d0a4a2dea9ccc597019a07aa9cbc3cd079e185c034824ca72b0f341e7914ea72718d43b553918f2a1bc29c7c16f00f54e363008402a717017c20d53898122193422853878e721bba9c2c1a502614e0e1cc8d30a703047c36f82c0a6ff1e541de537387960f3c9b9537d87960f3c952537b825e489437753798daa0aea9bbc08b015d4dd66288c4f071a31629b9c09704d54dc6300805308114dbe30091eaa6db182c20d536b8d9a042c25c536982d604ba6bacd7517860cbc6c1536792761bba9b2c6c50ddd4d8e9b1832d06662f029b1cb95065e32ea9b0c3cd079e0174122535f8cfe1a9299dc52726754d761cf8970a6b70f143bd8934a6b322d44645283842a4a0a36cc6dd0db11ea63bd87a8a6af1bec38591e8a5cb186c972843ea56f033495b52ab920616fa8efc55d0ef2205410692ab0756477a47cc217018623e42d653558172086c0e9535380a200e403d91bb07e14d46109934f82ea21d449385aca69b066c3c88554a6972094381876ea5ef205497b53498b024d1e416933ea4d349a41ec534582fe1dec1b153438e560c829a0c8150aba16aa99fc21d0b614b1610b92c4a67b0fe427c471b842e16b20a8c71b02a20c22954c3ad04ba4aa299dc14b0e2e142a99cd13f00620acc18e53378cfa1a9292fc20d0302157c92f85a8a66b0cdc0a4871906114cce5fc8d619b16385a622cc451ac2157c6264c458aba158c62252478c42491a998c67d12694cbe33287aaa65b056c28f5237842648da5c8c55d17214cae1098178a6534c9c70d852917e94c9e291852517f9047638b87468233047408c8204a64b12f428b5323827e0732990c1d323e20634138531f9036084c29492369bbb1dec3bc8ddca63b063c1d781cca63708441cf881706760f5298cc3cb031e081298bc18f07014c560c884570aad4c4e1c4825d24f54c3e1b2930f226d4c461b2930f9182232a933c09723e71954137489f876647ca44dc21924cd0a0612e83890502226c44f91b1119e0a2c3ec91368c83063c8fe463f8c7e17043205143a556450c072488391060392986c04101794c2e25e851aa3871644292814b238616b2984c05104714c1e32e8270a60b04a410381b0a6070834955527d8ef21ea20dad27d03694b8e97181b0a603010c03f48f9890623e449452ff831604dc0e752fd829607aa97dc11305714be60ad851ca5ef16a48efd1df0f4d4bd61fe804aa5e7131c27c51f7902a47da978d1df0b554bb697684bd0ff21552977c3eb07d2154a970c25d23a64b841b252ed897a154c28d845922814bae49185aaa5d3) (ReplayFast.packedGroup 6 0x51b677c81a91db951ae76a82cb1db94e8676593a11db6095473893df80820174a1453a19e2a179c7aa85990b3e139c754803f22fe23844268edb01f24f7c21c93a11ce14f4e2a193d30cd14bae41e92eaa8d31c246ca5467804e006405e5465800245fa955d2ab0971518e1478380a8c30fe463e545f806e4e82a2ed4150ffa1fd40fd859b0b3e1f441c08653057e009c22d545b87ea04ac993870323be2ffaa2cc30b06a1515e3e28674a8ab109ca215453838e4b729b4c10526d110d626384f6808b10d402291bca8a31c0c1e0544f908a21a2a26c30b05c60d3aa25c88d1085512635b82a0a88f025c1375445838e2c62a21c59d0b3e4f929f4c4e71d512f1e5e393e917912f1e2918529178d51062ce859b0e8213fc722543d819650be2388e88a73f0c2c15d40998b36167c04c845aa5af128c15252c991c6463294dc2250bc64e7a8a9c33b128b05d492783d48197032c23089449e0309d40d580ae928b25147544e3588ba13ca4a2cf050196505477f8ecf08be3be471a8ee309b23bc47808ef5128a13bc78449458bc61ce4361894512923c4a780ceff282a3b3c22f8ef91c6a13947714e359c6a3c2401e864704f2022c2f1915322fe20cc46b88e106b623f442b9431015e3b542b08f0109b63bc28f5d2d723d53c4e3ce86ea9c6b0f744a2894723c1315e0138142908f044c0a1479f87224b22398d2d722fd032e0658ea909aa3bfc4238e351e0a178c7898eed0c8a4a6c2758f091dc61cc48a9879f18ae3b7294dc0cb252313b4754522d8c06014412982369c6b211c7828ea9019613ac13d82791dfe178c0658ea91e2638d27b6c3c70e3224d271aceff1dba3b3c62bc1cb09aa3bc477184ed0b0e45fc7848b1911ba315c3618edb127638d43774f1389d600f47714e3585860b241df83671da9315e39c8c1589c23bd258cc2ed0781211e23680ca8f33195413847318b3a167c7718f091de23bb476783dd0bce00f4361917f044a193446b888b0c06180471a45ff8432208c1ec919d2431038e0548d5881973aa462b8ef901961cc43cc84e509b23bfc3fa88030ed6038c2c7859b1cce3ddc7b285431632211c2ff47999df2315c065873109b23bfc27287990bca1ce47b286c31dfe3db4789860318293db63008c158022211e32284691ee91e662cc859b1eee3db42a194190b3a166c29183f91c291e5e3cb873b0e723cb23cbcf770e823cc2398ceff1ec61e643cb87390e611e663fa880309ca1daa3cbc0e30e6313947ad40e387f216642ce8e27264e386a065cef901963b8c0718eed1dfe179c267942e81c7032c07184cf1de1038e0718eec885716742cf842a81c7315c0718f088347030c10b814fa522039a071c5bb1df2032c771803d1dfe179c8bf88d711fa150c25d8109096a053c07f914d011a113446e891f1276238442b85210b1e038c02181a30dd61bbc3cc82c30286067c05585670186085c2d689231cc620f20d1c5990b3a1cbca1c40e39df2032c771803d1dfe179c8bf8543011a236441b88dd1276238442b85990b3a166c0718e711c3e068c397853e834716ec2dc86eb0c4e158c0d18bf681c73be40658ee30b7600f477f85e722fe235c47e8543096a12ec0a7808d11b220dc46e893b11c2215c2dc852101c648b437586270f3214f42cc859b1caa30542b1833f246e068e03980aa81c7148477f87350e761cc439785bb28663b547318edb1ce20b8c071825306aa0c2c76540118a860f8433488f3107e240c44380110975038e324858f0c9624e4486892b0a8602342cc859b0b3e12d425d800d029e042428680e30b5a141c71b40e38346038c42380aa8bff150c36185e507c219a4479883f1276240c44386eb096a12ec2fe85ff0c021e5c3cc814f253520e61f09433021620e2065cee31006315c3fa876b1df23bfc78480cb0e723bd2065c03d0bce45fc46c88371eaa032a789c59d0b3e3c4c8f78f4ca7d7010c8dec05d01053d5630186011e2b16742cf8e359d9647bc77444438b3a167c78a91ef1ea9032e01e85e707ba16642ce859b27d63d8c7bb917f11ae4534a1e84f107d646f479182271116032c7228e550a4a3052065c5990b3a167c2218e3d1c6a1494065543f8b3a166c9f6543d8b3a166c2dd86c10cd24fb47b653eb807a179c8bf88dd12764fac278543b82260afa9f5c5e70b3a166c08a84c70d82174c2e286eb0f2a1e742f393eb1e0950e621c853ea86f195433a4c5798ae3aa2a1ac53d095d50ce2a18f0098af3be477f84ef09b6315c7678eed1dc619342f3942f807a45fc46b914d285d50c636a811305d60afaa17c6691de1315e26d84ef014a3bfc0f981fb0b363b8c77c8ef11dda179c01e917f0a86023446b88e111ba23f442b891f1e023b5436a811305d60afc1b381d31dba06ac05785690752315a901c019240545c60209170a85b259c49b542b8b761142a14c0f300f9211e4238078a84f14a471a54258a8631fa41cc9031071508e7c48748a843072c1e0541f884e4f92a0ec051106120ee41d88dca83723741f8541987f2387a9bfc35b26fd251613c8944a82f4e5447054158b36167c32fc0a10cbe116aa09c6d5057d141e284850708fa11ec8c95411803e02f2065c5990b3e5042063c0c7019620c2a08cc050a46301aa07c6b70ce950362ce859b27cd502e2ce859b0b3e105420b85cb003e))) (q (q (ReplayFast.packedGroup 6 0x537e1b482bea9bb14a4715487d916621f2a6cc2130a521c640a4881b29b152de68694b719c5536e2b884bd09e153662d6892710ea22e44b3948902ea0b3c3a354d790221ba43a354d58e3205248c954d39036084c29485aca8230054a0854d1919a22cc16f54cf8676329aa66c1bd017952d602394b4a9970c4412554c9843252da0a8c8b902a152ae00b94aaa6b34cd49ac83d4a98f132c9b054c5806e3e7aa61c0c712b153061b68270a97f084429494b6a97b044c15e54bb821e050aa5cd219233a2462a5bc82325662462a1ac53b286952d60e38143004e02f20dac207036952ce08c84c6a847508c2d654b18e321d22216c42d00be4f42a57c43b010946ee8dd896e9f133e242d6469f9252254434f54ad8946355a69ed4ad073e0e1c69e54ad9a620e4c6a44ca5994e32dc1c68ca4a957007c03f522d80720144916944b00f152a610d81cca94f339c1cb8cd0a94b1b148c354a380be1062a50cd150746338aa4fc6c502060aba312c62522fd527667383ad1849526e08182aca933007c137517987ba45e241cc227107136962f38da4a387084c8e140e9841203a24c3c5e5130d3c060458f009e2717a47894075849e01d2997c813265d33361cb8ccca50b0854942487b872621eaa4bc5eb07dd51fe303947ea883046ca2049d9841a2762986c0f126192d8e2918b62a8af17d4a2b52338bce48ca3bac3cb0ee94f7630193dca92b00f48bf539987924e62949c5892525498e2c39262a4c30eb49304b2f8e5a2cbaa49c3a124d94eb612993aca68b0e649a253158af24c5293cc20b24f147861ee91e092c708944b14919904624629a4c53b269144f62cd913ca9230ee41e0818f0705523e2f3896ea91b17b48bf52f98e5a4be2907c5f10eba10f4907548b8c0e182440653d78c1a4f5aa43c575290d522638c8306a90f12f4a42c1910aa9520e0338416a90307d40f781cea8ff193c2f785dea8fb183c20c547b80c60812a3cd0070596418aa30c603046d516e17182e103a151060fd81f9284b1b6415f532d842205d2597d32d02b6133428e49d98abe16a24ebc9d713b2177a591c20b042a0844597411d8a46047248ec91d12012c3e587852516454fbe15482dca72f1a3c2ef4985904626129c2c66510261a92242c0c30cfa1212993c09704e14b0e3f987fb0f954aae412876a86331e1c15883b106fe07d418c51638a7a3dc638487709ccf19f49fc4e65841a06c2721c2172681386e10681b2823b206c08e4dcf9ec6505478b42ad8d8a0ab25bac5990b36387c63f85631c452d8e40d821325864cea5adc2cf1da901560f981fb0c364e1402a84d716b62d8c74e8f650196048427481cf0c36032c7b881a70b360fe422e94251eb52d8e02a84e91df23c545ad805516c613fc2ad859d03e607ec5ba946109de073a5bac4ff0b3216742cd83f91c2a157c70b4b6380aa135c7784b5b88d601523f1c1051b9d01569c28ef50c3601540658e890fc6186c02a8ea909b63c54a1e8ee30bce3d5423183df1daa3bc47828eed044e13fc366810b0c8a4aaa5a3c8fd0971273e27f936a8fc7186c02a80cb1d1201547548ecb11220c2c76d8f150c364e1402a8ea909b63b2c448830b08c63bd440187f50ee63bc477694410a8611162768ef880ab015422240a785ca0af202ac0552482029a0b2c10502063c7a02ac165014e01b47718f150bce00fc8bf88dd1226238443788d711c603ec02a84ff0fc63bc40cf84d30a8e009c98694588fc704ac07f85471de11cfe2a487e31079015678a8f550b3a166c204852f0a5a003402a873f0e8204ac10689cf0abe128467d86211c85273e2ce89850b5624a442f80e716c5151e2ce859b0a131b4c26341659d96029c2ce859b02ca1b4c263801900ba4fba0b2c4451e2a059427f8ef082cb14240538ee3270a3c542f3803f22fe237448985990b3a059470b852b0a8e128472445478b3216743108cfc82cb04842f3803f22fe236441b806d02ca235c4718f5508120154279859d0a52188c40f85ab1252217c07385471c361c246c88589025231f22a3c12109e6128c2c485990b3a2dd45a3870902522d6a284d3850242156c27940a7a70a029c77a81691ce111169c28ef4814f4e1478a83ff0c3610fc77185e7007e45fc470884d10de235c76587f50b321674401859b0b3e2fd45fb8bf317f2273ca3c945b014e03fc08281031eca3c7c99386d50ee61c249cb40a788020f7c2c7812b018e20c41068181088a151c7338e7b1eca01dc28480a71105151e2c7850509fe39948b18546a8b716645fc859b17ee16745fa803f22fe238443786e309a61b4c2638f7101fe516aa3cc1210b3a166c2ad855f09e604ac36980ff098d51d636a8712a70b4e149f4c4e31dc54e868ee8130a70b4fa4a3d938528ea4e842f38f55007e04148bf88e111b221bc41b862728f204ac1a18130a8f74e14a3a93a10bce186c74480cb007604148bf88e110de51e4095833f026151e626f9458a70b3b6c3b094732709516674481a71df14e1676d84e71d5200fc2f3917f11c221bca3a876127423b2ca2c8105007e3a2476e946b270951de2fa89658caa515a484c90912c94e869d09475899a3bc2a38c4711e09497e40d925ea7434e842738ea9007e179c8bf88e110de04143b08ecb09be51cca38945985ca5162a39c2ef06b151c6a35946f8262) (ReplayFast.packedGroup 6 0xd1c19a8d26ac1f00e4a52560d85fe582e18582fca07340e47d38f9504a23e6a81cd60b04aa093c81c560ba052094c83d56098bd6179c863560785da13eab02c039230d48b6129922cac07235c8a68450a05b426481682531f3d580636186f0abff3e74846825320554956ae992551bd1542e71294c91bd5386e1068e1aa4ab2084a8592552b8d57f666d8cf12502309aafdc6072bf317bc31d55e587165792a00c81f280157de686920919c557d61ab82e1242557ce6798cef0a522e6aaf8c705255557be14b829eabdb41441299024abd7401c0b39076abcf00fc8c351bf8bd646fa6e3cdc718e555ae3fd87f30e1e55aaae0d5e718da34fc1ca8dc29a73570469c55e9903e490a92bc82124ae49b26e3cdc7072a350aaf3d5e707420e2c69955e7987e0e2463055e582fe46ca6e8c18102fe3742ab9c3372ae5564640f821324a134e6acc959098cf34e4624838918cd578e400860f2aa65512af0c21904222fe2aefc2192bbb08444ee550b8422082c5c354dfaa16537aaedc1810abe3992aecc82107b1575e6fb852717d5542ea858a9786922a5aa96c3b50ff61fcca9652b3a5664662aeac13f05fd574e40f9250aba314a46f4519d843234de41185ad233a226a632cd3718ca0e2462355cf90421a8280cc169203157363f988012b971c143b655c98e0a1dbaab7c8210d42494c9354d3987420e2c69c4d3787420e2c69b51fda42255bc8fe55c790421a92ae2cd510a522ec2ae1c3e707ca10faae0d5990422082c5c644c1898214faadfc11f09ed537ea6f89e6aa1b183ca864835906e20d21b1c81b0a463e2408e41e1a91207841b155bd8302470aaddd17d26c108e602b8238ab7304fc0ea55b7827e557a4a2c52712894a9e2ca8717232544e689c92a6ab6b07bc2d855b387220e4c63c4b438422081c5a14c718aba31c2ad8c2190b59508e40d87170a46508a205c057081510d62b88434897f200425f9396ab5f045427855ad83a613840e6550b952e0cc44e254df95ae0cbc55048079012201c4008321040a542ca6f55ab8722370a37ec6fd056a0bdaa85c809100e045ca8555a990420f52ad3c52915cd569640e83d49c9f0e346304c0d9c9e56946068c18ab4b14a42938e48981b148c60655a3a01a0b3c83455a18daa0af2acfc81b103a3802acec0d100d5566e260851aab33086410682131709565e6cd8d950aba364aacad2f9265153bea778d88aa8b183c20a533381a2055c0354dff98f2157c6ff5329a6524cca891d5512a892a0e54191231b320d244e04a8395062b5c1a189ccab270e1c1ce839f18d556465f5820718e525160a58944ab1f2bc4574852315c556365618a07073a2a1aac5c09501260812ac4c65904dd561e04e8204ab0b12c49a6558387d60f9427855818ae2154289cd1390f5155fe0a28320a2cf157c0c0916692c30fac9a68b1c908321044b0557d8a462f52261c57509852a5e4e68337152d55ee2ad84f8aaf3294c52885dea7271fcc400853d272555de303863aaaeb17342e986989cb704a41ce820707aa2334468887510fe396aab9c1490e32457aab8c33b1b3154b6387952c987730ec61b838b1a3530ee1ce8387187555b637d956caadf065c137556d8ff61fcc338956b8b0e1f2aab4c34926361ba411a515b83ea456aab3c3f909f555960238142aac7193c33a55618172557e2c481d4aabb08a4116831aaab71fec3f985870f9d396e72d8174a5c74d141cc817f25c512fe20684bea72f1a4c9cb555982421b8c27b4d6b98920e946b55557919a22cc16e5555875630f2261c4c329092516108894494970fac1f38a5b26c2292a4a2c129073a2512aa9c51b0a2e056420c555187d60f9c28b46df845a0fac36f85deaa9f26ec4de85deaa9b29a453585de94c7298453185deaa970ad418e5549a2d20d3aaa3c2cf20c555168a0851c897f14d425f8516aa8715dc2ab4e1b9c36169aaa0c3b30f9954fe04d826e91031de40c087a7110206c2a9ec8c1110925c61d1834912e152fe1a494beaa770e9462354fb8fe6200429b94fa8af715ec93b515fa2be1d1aa9cc36704d954de40d85acaa6b0ac48bb521382b60c828d7d2130b55386e8d78e1aaa67149468047ab92961eaaa98c1ed0aa95376a6e8e24aa5f158c1d294b8aa5b162c3e7469f84261a7aa95c12109f154a61588b90aa4f0ac45c8952583ea0c82a91c1492911548603c88451069547e1cd94c8a39b208c8e652b190364ac2a8ec7170a194ac610992b0aa37207c2d641ad840e06b40ba55198afe16c2a8bc8b906114ac699a8529256154561d38c74aa27043c0ae55118a5237b2a87c719066e1d2234fc81f0d3e16b2a86c40d0d311c4638883fb0bf1542e08d8204aa1312f429f440b8c0a102aa83c105097154160ad831eaa070ecc3e8524d925623ec2d285ad0ab6077492655018236537aa7fc20b29fb0e944b854fb8e0e1daa48bc917119553e63b4863ea9ef04a40b854f5a9c6155a0edc36705f505ee25e934c82ef05ec0ed81769cb707840d8487b902a21ea727ce5b183e149472754f38b1211daa78c367077953be5f683431c0d53b6032824a99972e94671832f199553ae1678ff6a99b0254a6654e98aee1f2aa73c19b0705469e03491a6a9970194a6554e580a24ef29ead3d51f554d6640e821126b1538e0cd8191077d538603385130835)) (q (ReplayFast.packedGroup 6 0x4fc60cd879106fd25b69f883d48e8b25b43a25581832a00c222bc4572b014a7e94f83d4adbb4b1c1ea528783364a1a3c4c7890f1a177ab6dc5ed29295b662f6923aadab165c2c985912da95b5e30487250bbd5b562998e36ada70a3c8d356c38b2e164cb6156d1834e23ccb67c91f0acd5b362648f7aad9700f447696b088a7165c2c980910c9a114a206c5970b2616542c88e41081a38dab64c5950b2237646ae83971c995b1e16a898692375ad448d96baad8b20ac390876a90a7214c8bf5179a71a238c8bc56c391ce238c47888d7089a000c8bf485390a614aab58c5970b265ac2b60c4d51d315afe0e492dca47745fc91d96bd8d86164c2ca84b4923b164c2ca86c32d76247425a56bb8b261644b5d56b98b26165436196b907ed5aee3ce8564ad7348ec25a56b7922623a2b5ac5970b261914225538d8b2e16549c656b3922614b2b58c08d08995abe91d96a8ad5b069cb54891d0acd5aae0d38566ad53164c2ca8105096d5a9e226891ba29a246a130c1ef0a31060e0298404811f45240478261030620c29dcc64508a101e601a8078a59b180c02888d727722234984450daa364b342864899844a22628e6c21923995a961e6872310195a7e034969ead470ed43e956a18c5e18a42ef569f8c2e1062b4ecb6f00e62ffab4dc7290a394c1e1b79306ad33172c2e1863cad2f1b6415d46db984e01cc5c346d78db61b5c40656958c1a092ab49c6d10d9e2032b48c209075a02a40d9568f8f0e0e0ab46c2152d170e8c89b518f8412463a796c137027a4872146c0cd05193cae7968f2b04095a2641192b28e372344495871aa567086495956878e3e1c742ef56858fbe1e92934c21524d148f610a80c3104219f491e56838e2e149c3a456818e4214dc3b5567f8c6a4f82b3ec21500e649a693480e6aa3b052c293951ca49f493caec56798c5a59e2b3dc81f0e3559e631991a8acef20943e55653884e594ab3ac349233159ce7df82cf1f9153aea75903ea953086ca5487c9039d59c6390851cacdf04ec05d81d4acdb1054aa2966b8c26203231bd48b0c6d00463618010acd308a414c5667894a599625382a48a1313ec28484f2acc7018c20b5661842a44dab2fc96d07a55976b2c965b9a3e34fc1cf8d56acb359646c183a31b3559661cd83a91bdd595e33e9254acab19f40994a5394a2294c0184de18b82172c33a4d1b9a363784692565380be0202b28c39f102e4fc498d530f8ca219d293fc58b0fa5230638787d291471c0c95543658c5e18a48d441d987120974410867f03b20a2c0ee81e3261d076645191b1118223241b281d924d5015602a8efe8267208493f83d2825b04cc002812ca807207ca0153bf8c0e4efa611c38d1845593e1a2832d17ad33466128ce707323342b26c81f102a3822b25c03722fd01d601b8074a37f198c8df4b43841e2d0aacfc8192b3d552e393954aaa470cdca91564980725232261c789098515ee3c2857aaa0b1cb4a8251a78c2e469a98ac78d262919061d986408a0f165c28352d18b264b42976d2ef25d944c6ae19130abd31a5c345829ea8fb57a4a8d4331866251f419a83471b4d51f66dc832d1bd91226244947cabf71aacafd56479c4a38842af8c82961f206c2d44b07960e2c3c4f24b07ac8e27742938b06ac8f14a429189d6ac8b3f3484756438c0e17cc31d56419f9e09e48224fcd9f9a09ec13b8fc69f9b57347e6563f9a1e33f42938ba28d33181c34c563d8abe379ab1dd24f07a158e60fa85549a2703ec68952c9a592235ab1bc5ed07dd58d627082fcac67069c098800f015508ee02b823a9a271ac4689552daa5a42f2b18c347183558beaad8dc6ac5b082cb11561bac363e92b15d5e12c4518463088246aa17542caec55d78a4a37e24b1cdad06662faa44cc64d1132258a922d5d71c051a9640f92450d490cc666d8cf306623312b14ccdb19e60d245cd5533aa662e9c2918b9eaa6714a4a995623ac525762768d5c7104208447688956ac270ac4908556b8d8a00f48c3555ba80e556caf64d139a2655aaafecd3f130a3542af8ccdb130a33baaf7cca7196a0cc4651522d994e2e4c1a48cb4a1a73ed486990e7245a43daae7d07d1f52093c81d55cd84f209ec821555b84f25872a03d4071f0154b682682791fad501e13c8f969b8f584c7d44d13a80e0ed41c28d13094657ec33186772bfa57bc81c4d139002128cafd8d132be254b4251955b2b9a5702632cc651b8d573640095ef2a4e0d5aaadd55b2b9a128cafd95ef2bfd556e2348d132ab557362518663296e19dcafe555b8f921f14b03550ba4a6573a689cd13280f1fec3f99406a96f336c65483a1184d344e2538d12a4ab58a49354d13876a0e1425195fb24aa5734af785210cc652dc81c86771a2634e4b114d139a26338c1a48ba4a96f198c25195fb0a4257bc92a83b5070a19dc81c94b72a1633841058c2eaa1753241068c24a80f11b4a035255a4aa1c3caad54b7ac4652da92ac4a30a420e141da84a70cc60c8c69c867724aa542ab14d2532b8d4e76048939cac4f319c6a25625a08a09d47e75623ac46574c6175623aba64a0467056219f02587e13a8f96ac3b3f6c1298fc4ac3743041299036ac17582c1ab5619820a585e2f683f4ac2b17b48644a35936e28d42928a38a15f42bc1299030ac2740ec12990c6a05f0144029902eac23) (q (ReplayFast.packedGroup 6 0x156c29083eb150e59fc54891e312f641d47ea9005118e05ac01e83f10a9223840c2939485b75e0c16d578585de0ba416d57838a4217642e383eb05de1c4c5698a8b2f0613fc83042db87ca416cbc082db1ff2415c9b491dda3ba0fc2bc1c3e720b95e061f59060aeff07ec406577d8bb2171c2c38712aee3072c0a1558d8d6e0a929fad3f50bb95566391831aa973063c1bd53f581f648128ecc84f229a19a2529c0c314a62a245658a70a2db0f941f5858109e1299e8b6855094a70304066899909362a224cbc3e7214600ac0178025003a294c2ee806d0bb2171c2ea85cf07d242ac07d84a1093e123c4cb8a6714c6295c10b967b08fa47622ffc99f14e91776bb885c70b9e17fc2ee8fa311ea42ec5198aab84a640d22ffcfa32ee20f9c1f5936115c617fc1f28aab27ea0d3451789d315e208440a5881d0e2e0f64466887512ce4cb4aac8746a7eb5dc483b8aab9466171c2e7825511ea42ea2ffd7711f462a1c2ff8a2f067228ca2ffc3eb07ca2aac37184f709e228bc2ad94b90bfe422457481cb0afe0f02555c3eb21660fa48558a8727ea28bc1c394b90a862aaaa5cca87073e17fcac68af30b0a2ba29fad0bf07d62a1c2ec85c707ca422451793f5024213cc2ad87c729721c4c5749349140e04a44e953f585be28cc459977d119a268c44d93f515d212b4576577d80e6274abbdc4ed08ed5de633f867d16025dde5658a7aa37746ec03d57758ff21fbc3b755c9904a5722bb9ca0b24f22c0a921c81f2cf619f4921577187ce0f9421f976f8d7a4b5abb6c543271108e63028238ac0702443269602aed72a949b08b12958700ac2ea826f113d28be561899f145e0a8abb4c21701c95d9e29d857d2ea15d3656b974d143928fe19f8343147d15b62b69748933f267c561c4a315855d96332867d0d495d56294852516025d5457a57638b2e275291bc14b0a4a48da555c3e907d62aac9438ae4aec3207c0c081292e795d7e1f383eb0292052cbaeca9f2eb74d8458457598cca1ea2babd757164a207c59457579032206c59057558a6e2b4aba9cdc72c361e8caff4a058bb2171c1f283eb09e62814278574dae9a2c9aba8c02f07ca00741f584f309e21c240a1574f93fa4d84506574d8abe2c72ba5c52513695d261f483eb27995d1e3bd91f6ab0719f4ae94adb962e2ad41cc888095af2b5c2b08563162d2b5e50a855d14212b4e3909550959f04fc27c4ac784f64b124cfc99f145f12845614a05827e1c4a4e6c4f109e61c3c0a1456f8ade5d024cfca2f15962b1c569899f15ae2b6c4e68a05159d2b5e4cf89cd15a62b2c563867d01862b5c567cacf093e2b0a56bc217103e039c42f886112522554b3d91d50d4e14842ad862115ae1c0cac1574587d20fac3c285770aa1390e2bc974095971a5cba24a058186085c073885f1252475472193030ab62b2cba08a04ae8b0f9c1f480df09195d0e0fa81ef03a127364cf89cd00e628baba0c19125dd4a3e962928f25691f5606f87d4ac7f48b4b1f41db83b60bfaa9ac34d2a691ef63de900f059a3fe23dec2cb05ae41aa3d9c7bd0f662032b9fcd950a522f0a89cc3992271538ea71837123b521ee613887b19a55cf6106855f235d47de2b1820d23ed5cee04f845aa717184c390938a99870cec1948cc2a5db15c497647ab8ac653f41d287ab11955ce6327865110195cde2948149066e4caab9ac34319755cce391934aae6320943b9563f972632c46538c21196a32dc294952ea74b170c9d255d797da575c7004bd997b258fc19783291b11566e390959aae5f20043f98772ac13582484d85e321315cb637a87010bbd5cae85d873b217d58fe5e5832517d954ce1e780d7013e08126bcd5332c7d2f666bc8bd9067636bab94c1c72ac95c9e3918320ae4b1c8428d48ab91560abab91c6c5055d18962f386030c495c8683d873920fd5c7e7ed81a720154e8608193a0ae3b08342af85aaaa6f5b9cb405231842e54da8e8d1d10d4104b6918812cae3732a45ab80731761484e3969212a3d747aca47538f80a2093c9c756b381fe13f426355bb890e5a7aad9d6b311d1221635e863e821b0434442558590da04b2285d5850a154b2eadd9176a39708342af91cb25961522ac9c7030f954dd69ba95932b66317ab8cc5cd0b8a18f295cc59d25714dee36c82c0898b1b0c082937a832b06542628552ae2f0da416053c7851e4f1c4905715878e05244325713902e06042b091b2a6230e2c936817f262152666f0919a8727091c12285cb293107861c981e0ae231634b51558784d6026cac3570f8e0a1dc2a89d51304094b6696c80aaae1b09ec7e556158bce5852b85c5cb0b8618e2b34c22b2cd1469e97c91a72a095c26391831cac83590484d5707879e5c1614f84a905395c0e1978bb6ae030f2c1e682e3057149663ae9258adff084410a8b3aa4570fbc9158986adfb0894045883087e702a41f956fb8b3a167c21096e2adf30fe431d56f7a87e13c28d2c60d0d7a4692b7ac6bd095d5bce2e696f1894618eab77c5ef0d6a19d2b42c8170cca5a1409948af8d8612ea16dc03f1ff1078619582a90ef61ba40f088af05b5078645a88bf03c15bb62b1820d25ed546629d9518add71c8428b56e98d7a1dcab73c7070dee177ab72c2e922ed5b8e3058414ab030664ac056e1897a154a071c0e316e15b7e3d3929d2b49) (ReplayFast.packedGroup 6 0x4b1c4194505874a0f941f5870909ee0bdc090832310664b1ca7f41a18ab614842c5858116262c240d08401151628bc1cf91c483432c242ec85c70baa173c0d0410da02a043428290128343068458845bb8b12161c50e4505821a15f42c4974b142914062c68a14880304fc3848c76821b15f408684010a46149c4ef4401821a405416ec5d90b8e17542e781b18afa2c240d0c52913ad0616495971c821b15f480a855b0a420fa41f582dd021a2c24582820d250e15cc5578b130ef64d1440a839925c622fc090897318ee1b8c3d3410d85ba061452d810d07d6068427f8fd483430f9c7e8410d836204341f483eb034213fc85441a187ce0fa484f410d834a0f9c08684ff034213b480041a189fe0f941f39093011a0f9c01e83f111ae23748a6893b08a216d42dd90a7230e0eac375410d87ce0fac28084ed214202340d281a1041a0fac282810d0756100401e83f1216e235c8c3914d285510061f283eb212904361f283eb212a02342ca83db07d600f41f888d711ba453449d8451089a16d42dd85bd080211f437588311ed60432280c1a507d640120d8c3e707d6405c046873f007a0fc446b88dd229a23f449d8451277216d42dd86490c9606c4236910e836308342ca855b09fe140425d8f33020a04240d8901d10f213b449a9107102a1baa39fc3e507ce0fac39f4a5b8ae22c5a39fd0ff09fe43f216ed015030a156c8848a5b16122bec51782dd09262c841058acb14f20f240c08821226e1cfc06084951359296e80a855b145e2a4452d91c4952340548848a2f0a4a440c54889d5159626fa548c5250ab6148454891052aae275496880d513214b461f383e9091a20049a58323130944162ad91c48e7f164c1f383eb11a223240f5873f0a064412548c0c110460f0c10681810b262a4441e89232e392a4628185051521440e106855b2b1e2c0424d8acb136229ec060934107864b448815109a02a06142ad8587221228bc290967f162646be1d28823041a06048d785ab0242249463b894b0dc621f2b3fc525238a555e1d289e8a2130f9c5848b27145e0f0c10583a5202e440c968847d2105440e468927885bb17642e385d50b9e0b7280bc3e707d20fac88184ff2211296e1d08a5aa02b14841f383e907d64d84aa8851915a61c543fc8801028a07d40fe8559091a537c5088307117622d4464901513ce2c6c58090171432081c0c0939914f6267ca7f93418b0e2cb280bc52115a60f9c1f5851907d255440fa87f90ab22c6c4f38715028a284418388bb1256405c2c18b24a02f084c2c59341165940561f383eb26c2148456994df202a14a480b91e38b1226d280bc5210a520f9c1f5851903fa0fa4aa88801091a27540fa87f90ab2276c38a814514220c1c45a88c9117608340c093991d9a26fa80ac57d0a42554438a83e707d64d84569851929be05145088307116a232445d81fd07d2200424681f50ff215644ef8b1715f6162450a820703023b349cc8a789d9b3b344cf4a118a420f9c1f58ad326c2271455085290afa2a7a4bed5a505bb0e8453141858a420f941f5818505860b74569978112fa1f1c27b497d8bb2171c1f283eb0e2613da16ec185058614842ec85c705ba1cbc4be8c770f8e1c4a4bec18505865e0216ec185058600bc00e977105b920ce1f483eb242e20cc5579287160920ce105818103610b760c288330a4231dc37187c705b921f63bc88170f4d0b7619182c3070a156c517896d11020b742c0897b10fa27a42928b2692f7276c2928b1692db0fa41f592870aea0eea43ec55b0a824fcc3bc82dd2ca216044ef42dd92da28744f48b1d0252060416e887d260925b64b687791422276c094955729fd25b640b96510f4e26d44be88d329fd22062ec85c70baa173c4eb8b0516261de4b284833830a0b0c29085d9005e162444082bd10662c44b9983c090671764161802f057e0d9c1ad82c312da0f941f39093208e3f4441990a50f920f024b6c3e507d613fc84a8fd5209620cc23690b4910325ec2ea85cf1102171c2ec89d69103061416185210bb2171cbc08c770dc61f1c389896d0b12149416197810a42220480a81292f0d40561f383eb202e13fc80a488185865e0463b85d90f8e1b8c2ad802f07d20fac15f9287110204a450891e3143922061f583e90bb20b0c01782bf250e5e0463b85c70f8e1c4c15e87230dc60e142ad857d142a2c5c5938ae9040e2204b3f881316415e06017801d2ee125b60c282c30ab614842ec802f07d20fac4b682bd057e5ccc9438b13160a478e3bc9651145d25b60c2896d20271624506496d858600bc00e819f0252050c809833f146d06160c2896d03965e0c173906b12da072c8f197832f0a17542e785c70bb2275cbc482e707ca416c2f697810d861bbc8c38959000a2d1abc4c5290afa2c22bc2c96d03965e0c17682e72f095e1e2be8a14af0b148456983e707d64d84a6f9056af0700bc00e8142a3c700744bd82e7108d29c61e183c9133e29c2548c3e707d6428239fc9150b2a13fc282873e92f70f9cbc084ff20b925b60c2852118ed0b6e05491b2830b0e142ad85d9005e171c1f483eb0dc61f1c27697850e262a4c16d82bd057e4a1c5468779030a0c8c4e08a2f102e08444b641858a422b4c54583e7030a13fc838900102d627020c2c3eb07d24a1c546838507ca425454987790e46))))) (q (q (q (ReplayFast.packedGroup 6 0x4341f483eb0e7e1544ba68a2f2b3248644938925125e259c4a588d30fd6286458d83a510f91fae08687eb136a22c41a487468fd70e94a7e887d0692276a39fc5a10fd64bbcba686e30eee05c439f89f4916f1c5c38c8a4a91630f9c1f587170e325d3a3f5c7fb0eee1fe440a859107ce0fa41f5817d03ea07dc28f848d0fd6158c4da8a1913ee28345058213079222060a5871711011fae1f387f907d607d428f87770dc604340b88a2f24320e9449389b5143228344b38349023908d637187eb102a16842c8810d07ce0fa41f5856315ae26d450c928725de15441098a0102fa07d40fb87f90eee1fec1e2848d0a3e282c506814b0e2e22044fb899f12e20d2411a48818d0a3bea3f5ca2f021a0fa41f582190746486497b8925125e1ddc3bc894b11a6154445889da8b4b04342ad84df132e169451742dd8dc6162416e45a58746482216ed74105ba15743f58b1b13b628bc1d194be85bb205408688810b4a5d0440a8925125e252c46982dd042628bc458c3a312e221f458d42ddae82276c3bc82dd0f4d220640a810d0bb2171c2ea85cf2a9e29ac10985a9125e234cb3a8a2e8fd75d042ae8a5e860f0d2451742dd874628ba0b8c10d2dda4bdc10989b4821b00bc1f2801d07ce0fa41f58521021a05c49b095510a322b4c3f887f903de16c42a884f109e6048416e81430e1e0bc4ba694df20f10b761f58521021a0f940b884f315a604fc502852102e22b4c1f383eb26c204342ec802f07ca0af427886410dc62f343f5852107ce0fac0b8851903de0434aa887f10b6220041f481fd091a0b743fc8551028a1c5456993611102279c5508b1b1b322aec109818905520c1c45d88b7273222c453d93ef070e267a440c7eb0a420f9c1f581710a3207bc08695510fe216c440083e903fa123416e85970ff215440a2871526c214a440d89c513b627044e483c70efe0aa4a4488b7117222c449b93ef0d0a0e1c419c99f137d1fae29083e707d605c428c81ef021a55443f885b1028a2b4c9b085d9005e171c2ea83e50b9e00744ef8b25153e0cdc27884f30dc6048444887eb164e1c3c0a18a8f0c822ad41549489116e22c49f7838f14c51fae08683eb07ca14840b883e70a3207bcaa887f10b62277c5698b2509e24d84279889102421b8c1f487f90aa207d42ec85c70f2a2044502974d0e262854179820706fe2b6a282c9b309362c0a280c0a5252905c608685210a0205c458485050b0a4d1c5024505821a14842808171145e17542e785c70bb2275c01783e5003a0fac50684f109e65d440a18b110e1e0bc4179834916260e948364171821a14840b897510a0a100429387a9893e2bc2200c49f13a505c6086852102e214142c28a0482e328bc086852107ca0fac27884f326921004381812113be2a3c593814b04224c6c19d8ae9119a21d40b8806d2b86128c250848f0c3626b459093fd05b91406086852107ca0fac2d084f10dc61ea429285012ea21c0c384974113d227044bd855d102a28bc10c839f25e221f23d4c10d07d60f9429084f10dc617642e385d50b9e275c2948b112ea21c0c384974116262a2c582855d110228ba282c9df0a4e2c92280c5230a4a279a16ecafb2eaa27520d0c3a52e250436237810c81ab03542464185902e49a2086c10d09420614280857d15d21284086c57d0342043416e850515d11cfe1d28a2e8a0b15f40d0810d05ba128c24789ad15f61fac2be85050186192c2ec85c70baa173c9738a628c930f0c1e4899f14f10b760c2855b0a420f941f38501087e128c247806d05ba085c8ea8929125e217c46980e70186030432485870b125dcc4cf45018a4a274a0d0c57d030a2c8429289e2821b15f430d81a10e7e25b44a7894b08da20cc2be8a79021a0a9c2ec85c7005617542e78a6304de1ea4b228a11164e14048fe8395156928461d68ccd142a52e455a47a98ab60fa41f583850b0e2c9c332927d0f522c5c9438ab492db192c353883390261fae2c38b268e7f15f40d085c70b9e1cfcb7889ac8e7f267c5658afb0c364ff491e816f13bd192e33e867f0a072bec5658a788343186c0c2855b03420b7410b91d512464fe433f8e670a06192456585891415140e2ad94030cfe140c3248acb0ae22bda324ca77091e29d2281c67f0cee1fac3ef85950ab614841f383e90302472c281883d017e12342c38b0314ee46bc4cf42dd8a4a26420d0c5c70b9e5bc20c2c52103422b4c0c2857d05ba478c29485058b12285216ec589143106161f385212aa220041f483eb0a3207f424681f50ff2156450883c70e2a2b4c2c3857d05ba141425097570c922c9458d8b2d16525de42c88779030a24e2324c20707ce0fa424683c70a520cdc58b8afb16422c9c2c981810cfa1de4a6a8935019a23247668a788a0b2ba42948af085bb277c4f389db13aa5d8c4f489d310361de4250971d13c64cc449141b18b0228620d0c5d90b8e17542e781a103622c420d0c1a116121604bb341a18a4204340d08587070a156c2ec85c70baa0f942e783eb145e0b74384840109ee2834090883313ae46b44659249146d0b76517821916260e142ad83e507d62a2c4b68b0511021b8c16482cf09ee4d740e588d1141a21fcaed41a183420b7458841a183422834086855b0a4228bc28285871625141615385d90b8e17542e783a50a0a2a2c4eb81292636) (ReplayFast.packedGroup 6 0x156c2c09219164d031e2ec85c700561c4c017801d145e2a0c0d780c71b3227041088971119a234443a892b03622a3c0d9814318ee08d629c8a86836704341f283eb0b0245b427c8533024208d454541b1821a48642ae952f151a390c4fc40c7805628bc40b8a83018e171c2ec8713021a06cc4f3931b119a234443a892b046e28640d88e43164a2c6c2ae9218846f043401783e5003a0fac0cf8e5b028655ea0d8c10d07ca0fac50c81b122da13e42998121162208d60a5932c8367205c08681b3046a597ca6b42358bb2171c2ea85cf07ce0fac38b871913ae4d844e241b38dd2205c08683e507d64c6cab488cd0fba22ccb28855b09f2048416f41af902e04342ec85c70baa173c52389bd2a9a22dcab4418782e228fc51341718192279c1a089c081930cfc1a58d98818f28bc1cf83a3148d013e40a871b2d1900ae02780c702e2013c063802b142a1a6c2c480c882e70f9c1f587170e325d72064c04f018e00ac50a813f15d22c843258b27164a204432489df021a0f941f58a052e8213e429a8b170dc62c240d987790e2e24dc4b383070e8d031e253810d018e14e490285dc818f00ac503810d004a007403f85dd0a66031c252818707ca0fac2b7813f0b02032427c8173035e083c24889a6835f12444ea41879026204459441738ade03241f383e9035e05cc0fb81870cee123456f41878ade03240c389a3018229d45658ade843b26c458080c12eed061e2b781af046a06cc0c38af10e2e2b8a0b9c6e3043a07440b983851196252c3d2849115fe199452b4235878628ba0d9c5950b262c120d7c77915c9061e2b780c9043a24d4464817302fa464c24889d502962bd20b9c1d1145e0e1489b40c98b2e274c5788aed15c6268c572814b10221c5c33e80c3041e1de406489392326243447d933b0a8a120a064c3c3079217fa063c02b143a1604502853915e500ae027802b164e127c579402b809e00ac4ef8b2502e626b40638a79092a2bec06686850191031e0b989ad1022081cbaf898d021a0f6c1f383e907d62b2c4cf8afb074a0d240808597119a234446488cb10ea21fc463894b265a048c093829b1642192c06481e3018e213c0c38b17250e15c42a88ab525de1fe49ad81f50a3e1c5c58441878ac2152c93e81b30cca4f120b9c0c50192192c0b8cb2109422ba2080c34929fd032640882072ebe19241f383e907d6032458b857125de15440be81f50ff21ddc28f92a71611032640882072ebe19241f383eb0b261de40c081eb29aa24e454f87172eb5031606180c10a0500ae0cf802b003a031425380bc818b171c2ea80c5094a19d2062c3e507d215f423b404f818a013c0868563102a08342d4892f11a649e4517404f82e20f941f5804f020226d2027c17107ca0fac02781011431013e0278875124e534a027c0c502e20b0c1f283e707d6013c9b081730202084c40a810d07b60f941f58989116228340a5932b02ea048401b84f90ab616a449389231216259c47b951d267603243a387490c02014c08286e722d6219c47188fd111620c449f88af0892031c340848282e705c41a589ed07ca0fac080404f952e084c40a810d07ca0fac0b984f90ab616a44938967009e5cdc2c489fc82e70434090813f02ea05244fe404f842620542c882c3021a0f6c1f283eb1172013c064817302921c64a91950f266a05d43a3822702061794129860300a2048401b916b09f2219c2ad888d1152222c2d49461030e248c341935a82e70f941f589fd020304fc2c484f881931b1c3728746809f22e4485810d00da177410982c32676013c0ba8149035d013e086806d0bba084c40a859107ca0fac090803709f2156c2d48923125e013c080813110ce22a40b980c90312061c0d7ca9b0a6a2a620c3c7192a465c8c3a3417387b60fa41f592870aea28044c489fd030e507499a404f922a156c01b810d07d20fac91a80c9250e15d450088b113fa4d6c3a495232e2a4cd414485fd0206013c1298237026221b444740c9821a01b42ee8b050a6a2b92062c0c50b760fa41f580c9030205fc58e9287157d032608689e904262cb440d80c50ab616a449788d3124605c4064812118ee05cc29a8af282e727a42d28b2d042616842c8853f02e629f4b3a899e82e70f2441e80c1019a1412064c10d0426206c2ad85a9124a46b449388750b4a05d40b98e6506460cdc0368385154a177427082f9056229bc1ca8abe818b27a42d28b2d1036084c4c781710b2204341ed83e507ce0fac27c8121027e2874a698927124a21d448591ad046a0b740d7847f02ea05cc1a4834b066e00d44cf8aa514fa4d841e48b1322ce4cec06280c1019212cca9045a587ce0fac0a581492ed511fe11a83e707d20fac58e896125de154455f81f503ee1fe43bb87fb078a485c28f848d133e2c4c581888114f90b7650e823529a6249c4858923103616842c883e707d20fac2af974d12c24bbc2a88abf03ea07dc3fc87770ff60f1428f848d16262c0c38b951d238611fc49a423582fa06049778b1c82e305c459689e90dc60b744b582350696290a16ec92b29a508d640d810d07ce0fac3a3811d0e325daa0b8c6e305ba169411a873f133e1fac4fa810d07d20fac1d2952f0ac605c41a487770ef215444ed47eb87d20fac50c83a50ac605c43bb87790aa22c6a39fc2dd0b4a08d440a86e30b42)) (q (ReplayFast.packedGroup 6 0x1606116822b06f60df40fb87fb2cd115fe114856fac3a3e022b6c67d2c59152e1a2967c8a73037c34b9668896712cc29c8a728a8b19f4ae3453989460a8a28fc589027e559a282c67d04324952281c0f90179140605295e482ef04a403981768967128453944ab90265d6210fc19b043d120e12e867f129a1a82066c207268a158c46292e3125605ac066447f803a14f438187f92cf24aaa224c65d288d100610c83eb8cfa00aa1f4c5372ce10f9eb4189092a390f96147829e87b72f2c3328bce80b71d343ac880c80b34ebc079917300b601648bd43d59c5232042b08e1e85bb00fc16e430790021fcc3b542f98e3e186216ed3ff22fd0a262b1898484c300743c5878f2d4108de106820b04122d9210fc22d04561e441c1418796460f42015c82127f50076517801d043e00ac29e8186846b0844927932c830f087c0c3802a821b1284152401d803a0434b44421f821a4fd210ec825043e54620a7c81f0049007600e8401029e00744e984a1003a04344dc89df1322278cb3d8217103e24a48d08951137e2b2c4ea80250cfa4b7a0a7c01d029e26e44e2832d145d053e00e814f0956274a0a7ca2f003a274c015801d0646126c4dc814f067218d48b189c0829f00ac391801d064604342ec85c70baa173c4dc89df13aa278c19c8823043219f44e0951b1a6e24a44a886a70c3601fc4f483a32a9d007600e821d145d00760a780fb240a00740a7c02b021a14f42ee407f904a572a012c0c3029d007651982350542486c012801d00fe0c8c35e9038846b267c10ec345146506cea038fa883631fec3e741af90560a8a0c3c53b15d105ce3c383b10b0e24b20a1c723063d033640a85a8818b00e48dd402f8ff21f3a015ca2f018a17642e385d50b9e00ac066954c805703140158143005e2c920a1c143018a061c10e8172830f03140a189b10186061c0b98b24830f03143d4402f805e14e45784173878603144f3802b2e8a2c6c08683e707d6208ca6494df15064d840d88b112b7a28620a1c0c5094e2c9406285d90b8e17542e7954d018a279c109810d145e208cad880cd1b95048e09495da819b0314015839b074236640d88a18818f23f49b540c587ce0fac0639361019a031440d810d145e537c95940c7819a0314063802b021a17642e385d50b9e275c09181430bba14fc58682131036534c494885f12a20f941f485870946123c4d48af5018603942809336828717542e780c70b8e17644eb80cd018a00ac08683e507d601b4a69892710ea50e42c384f309e20484387817706862a2a091c123004a007425091748247033408685dd094214fa066c0c7005620a42bf80cd005e14e4571402f8afe00bc1f2801d07d616144e640cd87ce0fac29982610b610316063802b021a0f9c1f5817316124d8454f89df066e031406697571642192c0a18a15024621dc4b587490c4228ea091c9df040e0f9c1f59361153e0524015810d07ca05d40908129151e1c3c0914143953e5d1458b85930c9205cc2ec802f03622a3c15e8641156a1dfc15487ed117a548a066c0cd042228ba066c49d15f60cdc0a49745162e164c3248143053629e4066883d0302062450a8ac31569050e0b988c902862ad40c38a1503622a3c5178387035d061e517838b2b49050e2ec85c70baa173c0a18a1512fa28ba0a1c58b076606ca062c9df07ce0fac9b08a9f066e0524ba28b17021a26b410780c510e205e4574806d0a6a1772062c9ad018a164c32488b5107a050ca448189054e190455a41718b1613e2063c4fd005605c417c80c713821c3c11a89df030e00ac1f283eb0b0e13c4251853e830f26d44c881870bb2171c2ea85cf0511061e4c8810d2e8a276c4da81871252217c10685d90b8e17542e7925f2a9e4ab41d08832846b031c0b889c100561c3c1f283eb0afe0b742784187903627620a1ca150c9226b40c080c51079031e0638875119a0c1c517881d1dbd031e086802b018e1c3c0a583e507d60c1c517932d0242048a093c4a70a7d048e2c384f8818f052c17c817109fa00acba2810d005e0074538814313f2031c54683d5133208d4547853f1036294c8b340c782e20be400e802f028627e438b814b040e08d427e83d50a7e2a3c5b1881b131629c40158795021a0f6c24d8a89030e031c11b83632846049c09185730d86179454686f12986459a1eac3e507d631dcbbe84f2846b13f4015802f07ca15b42bf82350a110be60b8802b03622704541802b0362162c11b8a8f046a161211bc14b021a0f941f5881b04260d8c9a786e32a5506c62c583e507d61c3c5674171858606c40b889df150628bc08685d90b8e17542e7951f2a9d05c60b881b100560b742c24171836200ac11b82c3005e0f9400e83eb028626d427984f90dc605c44ef82dd8a72274a0b8d74913b60b0c086881b13b2249c4b3811d02e226e2144c0a92a9d08de2c3802a8363052c1a1871700560434517881d042225140d781b125a506ce41387870ce21f420d8c34310ea259c0ba82d70e8d06be108881d068604341f283eb07aa454c46688d10242259c49587470dc613e42ad858b0afe486450a40c7821a0f941f5881b0426457c0ba86e310ea13e4493855b161d00ae0638a6f0056031c5498b2d13d20d0c2d285d90b8e1c4c08683e507d628bc40e823704220e6c50e83d522a62344090892b09f2) (q (ReplayFast.packedGroup 6 0x97486c821f08da436a10fc02505060a74115828d01723f320ecc1d90b4a422a0ecc571051a12cc2d2817d043e00945018a0f13fe1de412e931303b2230c45f8a17114a232495a84ad05371274504421f82fa169414680250456087c3208ab0843f05f42d284b3051a00940c0821f154e097495488c5118622fc43f88a512e65a44255899d15a2127495a8ac4843f06042d284b3051a08ac40b820b0d8e46ca0bec5a509660a34116822b043e0dec14d818f0d9205f454e89fb04161584b8986c7ab9a4a820bec71b045a08ac1bd818f043e12cc0be84a70dce158c365417d845a08ac1bd818f0e32029401286c90966205c0be85a5045246cc36389ea8e330a3411585a50b92175c38c471b851a08b4115837b031e16942e480290bae006c05e8719a81e5912373ca0f0aba284a365c56116291b2614d8a950b4a00941148a2d0d8f08c481545a589660a34116822b07460eb42d294b9140512ce146822d04562b64259838907422af4a5c8a1a89670a34012822b148212cc1188aa305362af4320c25d208514e62b09304895b205cb30927913250e36aef8acd0426272a1afc02505060a72146c4ad0a7200941418a4f14da28845268a61071a086444d88d1119246c430e829d06be0a34320435fa36200941af86a1a56a190624e8a5486bf08b4320835f20b11a0e38a957e8c9344dc44d95dc895b0094141861d095a0a72320c025079208b41148231050a29249098a591376165497e461d804a16ee141829e817f204c05f453994da08b4115837b031e27c429c83a5149d14e60128539096616061188a208a730a6c52444b3845240aa14dc22d045208ac1be837b0ff25492072c25d14d102fe8e8927c810308ac8214025acce009456680bf2cce12cc29c802515f2008c114801b0c3a0a6c35e89ab1472030c10a8581014a0394250885f0102233c81c832307a116063209667004a08a4259861d053628e435e8581004608ac00d85bb2ab51906b338025045212cc30e829b14721af435b8023003616ec6e3461dacce009458f82a501f603e451c95dd1042599c2598539004a2be433e8581017e08a4115926b24aa233caad89510c911606b33802514c102fe012966709660e142c08ab3159a0e245304025896600940699669017e0e142c0861d149e2a9c2d2838f1a262a0230ec61d07120e8c1cd8abd1a2629fa30eca4d071a0e1c5368d13148902fe01285db0b92175c2e880bf0b9f128cabc40bf804a02fc2518ac0817f12cc012889b119e25444118219017e034cb34867701f203ec14d861d0d4e173a30ec677045208ac30d955b24aa173e2518aea817f00942518a30804b009434180be804b173c2598539045a008c114801b004a01f430e9039064653244ce8ac51396085c039918310ba21d40bc814902962a549098ac88c3b173c012861b0d7a46742e784b30a722674562924315a115fe1279034804b173c36384b3070a160401285cf0b2214e44ce8ac5154e085c06183c50afe2b4440f967b0cfa248c494925111ee217c4a88ac70c3915fe25983850b022a9c1e7822d005208a4115868d0d6e0a6435e8a4f0b4a07dc0f88203071e2a0438282fd0fa64b54b5f857e804b173c2598539045208ac36486a10d061b2c4ce8ac515aa085c40d92311252217c52780250c824b12365c6a10d06173c363c219104616b449788d30d8e4662341c4b3070a16043418a2c8d431b243508a2d147a52fc4db46c98b92174435e86388d43173c259853904521a8481c8323299226745628ad5103648c449489511582491c2508ad08d43008c00d807c8aff08a4115857e829f083c039814e8aff15fcb10864184ea57b22e7c0bf096608b401182290456006c91385cf10461a84364807d0d961a3414c86bd03fa190481c46c9896602fc2e786a11046489c0118229003601f436490390d7a1b2e2598539135e2bf438c89e08d93599c36485cf096602fc1c285810bb617242eb85d106ae1b2c4e383892a9d1b2e25980bf0b9e1a8441192270a4214e429286cb0dce26bc57e87198186152a373c6bd0dcb1c24b6246cb95c2128458546c98bb608b42e485d70452174490986c9069a2c1a364c22d0452484c2ed85c90bae1744aac8b068d8f08b41148323068a0d1c19689c32ab227922e7d227096602fc1c28581154e2b4452785cf0b4a0e3c5408229045612cc346829903e207dc2c694048d430e142c0868394560e2451040bf854a02fc2508ac08d031c0c3b8464b903e19f443192c4817f02fc15246498c361a9a30ec0e7045a08a4115867d090a4cdc93986a707be186c2f1861d04a657b481388990d921b2c49a45bb8942020205fc229045612cc3468299017e208c2dd80a5250612844d045bb896608a4115868d053202fc32586bd0d6e226c4688861043214e42dd89a514aa039c036962e8b77192c35e86b71136234443082190046006c3249183132a01f42dd464b894228c2324c06d0bb617242eb82290ba208ac6e3955b094255e2320c34f2e4e0d622ffd68f076d17f606192688bbb19f4b11450195a2208c5958ab714ca17242eb867504560ef450b96450ac614022ecc13f039d175610883450055173e1c285810b8e293c5018395154d171e2e389f1071629322e3c389074227fa2ddc22b036516a625282a48b4b293c56c8397154d16161a386210055) (ReplayFast.packedGroup 6 0x150c7b2498b80a23c524c4c14b26a10d8e109834306c525f6754897b96b63c224bad6f709f525ce02880531e2925c62f28f0892db161c3818d3a92d7393c636496185de5b924a6c59b1a261c1441287850f9620344a2c66f0ce61cfa49fc93f180e148c600493f8a4a509a49cce0b0a4a2fca49bc1132e5120ee2f6879d10760fda392c72502aa1462496c5f10ebe51d248bc0a922852436390876e921340fc13c906891d709e48654539830214e2463d6810fde521a462c81f0d4d230e2b08858914b15e40c888a4917b17bc33a48bb80ce51ea45bc6330c5a173a45ac0a9250522c610d80b90b12229e3a481ce914b086c8e748a1a412337a44dc92f11a659d244cc22f23fe183402a4881a1220b3c82c40dd81ba00c243ec3a1238921de2c387d290e3166c2bb91611a762032431c55d19d915ce25e930b0ae6456a365c6cb269521660c09235122e53fa365c8a30e06471c36592c28e4b145c97c87250579101e4758406907b1744306860b00d600c2419d2cb2d3e5412414c8010fe61db23f6c56b0a6616c40f7930a8fd700dc772460f8c1e59aa00ec01d2e591f6600e95368f530074b734789803a1e223cdc01d2dad1e3e00e95808eff00747964759803a46d23a4c01d25811d1e00e967886cb00741b2473f803a5a1a38dc01d25151c6600e96a0897f007425f46e7803a4e5a365c01d28fd1b2600e93568d8f007499c46a1803a47a234fc01d23711a1600e8f908d0700744ba4649803a4722320c01d2351187600e913e8bbf00748a04031803a00c22e7c01d0bbd171e5e38d988b7759cc7ef429d9f8a09e48124285804a0a0c142829c8b4b57b47cb4583807a0fc22c0c70905f5140e0fc977e8a0314dc0ae44ab872e12aa259c24f259912b63c294e8893b17c49df44358a6e566a1bdc8232b610d8608d971686bf1e14aa1430584325bfa14fc8232c990a6e1d89612851b025c983428b82265c02143c01d0506009490e4281878e535212ec03b2c65087e21a84fa83d719f434f417d865e4d62072c34329b102062f58666803708ac01281eb0036097410f861d0d6e591405280f9094a128424989a115ce4a3c56e401b8c3a07ac10f801b02fa00941e4822d0452163433880e501024aec2c98189050a26540608217050202941438a550d0a4b144418859028a46c445f832112fe465c1828a48850f124c30e428182fa006c30e88270ce2468c01485d70502124c22d42818c3a05f43388280850b12a430e421f843e0d7c2ed85c90bae17442e74281803605f42c681d5257a1f4a10fc1eb071e0d7c251801b017256dc54241eb86be08b4115817d2422128c55440e582fa209c00d867123462972040c4a514c1006e04084a703d6009414182a101ca00a400d89f1017a12720f5c22d045605f490880e50b8e280a072c081094e0394116822b02fa4844014801b132a266c05e821e81cb0a14070822d045605f4908802900360a3405e80e506f62932072c28b050e0a1414081810b26009410480c1045a08ac0be921107920a6c41e81eb01ca232445388c5149259841e891970fb20c0c4bf429b845a08a414d8a49242629640a589ba853705244dd428181c200a400d80bd05010a2e146828701c20204014801b017a05f414d828105162972140c209004a030411580a91f9a0a0214dc17d045a08ac9088ab105171adc14d40e5804a03041e4822d045220f40f588c9114e59841e887d9103a0c8c145955901ca2ae214dc829255d0a368c58024850f0384116822b02fa48445538029003602f410f8a4e850b0a141c58395149d0a16116822b02fa48442e38aa683b31c8c451417f8e060d62040c1d9010208b4115817d2422171c527408183b229844f8820d045a08ac0be9211149a05fc040822d045605f49088a4d20b20d84012822920560a14143828d1492293c2c88025079208b411488231136234446481eb0d0624d2146c5810049076604081d9004a09740148229003640ac1438503045a08ac0be921113fe3f34b228671156e4a0455341d9845a08ac0be9211004a09744ff83a1154d0206040822d045605f490880250506293c530829d053e171c4118649119246c43504081845a08ac0be9211004a02045598aa70b8e076444d88c923624ad424a8aac81030a341ca8080851b0a3450980250b7608b4115817d2422009450185c7113623248d892b505350a36115817d004a00a400d80bd1f9a087c5098993051a285c338822b20a512760be822b06f719c4b22428d8cfe207c45091d2843f05f4012828304560e54b2286710541076600d8029017a08b4115817d2422009414185c7289259120bec02505060a74253821f03b205f4259828d004a12b4280825d06f61272280c9ff0ac62aca256ca030ac62b321bdc4b3043e05f42d2837b0519127610f817d0b4a12cc14685c90bae08ac33a90db0cca140458f437b804a205c32488c9236222fc95a8493155a4aa4504421f8b92175ca07822b0b4a0094146821f04ba076425982832c8a436c05280b90f360a8c2508ac1250a268210fc5c90bae503c146802502fa2a9c25988170b4a08acb2280a501724a144cd41d982fa1694259828d043e2a9c0ec8665156e12948e28ab283b305f410f8aa703b2169425985c90bae0deca07911686f7160c2bc8ab315620864950421f83b2169414680250456)))) (q (q (ReplayFast.packedGroup 6 0x3b8c73883511dfe179c1f788dd127601f409585990b3a0244754853f0e5e3c241bf89a90dd61e543d094451db902462ad812109f2503476a8eff00fa08bc78a85e707de235c47193c10072014c1ef8f550b3a166c113810310620d74223888b0d82131c01080911ec6373c04584631d490246048808d1e2e4f1c75244478112166c2cf8643088e116c7b1435d87de237449d88e110de0b3c36289530de2067c3ca866a86a31af4a7c412b845e202c3fe87f51132496402a407d8b3216741ae807d06a23b2c03e812b28863ba4302835d1dea1df4771898f1dfe179c1f788d711b2238c41b89af1de2136c2a38019005a00844c9872f0e06188c335869b11620a924c9d4431dd2179c1f788d711c626bc7788547004e03fc26d8ea9231a156c2cc8d8b05ba067c9869458931f01f477a835d0b3216744c7477d80fa04aca218ee906ba135c2b4cef109fe16742cd8e1508ba2642095cecb00fa0d742cc859d0b3639c402885691dea1df477184ef09ae3aa47788105006e05a499487030ebe2e2c4cd819f00f6513c095477d8ad23bd47388ecb00fa0d742cc859d0efa3bfc4c7c75f26511df67aa899923d635849a9456980fa0d742cc859d06a31d8429f411d8b3a167cb7140998ebe221203ec07d06ba02643b087090e060d441fc855b03fe200c08e812109e650344d8411d9d52032c4da407d86ba02643b0872f06a23bfc7aa8ecb07f23b8c77a85e707de235c46c88e3106e189c4cc811d1d52032c26d80431d123bc407889af00fa017c774411d87f2156c090877d09e65034a35409986a2026475489bf138a3b2c1118eff07f20d74191855b0b3a166c08e85f51dc651b42f383ef11ba247c3be946b27ce1b54a3a879528ba26442b4477d87f226e4a0689c2823b156c0f981fb03a23aa477f8f5507f21b8c25096090ffa1fd42ad87d10b3216742c7859b0b3e398c7718edd28da3c141ee83ef0f4626b446b8c9b191e322464a8c9f193a222c40f811d0e2e19f43be942c813326fc4e283511dfe0d742ad87fd0fea048427384db019650f43e884a1274a02643fe87f50ab61f4427385990b3a166c4c7899319f632bc6838d051a12148c3328f74932716642ce855d197e32c41d48d791e69263e2ce84db0b32166c6888d031a1632dc68b8523131e118c4c940998b3216742cd8edd1dea3a247828c0d01321e8c31089911cb1271e2ae8c2c938b0d4477f83f906ba0b0c17882e51d52270e2ad8ee31daa51b42f383ef007e4e824e0c03f025926fea39835c937b1d7ca394351886e0d424dcc3f90ab63aa47718ef128da0414457c03f23ba04c21a8c3f906ba156c2ce859b115e142407f8ea91dc600fc46a88e110de0d4416182ef28dd0d4640181ff0ab60fe445784f3281a0c841ae875f06a122be457847106ba136c1fc8ecb1e0a3b8c7788ef50bd60fbc46b88e3136f26bc4828ee8935f13fc8c648af86ba136c1fc8425115e3b2c7828ee91dc63a247788ef523c213fc96448af89461ad4152466b8b32166c1ea8b750abe1574642435d8cd60d744dc89b7115e156c0ff859d1006166c4d7832127ce0b8c4ca84f0935f156c4de89af09e126f635a85ef2de650fa4dcc9b9054926ee14c82a0937319ac35a835c936f200c0ff88af0ab613e4a06832106ba13ec4d7c76906ad22be234866a910f166c2ce897d27ce3bc23f1c4ff1c2d003e9dc800f115d10a62ce859f08525b8a335c7e30fea1ff42ad87cb06ba16742cd8f091d963c1475485e906fe088c3ce89ad0cd63bb44d783e1110e237c4828ee907de3b8c26c84e51de2264477a84ff1c8d24162ce859f0c162412335cf091e0a1e741bf85e90fea1ff42ad87cb282a3b3c3358ee9084a502a335c9ad04460f7c30291fb0cd63b7413c89b5a88a3a223f1c35d02423c247658f050bd2088c3ce89ad13661f8c77694151d9e26d477483df0c0a221c33588df04f245bc74484651dc526d62ad940b0852559a3f1cf091366088c78289af0fc526ce36186c5134e3bc24d7c59d0b3e17ec3028ee9120b109420a47e387c226b478485e9110e222c48289590fc62f8c778940d12f526b632286471dda5054767435d9d9626b41118eff12e23d54784846b1dc60f744d78ea906fe0d740e38edd0f4211c478291fb1d9e505477686451116235c1f7435d9dfe3b2c4d6846b135e3aa411189711eaa0d7476e82ed008e07fc401884713630c841a7435d9e1226c42ad87fd0fea0e143e7835c86ff1b04361943f1de10d760238ee307ba3c244d98ef106ba3b54171884686bb1b0c76e87fd0b3207ec2cd82a7059a0dfcb008ddf12b20d744458ecf0c864c9a4d9cedd0ffa16640fd859b281a50fc76a837f0ba6377c993835d1d9d26c63ca87a116323b724d7cee31e1225c42ad812109f248cca0688d711c2237476a897d115221bc49d81030d8a254c15786f1033e4dfca3649ad8ab607cc0fd89a91d12032c0d38121039e0fe42ad87fd0fea16642cd8c7f1902157464289ab88d21f2a4d4c55b1e123b8c74480cb024225a427c89a7a81a3b524b5c96b19092696739948f1e35268e2928e1c934310dc29f499f8d6a52624cecf2b1cf6059c75e499b9dfe01544ccc2531ce112ce77f80550966523a4cbcf1f09fe3c724cac76906b1264e7448991282a3c1413c8ece93233bb42a18ef0931f136c273898d9eb6) (ReplayFast.packedGroup 6 0x15c27187f50ffa156c33187cb07f2166c2a18e228853002402b84e30fea1ff42ad83f10cc61f2c004805709ca0fe42ad81f303f63bb423281cf0cd50d761ae879d07e3015c2348f0486bb002402b84e31e1104b68a688fd27a5015e771812d06ba23d4004805709ce0fc4004853d1e1226cc73885ed0072093c4b78ecb11ba183449d80831e0a20ec1a08f1287e304b41ae88f50012015c27385990b3a14fc3978f09136639c42f6803912de461c46e833f1276202c3ca86ea86bb015c00483f1087a010c8de805711ea0fc446a89b30bda00242cc859d087a14fc3978429008a07fc401831f1d96236c37786eb1e260b0c16487951e0a3b54089835d0579236e3028223136617b41ef895912be222c46f89ad2db650bc78248d5866a00221f8c3f11ce217b400484290b32167c02993bd01c210dcb7a43f18012015c19ac4e71e1104b600480fb22b9015e21480450ab60fc427c940d1dc604b4754803f12f6015c7988f190d8a25a441d8e9108e23cba02bcea91e1207fc0228803281a0c7491f8009087a0f7c2ce859b0bda45bc46e893b066a3c2c02b88d501fe131c2e686c10b8a4f6246ac3351e16088c8b788e110de235c01f8831026202240cf81a7261a3a3a19ad16f11ae22a408188da825b3b8c022855b07e213e4a0684290b3a166c31e812d1d623b1c7358eaf0bda1b14164917f1076461c46b88e111ba3b14454884d12761bc43ca8335055a03fc263835d8ba65bba19ac337066a4eaa096d40d001201140968f311e3217b421b835c825b503409682d5058e3c8a096d40d0b3216742cd88d501fe040c2638e731e461b040b385ed22de04b446e819f12764e445c548d592a6235443388d7025e45bc0b38e8092a739cc79181672c2d235645488d511b71b1446d949a91ab3a040b388d491b717b48b7961711ba0cdc9b343f187e23b8c01f8ea88c7b18f401f80391cd518f675a80371ced0fc6771863d00121d7426685990b3a3bc475481050a7e011476d8009087a0fc473888e102ce4e5231ec63d00121d742f8804505863b6c75482c71daa51d43ca87c51e0a17ac4d683f711b62254333869b11d310dc31f463d808a18f4457cedb1d520b4476e463d80121d7426685990b3a26e429f45479de24f0c7544429801210a47744009920a002477443518b3a167c4a9400991ea151c1fc80450ab607fc2ce88030b360024a06831d06a2142401088af11d23ad478d816b058e18f418196951e1d23a6004940d1daa0d4447a88e9058e3aa2474c8af0b3a151c1fc855b0b360d4428480ff11ea23a4754463d8b3216745df8bd70c7a55f45ed48e982d600fc46ad41711a922be2ce854707f2156c2cd83510a12008407f8019008a0024a0688f51e823c8475e82c7007e22bc1f881a711c23a74437812f28520dfa1a8c00909b650fc2e68803008a1fd43b783510a8d227e1648f0880133bd42a3855b07f213cc27888f5008a07fc4018009063a50c477884ff087616642ce859b1ce205bc6058c090aba157c4c88c111712505444f40098a8e156c1fc84f309e200247658891247e3bc47718ed51ce2273c01c8903283500261fc80091dea26bc77840098ab613c42798ef511c6235c4748903008a200c0ff822f063e22441ff895d132e3c6c78f83ef07e216dc004495d91d2240c4e78ef086a30d44250863892a7182c20e48f5808a3b6a44cc0fb295d151e02285471db51c4e27f89af27364daa2a3c5471dea1c4c022880310164d2c442480b8b32166c3becbf717f215745ff411d823a3ba2389c045100607fc18f87f50b321674994876f26961c242cc859d0b36565c1948db70a4a36d2336c46909f518f602287f510061c243b74569865236b22a3c60d06a223d2223c447067e0ce45f2444797360cec66d437f840607fc0f981fb13390d462f8855b0b8a17cc4ba412ba6523bd2048c60d0c7501f671489a317fd01160958ee308d20dfc048812b1dc601f40228ef5088e3aa42ad84f5281a3b540818f0913660ff41fc8f0517c6257c8de886d1f0a39c2095c09106fe01142ad83ed09f625d43608f090bda0fbc46e893b0de21e8476e82ed06a102461bf807d045e156c40587fd0fea226402a85f10ebe18f41fc80911dc6136c2a3812b1d5203fc177946d115d0dfe03e822f10161ff43fa837f0ad21b8c44c8055228e1d7c77183f90c7915a61bf80450ab63b8c22384f50962221a223c0451dea01f41178f1507f213642b4437f85860d461f6855b008a04ac4ba85c51dea3c242f683ef11ba24ec2e986c106a20dfc77f87390dd63c4c3ca86751e090dfe03e83ed0ab601144ba85c51e1217b41f788dd1276174c36084471f1d0d461f6855b008a04ac4ba8ef51e1217b41f788d9106e237449d85d30d821a6c1a88eff06fe111e39786eb1e261e54b778f0486ff1284b8c43519eaa4f22095c3ed012201f4117822910161ff43fa889900aa136c36985f10ebe3aa42e787131f1e2354321866d0f2a1a6c46d8f05112a0202048c04500fa08bc2ad880b0ffa1fd4278889900aa17c43af863d09423e3a022c04509460432041c6b52335011603e855b0b3216740f981fb0b3604ac048804500ba4fac29f808312ba45c475484f92526131c25885cd110e092c1a68e89034e314a048c07d02560244272846b0ab61ff43fa81f303f6073c4d5866a8123)) (q (ReplayFast.packedGroup 6 0x2124471886b135e4da44828eb8840700242378ef883f73e3c19041c989ba3b8a084c9b71dfd015600484671df1011602282c300123be42c385890781011608481c902563bd4022805506fe3bc477f80091df213a477185e7025e00fc8bf88d711c626bc1a841c99ce204240048ef90392137c77a41c9808a3bfc084805504a625cc0048ef909da13a475487eb109a2384a478ee2808b042402282390586002477c835d1da904267848edd04720b0c0048ef905ae3b5475481130212032c74481c92ac904262158ee305ae3aa411c8ed5008a080c46b88e303f63b2c306830b24020422101c5ed04723b5416180091df259247388043108e0724a4a8e8883f70b5c0fd84290b3e042421689af1dd107ee1018ea8821339c4214842b1dc60b5c75482391daa011416180091df21ff40fd84e11dea592446b88e3136e3b2c185914f28c64bea083ce630d8600242c78f1500ae014c8f384b9080a14b403b8737020e0424061821725d510ae16b83031d5110a6778837f80123be425884d309aa221a1aec58712590cde0138270808b011476d423984720b34165812f1e1108e6153823928d6011476d823902420a9c0048ef9066e3bfc4be84df09a6015477a8ef10e260d44738899900a21fac42688e1291e13a47714351a8aa3ba219bc121054e26f44be433596762ce42918b3c84733b7411c8ea8865700544394303801213ac77c4239808a3b6c0048ef90396161c58c42038012305477c412b8012137c77c40458256002477c84df1dea002477c812b09a6080c02280570b3e09441278eff1de239c427f842d1dd1080e0228339067e16745f3412b90060c8c3fa80091df204ac270876f1dea13540228341067207fc2ce91331bf60c7c11780579de213fc78a404580123be402b812b09c2015c09580091df23c240228f1509aa3bc419187f50b3a200c77a876f09fe1cf468041f38012138477c405780123be426f804500123be4269859d025e3bd47788f1502d6015a097c00925223be202bc4ff173d0116191880303fe08bc18f8045025e22bc0048ef902561f1c26982c31dea3bc4754816b058e3b5436a82bd004207cc2f8835128ea3ba4397805683e701141918803025e3bd43fa85990b3a1dcc6bc412f80123be426f812b9e120b54754404580123be42708323100601143fa876f0646200c0ff822f063e44ca02bc9af2d6e479a022c4450013002402b84ef02420cd4771400980ae002477f897102561394267804511ea3b8c7788f090d8648aa022c0451db604bc02b812b09ca002477f89711eaa0cfc1a186271286237c1f78ee28257015c101855b0b3216740f9812b09e107ce004805703e623d444f82c30242032c022940d022a449cb948e8e83e7011476d8057040601140048eff0f2e36644b88f550ab607fc2cc859d03e625d477a85cd0d82552c994823927b63b2c911824a8473002477f89711286250446f893b07de261c7a441f380ae080c2cc859d02570fe4095405783e6015ca0684b10012200c02287f50eda23d477f888705f60d720f9c12f00123aa447a81671dfe015412881f309c608e419b8e7108563b8c0048eff246623649b78ee8847307cc27188f500123bfc02a8251025e3aa40b38ee32466235c44682391dd210ac73841f391ea002477f805504a23aa4097816b008a16742cf837f03e63d0419592330606235c4468239283e3d320f9c009008a200c0ff8055045e0c7c26b804500121fd440187731d5204bc47a816b0ab607cc0fd859b08d611740e78e9d131a069c649833718b90fc61738936825f04bc0048eff008a3b6c77183f11e1211ac4d98e890196069cb6382d52b0a257a1f8c3f9001201143fa85990b3a200c2718773025504be097803f066b002477f85e7066a0fba195c55b09e6503479042ab859e48a2097c0091dfe179c8bf83ed066a04840978055055626a2097c0451db604bc73880091dfe179c8bf88d9106e238443788d7111a3d5412893dd0c4e3bd439d842b1e123ba426682390656151a19ac0451db6236441b80091dfe179c7aa8ea901963a24155825127ba189c77a873b06690aae0228edb11ba24ec0048eff00aa3c2439d89b31e2651c2097c12f07f23b8c01c80091dfe23d412a8f550966523c8f5935311c21cec1f8412f825e3aa410185990b3a14fc15543f1888621349d5435d9b321cec78442ab825e3aa410185990b3a04aa101c009008a1fd440193a70ed904be00480450fea200c090835d07e204bc10182ab0ed904be0228edb07f204841ae83f1281a00dc03680091dfe10a4424884d10d623844d28103058e04ba214c255006e01eca2f898a840704841ae83f1281a07cc0ff8045006e002477f82030b3216740fd853f26523c847958103058e04bc6d2886d1e82257c26b8f770d8a261a1f8c04500121fd42cc859d1006015c79484b31e7a0fe4271877326523d921aec0450242002477f8f550fea200c258805700aa094c1ae854307e210f4214872f0ee647ac9f4443d80123bfc09080450962015c02a825307f210f49a98f24887b002409084b100ae0fe42598ee28853156c2cc859d0a7e38d21f8c009008a1fd42cc859d10063c9c2598f3b07f2138c3b9932913190d762cd8ba080af0024022855b0fea16642ce88030eda13d499e853e8013002402b84cb1de20d741f884290012) (q (ReplayFast.packedGroup 6 0x140a1bcc37904e11ece4b681628f3f1e242ab479b8f12032a130c3cb04c20472096c105034e00ec0968867026116fe8be86a927cd003e2f4864507c2150c36189330b7e23c4481800e8f2f0edc11c83c08eeb3f2c83c81a71ff51cde22c85528e6b3f448528279208d1cce8278fd904f2430a378c5630aba31fa377c197032600c236cc38923391b5e44d94d28d97086c101469f91023ff2341c79b2245115e25e84568cd712f42b8934c8c930a1c14c463d80ca0184084407b80a6095403d46378bca451203dc167006e01ea307d34302a6131a2e3c1b7021116f62ef813d2901167e04e81088b3b082c19d94f68b3717bc341930e8b3317d43e286b52dde4c3cab1815f2e15151e2a3858f8b1e05bc0b48ffa8b1f3e6c0b58f8a8a8f57ac7d145278186085c42f895125ca2312004c0091175141e004860e89bb002436540598012016202dc00900b51326004969689670024a5d447d801254ca23dc0092e71119600487b2888b0024a8944438012456221ec0092b0d10a6004937a87eb0024a1243e7801218da1e2c0092b150d7600486d686a30024b494303801259b2157c00924950aae00496a485030024a45423980121dd2102c0090db1080e00493188233002408c41ff80121a7a0f9c0091305072600491fe82cb00248e34163801219220afc00922c104be0049194821f002408741118012044208ec0091019042600482048203082c1c596dd242d032e00486d72965031e1da870f2ba9015e00481b72975015600488bb0831011600482290f5a1ee433791ff0b9d00260048ef5008a10e402b4045a482015a004c0571132080c08080c709fe002477c80451d52032c26a8e9a808b015408080c709fe042477f80451e121ce4097410980123be42698ef082030d4402b40c7818e040408e8eec818f148402280090fea16642ce88030b3e367471980c70e121dbc19189851be104060048ef90b3a163c2cd847d08f604241f385870b1204040b288150392057c9818923125e22fc0f98c0f18121de40b181ff0b3a200c18e82a705624d145ef41f3841a07fc2ce858f1006166c2948e4503025c546e0831d054e0ac49a28dda839332342948b8882cb39442948c1082bf0c8c2ce9303125e234ca7f815f17cd058e7b68bd482bf1674095c5291bf5040600481ff0b3216742c788030b36392c6058e411c9a322c3bc88110302081c1408dbf02560c741918df7078604041d296df11921ccc49a412b840e16742cd85991c820604004858f054e0ac46ec83c525c64d140af953c8213148402b804500123be43fa85990b3a200c0848d911b4216242c38c551b464c0c49788d3025610ec3b9412b808a167419194ff1b09042602b87f510061c2444c876a80ab015477140c78b3216742cf80c71c65041e2e685c50c75031e2ce859f127d015e0048ef900ae3aa427680571d5204ac7388ef5018e01140048ef91e1226cc39e84eb0605015e0958e711dea002477c8121020e015c269940d08523c2202bce71018e04ac77a816f020e042477f8ee3006e04840228ef10a8e0414917823910ce16dc02b8b46820f39c401b812b1dea031c0b7804500123be41ae8ef126d2219c43488e311fa2114488938f020e0592097c9b32bcd04ae0048ef902561384754412b9ce2031c02280091df2059c0958f0909ba132477196191de1031e0048ef9018e072473880c71db60114097872f0ec23c244d99604825f39c406382031d1204bc77f85990b3a2682097c1f31d520fb41ee80351cc601140048ef912e6179c084816309be13248bf8f091de2235c47088dd136604148a688fd10de24ecaf3950709761bc409896fd0e6a06043bc8ecf282a3bb404688310b7a088c22785071e290476004845f1df1042602280091df23b8c2f3922f1de2134ca068f0905563b52063cef51ce2047476d812f055e0f9c063843d025e16740848c0f02d23aa2084c12f07ce01140048ef907ea18f47848ea91dc6134c172816902110fd600481651df1031e15780091df2031c0b2c4e91e11031e76d82af023a04bc1f380c70a4e10f402280091df218f47848ea91dc6134c172810982ca3bc402b854707ea219c2f388e30211031e09783e70b3216740638c0b02d210f475440c78a520fe409783e7008a002477c843d0c7a3c2426982e51de2151c76a80c710cd10f61788f0887cf01142cc859d0b8d0dfe0c0973c855f3b6c08e812f008a16642ce85c71db610f417182ed024226cc02280091df21664275813f06fe3b547718edd021600e4b2491870bda235c46e87390e6e22a447e893b055e273c9b5879f07ce148c5c6443d936610f437184f7008a3aa4778803702d204142a3886710da23f44af84b9270e13fc77496fb1dfd10a62148ed4887b002477c84d509a2269c214cea91dc605a4155437f80123be477884d51d510c0eb028ee2825f1cbc097875f008a3c244d9837f1d5258141818ee286ff26cc02295e708623b8a097c7f510061dac097816900123be42698eff008a13a47718ef1025e179c917411d808a1fd4401811d06fe1dac38484291785047608e80091df216742c48587087a2614215443d801216642ce859b1c2e387c6408e2909fe21646f4442b9bca14945f24429808a16642ce8d910a4a36521bfc5990b3a4ca21aec00909a23be2155c5ed055508e6022938f1086) (ReplayFast.packedGroup 6 0x37524fdc68513f52ae6a888be484e702741394ab798a6360c1d28d9a956b2e4c65a8cb12562328a559d69f0c16541420a4ab18d0a04724d3c9a702392abe1b28164954334945508d1c955b34f468d4a91952255546a44a97952e350a555cd512d1234fa318c2fb07620b0205bc6310b9d02c605880b700612aa629f84cf26c11b2e1e086cb07712a9e29092f915151d660ac8758954b0d141968bac95470e2c7644aa1874a30da54fd70702bd2a761a2968895371c8c9b14a99ad122ed254bd53b1acd2a567d18aab21752a4e6ab83a5187d2a461cf839d18992a3e7ce824f20552a36836908d04aa3e72545cbb11aa214946a6458185e60ba42c097088bff17fc1e04a8984023b5c1278e6c950f58446a3832d1a5d2a168e08fb08e931d246a3834517711d261a3834b175d1bbe3a486ee950757146aa4a81994e2e4c1978ca294ff34fc8ce8d5094fb08bc12381c98402072253dcd3f299235420d0cd571a7e30fc0d08d4e941f21cc1dc49db8d12276a378ca0f17ca0d1c5fe45578aae0f561ea86f1190a157c7114a79ad0214dc26b972494ef33d46778563184d29d63c7855294e707d4051861c94e300f496c858294df282462883a318b129b61ca8c5094d75884af682752c3929a61c483a1189d29961e6861d0062042408d832094c742247eb82752099298606584f094bf339c1998db28e63179c398862294bb0af4a484a5b974633841978cc893ab27541de4a59807e3efa52bc0c914ae0ce41a08bee94af36641a583471781065e0518749032e0ef252ac3cb0211294e00d801d0f99293e381967693af071c4eb83c0949b3e5c13b8f9c949718741ab4a49a15e3e824ebc2e713ad291eb228fdd04ea414a377c6ef07792916afa8358941f0d2c1a28dec941b28345078c5f072e31e214eca130366093c14e95ce8e2740c438990a89487197408e4a41ac622faa51fccdb233a33ba51eccdb2d1233ba51dcd952412360a36cccdb19de1b646694a39997a336c1928cc4944320ac3b58805144128de12a8a33a18e3f6c13c9050946333bc5cd852519d528be688919d19cd28ae1ba8986944320ac3b596c51441289e1e5836702be059417d497586b225d2510c7f906052876909969f25f1286e99489af14335a7c9094a17972a2e6419e8ba6942b42ec12a8fa2942741f47e58279208128465069374941f0e241d18c6a941b0e841d683951b99282e28784c680d701ac3a44a0987360e9c1d48c78940f2facae88e02940b2ffc5f28b8703422fda501c3c528a528065b08b6d02fa2d724ffc09d298127f617694b486bb0d441ae426b804e09aa4fdc6610b9d27b61e089ed077927e604e827090b32164a4c49f78bde279242cc85923350f9e2f887b107cd259632a943712ca1cfc3df876e93c70ac41de479b8f3604724c6c8010fe61dba483c78507791e2e1e5811d025f04bc3c548ab827200c225cc7f913c5041608290e321d243d4877810328661b344554105931a041436184b9120e23f445689592e4643845f190de931b43b486e90eb02061b145f1912f2e4510f64c6843c93eb1cfc3b549ed85c20e0a4f5c56318e1160618a858093d30b9c4e583bc93cf1f142fa89e588f619d23acc0b10eb1276632e89d893c7198439349e1a70213e23c8c79129cd277e339866f0e4d175e2eb85c90ce9276e34387a92725057600f815c93b30dbc13649d787060ef24eac8a50f2507ae33281ea93a7002420d49cf8c7a09124e6c881078a06724e5c21b039d0dae3fc836b06411f063db87c093931c9c08e49c58ff20dac18e49c3877a344c1db49bfa0fe415c1678ffa93731c8c1a6807e936f209415549b58d1a0a0c01283cf10561cfc08e49b3865e333a4d7c5212b2926b60e4824a93570c4c08e4725a27625848f741d783ae1c922b4cd870ad22faa4d4c6510f171e2c2e749a7a5721ca42e749a5a00e551c85f4499893247ba1aec35d09f1268600e8828933b14f43b8494392863e4c0b58fbc8f831f0408e472b8b0e11da393c72b0e4e173a19acb7b0669266e3c4878f0aad26662e982c0932f0a0c01286950d221ea418349938e9e1d6c08e415d804e05724c8c283004a0f3c13885df1319263e102913486db0db404e8798931b0db4084442b885637a24c5c7b50f7e04724c3c7550ece04724c1c4932d3d25f6689956292f711ec33a8d13113d130638784c1027213e24bad5050a7d25ce63a83951b9104c660b813092e31cfc3b6496f815231b24b4c6190c8124b649687f900fd257604a80bc92a73f047f38ff11fc6526c903948c913f227c33a494382de059c81049419f5e406487249378e5a056c1e286c6925b1c14488c8250f99241665e83a919e923d60fb81f103a1237e3fc87ef0ed9226e46f889b18d9237e1d183a119091fae0b4964b05ba2384006884d0fd5236eb05835891ab58f463648bb99060e846f548afa93a0e841d18c32913f1cfc0b1489b875a37ba443c2d52121220607a80eb021121ce10d818f039d21be41286410f9521ae384945090d353c417d4867ae7e366242cc7b50501212601084c690871cfc689816290771e242a84811ad6e14aa406c9130a55202e40287f70edd200e39095528ffb14945cd47f5840a0af22ecc3b90bb20ef2011c1f90042008c00f8173129a06722a7c54f08b51f1e357957688b7196c22d454d8a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c8f2844702361b8c18a8a31197a33bc67887212e6233d466d866527e61eac6769487184d0c563f1811b2072111c371831517f22fec154882517ca2ffc8cc929d15c10aa65e187f723ca5cbc3b9835105562c1c0e4872117a6091c89d802117ea0a3c83895a109fe415c83a82a9098e1e445ee43158236111c7cd86e302da05a418a8e251b2a37a41cd882129a20f6218ac11b0b1e111c83c87e32072479429289a3104a596415283e5151a03b43659491062a22424d1c7f723ca5cbc3b98b070e420cac26d94850e062cf23f1c44702360c2635e90770be218ec1848a5f0fc62fec332870317fd1f8e30590710b1e2b5426d89a30fc641d256ac60b09b65baa4d1c5251c32199438189a286130c24678870315aa33d2559c8d307ad297e54485f10eae1d2cabb863b023a183458995ce91735c6c7d1480b8cca1a8a184c5f515ea1c0c33a411b82360e144058ab3157241dc4338bad09522e747cd863f0cc640e4b90822f17fa05840b48e272652281c52f89190fca233445988b905b20c2415391771b712eb64058ab315723e6c90588852e412e76559907710162acc254863f15722a0c81c80f907ca284a55cd5f320ed2ace4058a1686870d0c679480b888e41dc3b8880b131a046c55c8447173a5dd4b3b8ab320fe3e6c83c907d0f3a5a72559ca310e422acc3b74baba90e0f025ced7752cee111c08d8b9d15160f04a438ba79aa2353c6ab855d2bf92e7608d84472eea59dc83f907920fa1e741428bff1c52268c07c80ed14261b2c1e083b92e0a09942de4b958c1618ea56ac66520f92ae635a89b48aff15fc7d149b595ea17bc33a863b0c12262a32dcba9174a2e8c5ce8b990cca086433e956e823726d408d865b10ce41da32dc65b136a2e5408d8ad4936b046c4da88671b322ae435e972a95733664433863f2e5526d65d395f3070303241a08bfc8237196c223811b054a20ac3b78721161241da08dc7712eea202c4c69127054a5c14415862f136a0aac10284c9057a099c08d8380956720ac152465b89522acc31f8a170cb641dc55c8a82974f422416990be9567111c5d38d1f09521dc4083912720ee2a2c0aa82bd154f2a9c24a8ab2974f111cbba87cf2cb241b256ad077140e0e6c836465b8c7e219c32d90f095732ae4af94a57822e0afa19ccad50672295a5d0c6bd05492ae6546839b140f2ae45034b978d7a1dc25cad71b1f352dee1f29526873f0e7c6f783ab18d92dd607d810d01092d96506908c95cf174c5734b5b9bda18846f5439f873e0e746424b479bde37a42ae8de6967b385c70e855d1c292ce685e8b391fad2cee33882a492d34b0c4b44b3984f64222523cfcd148d2cb61b783b8965717bc316889e8f7b0c341b48108859b4274166905a8d3f1ef434f43cd8f721eb41e64b29905e2792593cbe70a462fba592c3331b512166b8585ef10b21efc33a4a658e462992590c70909f52c7e0e281bd02112b36384851e8973200425c4117822e2b324b9cc6712e6589a3fbc8050fee1dca416c359069e20b4391876a864b2e5c1928b98963b53ac82a4b1b95fe1ea21a1ccbd06862e6a58bcca91aaa18846a94b15867e330a589c5f508f61eb433a4b11847e0be2587ccbb2d1232fa586cd952d12360a584cd95178614946c84ad59a3a2eac1a28ca095a711b427d4a558236045c52a82ba8cb7366465e86211b2d0ce619f8339175d0c9e19f8339064e2f4232bc6570cb6261a52bd4cf1725111e569844715aa360a50bca57142e2c24585c3492ae12c26b9a8ce4960f0aac4d64b0587f22a2a581c3ad07423632580c1132b7d2bfe32e865913252bf6155834e94131d6c5044afba9f6131a57bc7df254525c64128970954b1cfcae44a93952634fa52fce2b17fa3b446f647cf904a1f3a4e4c1f109190f361e689c888cb344c23240cd973633bc6138cf5019a334a4d9c9b314bd2a065528a8095eb172c2e1863a954b2a946938333175d278e17f89e305f52afe32e9307157e09c252cc03d14b109ce0c7827295332a645d74af38ff21fbc3b54af19b624fc432f4aef973a331c1978cdc95db0b8c27d4aeb874a370a574c67f2b212b9e2e286748de31bc4b144a9193be344c4c54a69902e17f2504c74f08f61ea2130c82b04c101163398044931314944c448b5874222d202cc43900b11cde39b8c3a92fb28245484737873629a222bc4a912f910d63c68456814f1b54053419983321cda0aac15508692b9614285ce839308bc0e44ae38c2a0472570c3a32d09023e112808e95bf08448a942db87420b6a3d5c20d0f551b1eaae86c68dbf45dc11f86de8e931d249164adba7c64f9a4fdc28513f52b6617d938109ed0d8617d836105fd2b5e56b8beb1b0e0cfc6704ad795ae0cec19c8ba295af2f241a28cbe95ab0d145e14a4195aa29041a2834b1c052b566708d0f06922e8a569c447197915662ac84d50f3d1c6eaae871a95a31564268879e93a32bbcad389d08ad315a45688bc9064a2f5a568c32f067635da567cd75064a0cec5e9401d803a1dba566c11b021128b653b8cef239a336a514cc2719ea0e9466d4a25944a28a41928a2c959720ac3b64ac995962b2252fca5f17e126ce4d98ba8959733441d2838b19b12b266198c2318492b1e40b929e958b51e48444ac38e161a124f0c9e105f92afe1ba82fc957b177c28d4abb8716) (ReplayFast.packedGroup 6 0x2fe05f8a41023505f630a93288237087c066903902fa0f9408d82a482fb02fc52080cd02fa306405f8c1b0c42087c83d465381da0a620bec54702fa17d410f80cd207202fc374829b9bc2558c26d86150dee4ca20bec54702fa11a410f80cd207202fc064813f05364ca471394dd0c2a12f431084d507aa43ca14dcde1244644c4153907b20fe13f4124c8dd0e7220320bec0c9019a02fc10f90390de608bc0a0813f027209249948e27190218543378673140e5c1436f83a102fa36da124c28520725c1c21f92230c2e44ecb6982490536194c38a86fd0ce6173a38ac2492276262c396870d854a126c8f74653850a194c6328a8c8ca7194c2e985c30f92262c278899b0e5a131a379c4d90c2a0fe499443f387e62702376c58709f51ba638780c88ab35c348364531877a0a94b8282650166284a255c0471155120ea76851c87af10c431f421f817e040696b863e817f03247b8821f02020f5c60e8c190cca186c06680c90e1202fc24185590c962c842ad86a3129e252c2558be105fe0ebc298464b8be60244ae7455981923064332861b027e2e341d686a312ae234c9368bea890702fc064870902020f5c60e872f090514c65f589e32c9d120e298891311ba306433284311f52432cb24909a817f0324384898d2eea087c08083d7183a3064332861b019a17bc57388bd286e378457a8acd171a0eb405f8b8d075a0fe432985ef102619944ee861b0192062409c814108da13c4263855913361aa40fb8be10ef6120c5de8299047a593c5f5421f82020f5c60e8c190cca1cbc06487090c962fe4298891311ba10c410f464b81921c2408083d70e5e14c448988dd0c9502fe21a848f18262e2c602867d017d192e45e8af507f20a9a080c0cd0192572438287f90e3e1c8c1eb8c1917ae192c31d85ef0be61c34b3b83b50762156c5c68be117d62b64196882102420402325c0c92b921fe438286e907ae277406495c90e3a19bc45b43d7819a032496b83d70c960d14700864b068a38140b78af5117a19947d4464b9c4a2bd445e907d0a3f199471443d78e125dd4ae488250e3e498c31d43818de616dc3764333ab921c741c08285116d0a9e837963720fd087e7da90fb2c92439a0c4c21f16020bea066c0cd25ae57ca066c0c91ee2032432587910312186c19987fd019a2e7c39095c91752202c4ab8ab317310336064864b0f2206241998af514621c84ae48cf5117a19944a191f9027e54d48bb82a7019906265d2852519fe1c84ae48d151996338ca50953525b645dc1eb8cd71bba341c15388c903124602199c6330192147c19995c88a3f186c3c8864b0192109424784a30e2a1eac292816f0a3e4be44d9821710162554430918315dd1eae5d49261159a2e023c8c0c91ee233bc30d864b174605bc68680c9091e128c67c8715247a3382325c0c91ee2032430d92d70c9628c467887212b9233d418a8cda8c974b5c677451f99ee1c2428f864b015230aa38acb5116a62cc41098525169a1c84384851f07f25724a6d8b3f16aa2d3c1d685630cca4a845a44409828222aa088c48f1ab103ae07581108193102425080c88def50dc25183f9087e44c424791ef00c626ea374c5872ced0c9658a83248d770a4cac443338e4228d41c0873e864f0c9c1998bc1065a2efa199c345066635ca357d04d04ee422230fca370365102696b80c8870319bc4b64341a27653b4b384315a332233c4a8880a855318d496b411b81f2284a064c0c91952032408d8d1e82c31af49f0411b8192046c5d8833f1aa2156c4c28d3e8193058450b8161157205841548867019241da154c16105520e0483b42a982c20aa408d80c9062a2ff41a086bd2e410d065fe80c90c7e2fec31090f90dd20d0218ac16101920c542548f9b0687482c039852916d50c560b09329023618fc2c7903909aa1852154c161055257cc50b90768553058450b8a8902c2046c83b932913a2134c30a90390c7e5a64b8c92390be21aec35787af134d058622390770236156c0b08a31173633bc3908213269633d448282a90ee21dbc30d882b19b60c5467842a982c228c43908b9b2696241408d84ed1282162443541618236156c0b087710c360aa45e18b091b2a1c84109876f105620946c196591b2e366c18ac6652a161f7c56342a982360aa418a43418b0e2ffa18acbf90ab626145f242a982c2046c154858e861314945b342a9855237a41cd906d0396161c1e042a985521c843b788252cb2508483642a98ab6261421541618236156c184903909da0584371854705522fec4128be52cb22ffcaf095a9253a4cba08dc315023603261a180c917fa0d045e1411b82360c5437b9077265257cc43384fd2072185426d84d7097a151c5fe8bf917ee0d0481c8f9b20f241ec7fd906f0bce523c30f86210abe235c5fd82dd11c6003424984092d3e41c230ad1692276145c28c861529d91bde442831582361b8c22383151952354468f86f723ca41dc54587031aae34fcb2d93f3151a2eac6a746f782360c546548a891aa2294422385f10e2a12a4314971b1f661bdc38186851aae057c2ae87891a9d1c5608d85f1062a2ec4223863b20ee2a2c56a8546862b111c08d87e3062a41dc0b0d3e10e421c548f2972f10560aac2548a31161240e4117842b1f360aa4182839b07a201cc0b088cd2a2e2d7218ac44720ee)) (q (ReplayFast.packedGroup 6 0xbac8d3828f05d205f2175c29b00e202fc0668189049e44ec21f95f30d6e0ba630f8a12853711ac14d42b387f257ca14dc29b2e0e01c4254828501920acc02382e9234e08f449b81bf04410ba614d86150566135406680bf00e212a4064913b087e57cc25e813f12ee3e6c83c834317ee2e1c2af8bf885670a6c159807125f212844c142b38536185425e83d7017e033489d80c90e1e134c4bb843f0b1e1df483c429b819a02fc0388189a07205f625095f282370a3cb8240cd8d7a01c205fc0c90e122e5c038c29b01920624387870902fa046c066828500e202fc81c854705d22a3417a82b105660bac18a92f90c2a01a426981d501620a9218ac0c90e124ca41fc870d087d0bae5c787410a460bac30a92db09a62e2c86042eb97120eb460842e9819a046c81c829b0192062438482e912c24ca41fc8314853701c406481890e1225da0bec18901920bac0be91770236033481c870909de0c54994417d823603340c49039019244ec38484ef09b610fc0be41898192062417f811b0ee206240668a8d0536032417b82b100e20ad409f8c68856b1cf43a090c8853701c408d877112ed093e14783928313046c06681892071087e00f819d0c79062615280f900e2046c3b88977019a5c1414b82a501925c1c1f2818905f60c5c15a82b10c3e262c594882f0b86275408e418992ee0b9c8bb84a32651046e08093f7019a01c408d8189148e0f94ae78a8f04f63e041278fc48313032438480cd017e01c40c480c90236087c1c2872f25ae0a6c17383670a8e36c45f2910508ed185e24a80fd00a9087e06487090be608ac064821f05ce0d9c1fc8af5154a09c400b801f054a22c41de421faeea17cc06483e504560becaac83f915ea18ec4ff8aa50c161364275813f2dd6155430b8b8b0dd23e920c4c6f7023601c406487092c8206cc0b7872f05861bccb2488dd043e581448982e70d82062237bc11b019a17cc14e860d2df10a6e16183e50536093c8e090272c1e40f210fc6f32c8258143628909043d1bce7ef88eb20a91ba6127903682bf17bc0af801b0dbf4b5c26246178a4a0d1459243f38bde006c1fc84c482bf057c064429b9f3e3e047d5956b1f31087e7ef8fcf2c1e3f220afd70710b214c44c692d7136901c606680c900e2057c14d8617043e11ac83e86df087e41ec153892d07e51b7e81c8a8d20fa5b4c31cc2772081185e238821f8536057c066903907ca087a2acc039007e3e3214dc29b02be156214dc29b2e0e0324298870f293114c62f8874b0eae1c144f2429b82be0a6c17f80c8898b18fc57a8aa511790fce5fd862117f9057e0af8071019a032481c83f305d21314235847120fa0c545fd86650e1e2ffa262d03907ca284c83d8469098a2fec310870917f9131621f848f0e490fce14d83f307ae11ac1f9c15f0ee2033481c83e5053601c4509907b20fe1ce45fe83f915a5057e9fb815e87af11bc27d415f8a620a6c03880cd01920b0c50983e52b9e3f2c7cd8ffb205201440af8a850bd60fca0afc28505364484038970701920f5c26287050df20a9c45b86590cba057a262c72f0be63fec16182fb2eea26340ed907f1b6217a42629075270226dca828143054e4f9c0fa862d15a114c623885308b3308ac4b24531ae0e2164397829b00e2032489082850b32263483f89b51656174c298906f291a237448981898a5e13f40c44531ae0e21642cc898d05e710c44da429b8536033481c82f3151a185c298907c8c2f0bcc14d80cd20720f94238821e862b488c21f911f0c2e45dc89842f38192033414d903905ce0bcc31c82c320f641fc39c83148c730a6c7b880c885370a6c0804559a7ee0cce2ac907c85370a6c36f807125ae41f4153cbfb0cca2ffa14dc29b01920ccc00d85ef0cde2a9214dc72f2e0e032416182f305ce26344da83f9054d03d66d8872a80e3163c06680f520720a6c83e8071151a14c62ac8277208203e48a84071819a03d406480bf1ee240e429482c305e60b9c7cd80710de641bc83f94a520ad0a6e06480cd01ea3dc481c85310bea1c3c14d453188e2033407a9039019214c417b821f0caa4f2c1478981003e0ac412245318192033405f80f51ee240e429482c305ce0c5637982a6843f2a347e5813984ea410207ac58f01ea046c06680c9027217c417984db0c723e3c7cd86090c16573c03985170ab203e419a4139819a02fc07a80c9023614a483e821f02723e6c2ac8073062904e62948138862b03e45bf866516f9087e08d88770192033408d80bf0a5203d409cc3d720fa0b9c9fb821e81eb032438492d70dee1ba408d80bf0a4a03240a0813f20fa14c439094db07aa03d483c82a50036156426a80b3157903d606680bf0a4a1ba496b80c902361bdc294907d0a6204fc09c814115ea0b9c10f8315288e025c043828701ea2642298ce1d0cca386218ac11b0192033405f85290dee4b5c83e86e905ce087c09c813f02822634bba861b0a4a14c4b8289d7050e07d414c9709107a0d0470e83150855087e1618a1307ca46fc54283ef11ba087c83f46f78dd202fc21885f30c36149431d860b09b25bac6f28e1d062b0c5470c46e982361b7e06495c90e0a161c69d411b82360402329c2a50ca65c1208dc11b066722f496b8af4854f41fc153906f0bda237410fc93b26ca415a08dc0c90bde572438f83330c75) (ReplayFast.packedGroup 6 0x28a409cc8118fa14945c3480daa02073a121c83b0aa6090c3c7480bac2a42742f2909887970f2c15c480589e22014263461f837e187a402d5af09f5200e67a887b19dd1ff66cd8d9518a65d1c6bf45e18bc2397a3fbd17d09f11f8e2be84fa8e4f280459b43cd879a0d5a307c5cd27ce183a281cd7f1b060e2c629439980a620e21b4c1f506d20c821bbc30d061e0ddc281810881bb25ac3938aeb06b60e644b540d981b20372035c06b027a07521c3c38718c106c63f981b083871fcc30c402f8fe200ba0ddc1c3037604223e4c0a30bbd1b7636e931686ef04241bb8a568f8f187419047af886e53e2393cabb1bdd07ee39381fa8eaf1d5caec47918fe21e4211ac2132b0505266648ba31a1a33840a482348f5706442a947918ff220044d3477b9f564324129903c8eaf494c351474b85fa13e456d89e08e871fe44008805134d0af652a82bc885309548604379813a0de219bc65d06ea0cdc2144287850e5c12392d19d11a91c7e5148a2c8e2f2a5c38b8e05075a31ca38bc3a30742326a37dc217122d033637d91c50199167eb8286b10531013e66d8cf519de2d2c0278ca88917122c02a409b8136167a38ac11307e91be644d8a9282bf12940af406ba25a56b4894806a8d5f14dc20b415f82be1abc391882b2ab21af43b686f90286054ca0981fd10565c14358829906ea0aaa386ca1115591bf66ba8acf17ca0ca46d346878d0e08e226fc4df03a91a1e14286870d12268237cc6bd02be20ac54d86ae83a3074423781cc8d5f1be435746fb92de2d8237cc4a123f11bde6a496891acd101e1ba840684d31c7c13446e9949a3ea21aec53706ba4bca040c08107ed0e7e1cf8ab68dbf4dcc521932682bf1284357815f0a7e54144bb46af89421af481c8547147919ee2c494808cf307f4539465b83e21dfc0e746399a225a2467346178c2e339c1cd8cc08c6b1e1c1db46318c321e2a30fc137036e0024018461787520e8c65d4613994e46746584081928e02022f0c5611ca9166627084df05fd163e2b189c68aff41f431c906c8a8f148403845318c620bfa293c6fb0e16173a286ccef19b6309c676855f1309120e17b93b105fd0c9e97c8482864b0c9c1928cb8898b0a141e5878b0ff227ec102837c843f008410f44ab950e57ba24cc6b727ed101e32e879287e733c43328cf480e301c4b3284a500e10d2eb4f84988687045c15e431585325c12175c4ef2ef50acea5b8a3e855308f4b8242698ff21c744fd417d8c16274a080d04b1faa09e485a40c984d20a62038c0c902023dc4038817c83d732c4b448ca680e304040648f7102be01c496b8a8282bf03240808f7102be05f608082b300e232c45c98cb50dae329a0afc10101923dc403884a11505053e251863e8203040406486b502bd04060808071029e1af40be85f30c7618342628ca882fb053c08082eb092a04040a782eb01f21af4038861b02fa0aa40f542f385620c6a154c2a920ed0bae03888b885530d1469f41eb996232cc655821324b505f65da8bb71766207c33e86a7249a25520a7c4a3029e18d4152414f82fa040430d807103d6046c35e8f8f0bc2053c65a8a1f1962288c5c98cad1966534c40d8b630426052c38b8927125214344b389510e862314361867d0cf619e433f8933080e225c005805304be3eb20a7c10103d61af42a39077084a128c038848f05520d2c6b28d6916b2053c6ad42a9976a2edc5998bb3042e546c33e8527125107ae03881010c3613146588b9304261af4659951b12522544462867d091e32aa0bec2a9020201c40be822f20ee109497c8a87156905f6080861b00e21314a828cb519622e4c651881b04264edc7c494b0820301c40648285020217cc0f58a8b15061f1c39087092b921dbc4158af50c761834305969b0ca65bac0fa81ef02b205f426c84d105fe076c2ec41eb8862040635e807101920404bb78a8b054a07ac3068aa7068107ae3848721054a03e4b8280d3131a0a14a82829903d65bac175814109aa448c050847685d71c244c6977505fe289c56c41eb8e125c1415280d3131a0a64a8281072e0e182c07c8709092a536c30b88030cbe0d8426a847682031af4080417d812e4c9c25581da80e30bac0648f71068601c4175817d2e0e0324298898d05e60fca038c2eb01923dc40be807103d6046c9fb952c83d70d0c2f9861b05d605f403880c9098a0c5483b952d167208ac2bf8af513fe2a94152838508ce125432d81eb2ab20ac44f441eb9996296c4d981eb15dd15fe2188342898b15fc83b434385d603247b88343019205f426285ef04521b7a262c0c902fa0bac1a197070a6226342f784c50b32194a262c531131a17bc00d8653098a195459543438686046c03883152a590d0e038817d20ee15fc1a145478be63e3a291c727063d134e24a969e8933541420a94830c260c7a21fd1f314c50e4eac18c2885d701c483b82eb09461bc21a1c2a501c23e8c84b90bd206a17aca72431581f20bae0be82a483131a5c0c4417d819205f435e8f708567285483b429b8d5e42f20c4c0df053105f625080710de241da066cb6b0152320205fc589027e13ea038c071017e05f499480cd1af240e41fc8499087d05f606680bf00e20a6c0be818905d61adc17482b285d70a3c8d3824e8313033481c80bf056605f603886b700e202fc066829b0312))) (q (q (ReplayFast.packedGroup 6 0x30fc5c1849f188e02bc0608c49029a2d04037808e829b128c61f406f8d1e1a4c62587f313e201bc62187d9187e18cc25f408f9892312c33b89f1187e128c29e8b4100de310c1fc808f0d2a1a444cb87a90c36536c9fc958d1431023e6248c4b187e14f42518b4100de310c40487fb100227c461a9575011e47542ad84dd188a10d425e887a811f207c109867713e627bc4918929125e28b48d8885f12a21a9c047935e818302bc62589f113b630fa057cc47187e128c5a080af018101be292806e81832e0c1078c410d2e30d43458c491032534c8d08c20815f085c057918314562e0a057c85f1252534c5c1406f8426207c33b89f313de59ecae98923125224bc8d888f710be254435385e3145a023c61a86971882068c47c8485258a01bc04693a3253202ba047c5e3042616441e480c112fe474cbb480e700a2180c32380350116189c49e888d1062023c984814d10c928b6494885f00e646848c18c350d2e3102515c073184128663fd87f30ab6564c62242cd901645fc166426f84de047221fc43f16710d565548354917310949e847eda60e22e200ec825128a19bc00e44459a8a12a4b818d2c877f0884222435f86be1aa41df414994b6052235cc08500e116c63b286b90c7d15ae2b584bd0fda16c43fc95308993047418784c892931af447442cf859e527a482c58d03a90f1e1e383c31b4d1e3e1ab8a2b0581091e18982468e4b24147c046f7945a358a377c11b152915b63ce83811292455206ec0f906ae1bbc25384a306460bf4b0682b12b6e21dc2b695f301ba57fa2b6c4a90ada2d94b1f86f72bfe371c3d195fc8ddf125425384a3064612a41708357143603e4b8280ed01fa25f450c804b0dde0ed41d88725242628da392d705050600941c2832309520c441f2969f047a04243c787248ddf1bbc909812721751bbe1418025062208f43774a19892a128c2538a1b1482286451b4a439b6211da520c4a9094e128c4be8a37298e42ea289c5130a7d1c9625489af0ada28cc3924a37895214fc9948a3592fa42ea516d4c91a8905464668e1702a236da513d2f9100928465088bc90422361a511c4e109ca11da4b9c01b115509be32e826e897312e4190438b92e60e2cac18c64943f006c9558af3128a244250acfa702d2402a15bc027056e1e62508c21304322f02443c82115bd0dce186837302110e566b58d4487170e2c1ca8c63071231ba1cac395074237123cfc35f1bc21e7a39bc4a92bad0e4627d84f90a1e16fa1c7c737071e0e444434a0794ae0c82203c205080e04724b4d3831a910046322801090931f2c69d896888b7116c395441d9092107222dc4ad08b61f2a4bec98d14791f363f987fb0f9915b658b898d0db1140e61f8d531a7e15b46a5441b8a0e106a1c3c50312fa0e741c345d18ba2172431d4a018fea1a7c908888693f737ac8ce8e2493d738a48ce8dee93d309ec7ce42d785ae41e21c5cd4118820e2c69a49e59902467463648eb8fea348447592091a3926ae14b89aa86e702741b993cf14ad25f6ad58c6c8feb25f43fa49d793ae30fc1ce8d3e93bb1c0c43b49d787360e9c63649d3912e50da3fac7f5154127462b8845908ed1c96afe87251aa1273616a93a892db25b49a549c7a22a3ee412990d6872334c41c88c3c938325b445149bb8f5213c24dad27105320624aa24803900632f24d9c7f90fde2c4a1c7c38f110d268e879901b034e3f924ccc367133254e24d0d707021125ee2f2897a9337266c86385e92191266e2f285e32195264630a961a8f1b4d346d882710f1a15424c6c98d2d122d6a4a6d6891299263671389838c4238924bdc7390dd525be1e083b70b0e1e1cb3b496b8ffe1f324b3c2290ca51bbe37781089267311449945618ac2158c68249658f161c522bac57503a9258e8c8830f27e125861c483a319b1255e6578cb10aba32da4a6c9eb1bfd075e97c81d6859b0b3484047f5960629ba1e5c3cb0fe9251e2508ae6916f5894840486796462e123d7c5910b2a165c71947298f9259c2308d129116d070e3f881c28b73091c30891db15c5153e08e86190f11150e889860321a912ee39f8aca8853593c4b142d788523e9202bc1f900ad094612882d688a31a5458843a9875234f206bc72910cd032635e87ae813f205cb45400f81ae0322003c09f0a9d000e01a80391f9e01b489084ef1fbe13647ea86c3000a11747e984eb1fb2150c25d89030006001c2348fdd001e16e44798450832f007c0cb4581869a16024a0c4a912f503de07b89cc8047161c0114871904a21c21f3c7bb07cd015e0f680568aef15dc4a64937904a294a499cd671abe1584623492d92760e0248bc6a90f0a4ba43cc45e18bc2326464f855d19250e4e617839318611f260fa81fd0f9124260d8956284bf022c9bb8d7b04bd2416b0f8f9c871f0e9c39b838f18bd23ae6928c370ac6348246ac01718ad23160c695ac91731aec08e43a987360e3c1d48dcc916f2164455c13d026e00c244dd4672ac917862f085630abe396236ed5151a890ae608994bd0dba0ae209cc13920d9225e32a91fd25490a863ea82a0866f0cdc08e43438caa4a94a9f834323f9221e39b8d7d14da347216bc73b0c6d0b4e16b82d3110e3ff2169c2d305a2403a16bd06d20fe0b5c7fd47438fe21d0a448c7f12b6921eea86851690cf103c28b4859831a) (ReplayFast.packedGroup 6 0xa1c15084cf03321e3215bc38b2bfd0a86150903906462c64aff894d0e2d0a864ab88af145e163c2b08c2e850f1954b77846d2e0a0a3cb0d8109094e148425182b284e722bc03783a5196d098617f82fd056e0ac43c741c78a1e10720a4c7430e7e14fa084c65504360524084926704e64a94a5483b309c247c2084c1490b16071c069814926fa599c10d865504c21ed44ff810902b6128c29f8293136d071e0a480d326fa086c32a81c704c227fc1d981090f32057428a82931315098610d865501f24c820e3c58b029319543319705038e27fc45e8de10b120f3c10d80d3021202e4290822b139603ec2518495094e0f94a708149266622ac13285d88293272c09083850436098481c8235233a0522130c231069d071e10d865501721624990412781f617d432a822b286e1c0c09381c705260f320e3c6552442049ca3b85f5286e4df44e986d505ca03f41304127836e17d4a1b87030f721eb49be86550456269c03884a3024d06de1499704836b18b442141af8a424a320d6d5a9123238920d0c211073a58ec2ce41898a423dc2086c10d103620746f4410d9c4e208c6f640c580a200e42f5948f04a6180c46b8625277a03148f5888d0d3a083cab993ac81b31a3c4cf409789465632020c0412ca50256221816500e1021eb8f90c080b349c40c4966313690026086846300125c1c04385a90a7e016404a8221078a056c1ab4095ae0e06fc09f83c502b60d4a02cc5a909c2139c04b81c708e203649618087012a5c1c04983f1296a2e441c2804708c60a14267801f14ea002402c8521014a048429f8d39044245dc50181450a26123425796d502be08bc1e389e50e4e0cc46e88883035a030c5f940d9812e021c1f8804708c6138414284cf003e29d40048521054a129429f9177038e12941c29707014a04841108a03028a28141ea89e5066206d204bc087008e118c27084cf0012139c06c847110ee118c142801f14ea025c05282a5094a124c29f82bd12ee15fc0d040d9816a021e2d49707050a4b7445581b7037e18f409f80470c3e118c0048059054a12841aa815e801314dc29e9707050a011c00486bd286a021c00f94110c3e0a82043d36d0541002623884e1010e52d444d81bf257e06dcb83805909ce139414280470bf200240d7882911be0a1c34b866101b212ea143c285012e00c431e836c835f021c270889b296a06fc95f8047050e021c44d81bf036e5c1c1428047021202d430e834e8013226c0df81b70a6e14f4b838285008e187c00492710912025c0498314810f14dc29d853d2e0e139c2728047027e257404392dd282211c404985f9077e237c34b89b5035e106a1dfc34d077d1a5e142882911be123433084bb897650d234ac22727651a4e415876e8d230f544e388028b3f167c1524575a7e215d438643a9807e3a121cbc8090fe6200435589f6854f12a41538bb0839b4c9c4fc81cc87130ea41cb8d8d1a4a0e246c043978f2a2ab41cb83a31af91a3e3b1875113ed10f6149869883f307d40fc843c8c8f0d3c0384235895208d45cc409b8952194c07e8655013609c2101c20504050ab6267907484671b141138233111222b4156463392c2329211acce319c208d466e400f8b9e1a84007415d82ba026a123c7f90fe20724123430f8fe20c3c1e54627a3ca5cbc5834399806a0e62308c7910a2d17268b782d5125a23722e2c4232d3d122e02e917081d703ac44d444589521112157c1c509162c7a077c041299a52ac07782ae83771f4c0dd912b12d5170e18283d88b7f0d64a948356831707dc0c5883c8aaf1e1ca8144dd901a075225fc9b50fa912662f9809088334c9c20c4007800e118c0e744858cc2149a20cc9ff039d0f260e9818d12e50dde46f87ca86db057c15242cd80361d6489642bd86964d8215ac6b700660a9202ac2b52e4100ce07d80710b8217bc2fb86b700aa00cc07d86730946129c15e970501a617d424a846108e211b42e285c32e0a0d341838af30e5e0c8c16186630a061c7c37c82cd0682201427d86a905c60bb44c08343a1221c94840960f20b10b3614c95ff2c360db42ab42bd894e128c24a867308e211b407d803300aa1adc2fb85f50bde198c1918357059a581c15e42cd95da286a15ec71f0dde298c28142abac3606ac037426184c20d0a019c46d006509861b98896806703ec038805501fa03b4b8385f70bea13ec2598033065613c407d86b70bde17142e08663064620b41ac834f15e60c1c4db83c10fea118424a84a308321c7c97c95ff100a16fc1f285410d521ff416690852c06410a02ad58d042e17dc2fa80bf00a908c60e782ed03a50156ac6867309461254230849908da17dc2fa85ef0b9217142e185c12e0e086c1ac834f15e649dc1188055144d08c6391821b03ea07dc0c789f90d96023cb8281d5047a184210bc0fb00e104ee09d804a84070ddc15e414d850a1d4c55782610771035e885879d221902be3e993072ced023e1018a0680df2e0c61f808f188e01bc6268815042627c46108c3d015e0d14468892b29a65a244c28c4b0a4214942ad8c45188612f421a83f901ae26ea098c92903ce4972037c08f188e01bc6108a9d187901be610808f188e01bc4f885290a4a312c6218c3f104a11fc39082ab023a30e41e78201046230d2060c6c5020604c2057c34507b1023e24f8c3e80df)) (q (ReplayFast.packedGroup 6 0x5c1c06c42afae0e0aba047d707011d148eb8386108a2b5c1c3134513ae0e1fb2166d70705991326b8384c886e75c1c1b94203ae0e080a285d7070f79101eb8384068a0f5c1c58d4503ae0e26aa27fd70712c912feb83854e866f5c1c19b44bbae0e16e20bbd70702ed12ceb838714840f5c1c103449bae0e295a10fd707043d045eb83811689135c1c32b447bae0e26ca232d70715fd110eb838b1e887b5c1c5834421ae0e279a20ed707155d106eb83898a87eb5c1c50443f1ae0e1f021f3d70707cd03deb8380f687c75c1c3cd43cfae0e26b21e6d70713250f1eb838986878b5c1c3d943bfae0e227a1d0d7070c790d46b83894086075c1c44040cbae0e032a022d7070089053eb83814e85c75c1c283405bae0e016a16fd70709650b66b83844285035c1c1fa427fae0e0f1213ed70706a10966b838302848f5c1c1404205ae0e081208cd707023107feb8381fe83e75c1c0f94165ae0e0592087d707021d0476b83811c843b0eec7fe41cba61612f4b1c41ad80be45c20b1d1131f6e44042a191ea829b4c9c5214135847e5c12097ca0d00de2a8c4b4411382ce3ff2050cb5b19b50256b838094813b1fe4097400385da0d64b8382ed132a2dd408d83850226048412d822b0646186c3af87530eca05940a687ed06de0a341528089013a02841db83b901c20d3c0cf81c12cce15ec0e587470f02484c9f68805026a17cc0b185fb036e000c2158a312bc206b446688c91196224c45988bf113a091c16c827d04fe096401a821c84ff1c4c84f42479b2649ec6bf421d87c209fc16f82d904fa19142f482270d8a4a5c0554003a1723e8c83190ab205e42cc0018838836f2a2c53d4113ae0e044c171821d07421d940db8247066e059438a83bf061a0daa1dfd7070eca0b8c0b287150f0e5c1c1718113043a09b438a8963080d0e861718358871714dc390930a81df5c1c077426f88ce13d2123d70727ae0a3c00f824704dd0db62f9860b084218ea071c0e3190d0d7619d8d3e86ab275c68f8d830742314a168c049108d09ee7ef909104f6432a162c2c505a23fe215bc5372dd5015602a972b20ed05f627f8bf48137026c5a18866826b1ffcbba954902f900b60168021026a229a13bd00d04ee3fda139c2b7213506960d2901f1f8606ac811407980a21ce403c884b04a618da06ec4a90c7e037201bc169006e09ca0d2c355035206947f943559fde069c88b40c18f3a0302119c5e9020608ca19fc5e90ad90cc636d8b44861f0c444e742b7a08a09dc84042b3963a1bcc2dd82792b450a867c089e91f510a2e2548d511762354c5748d18850f173c320847b0fa109ce08186c5244909b6145898e801f00a4007426187c61a520fcc1f703f1090e32c843c81bf037c25f405783ee015a10ec801061d082e299856a806712a40194201850a08bc10088271561082602380bd037e5c1c2e340ebae0e03aa103c35d09f501ae00d806a832f005c0cb41b58452090a0bbc0470c3d053e3c2887082630cfc0bb412786964be2084c131263d026e103820904162cd2019c4a701f6026c019846d286e0424093802f043a02749aa84a30caa50dc04d81270212053c50f8261005e087404e85bf04da0d5c24a81b52be64ca413995ff047e5a7c193421d8136049ca1b8109029e287c1308287043906d6a1b8127021200bc130809b029e287c10e81b504e60a1e3cc8b7b06ad09ce04d8127286e04240a78a1f04c202742df95c0836b026c0849088829f4df41308323286e087422b81090caa096c11586630c36053c2bb81b50e7e05942328787092a27e49aa95c12116140cb2386a3129e227413f4261813601c2084c09b0caa27fc10e8261254a54e45c8810884c3026c32a821d26fa08ac149807104c250dc4c58a910e7e0d5a130c09b006508769be809b043a5c141498071069e0d64391898b0211087610e809b0c8d08761158127043a19cc4ef826108c2195491081ef08da245c484846902b64df404d807106b220945304261ae0a4df432a822b05260a3c291832106b220944db87870f32009c1fa421d8136042601994368137129c251809b02121484159409b84c25c141478293079e0424290866301f60a8404d82730f6a0a1c3b495ff043a34e424a838a850f0984b8283cf05260a3c07d809b04e61ed415081090a42198c2538d39092a0e2c06aca8f20d9026eb8280fb051e0a1c25397050a42042415086631a720f3c149828f1b62026c1c580fb04c208ac1ab835911d22a44aff409b81aa126c289809a8543049cb8283cf05260a3c13080fb0f0e09cc150835706b20ac41d895272c6a00ba150d705079e0a4c147826101f61e1c139828791d240e2139c443130e40e2130c0fb08da0424b8284a715ce1954b77828f05260f3c290812704b6198c14382732c360a8413082b706aa0cc469c92091042344461792a1227234143358cd486ab228467e4261870a1fd41308ac8856f34e415b8331892a08d215bd209104249ac6888c2f1746233495091392546052c4858d0519aa1f7428542a199665284afb4273894e042413984a307a909ce23681092e0a129c69c86552dde0a3c290866304e6125423086a9077a0ada139c46d02125c142538d390a42198c150879924de08d4139919d1a1a595c67c42a184ca2b242518a3e850f11b425386552dde5c1414781090a42) (q (ReplayFast.packedGroup 6 0x29427684db09ce15442a987f903ea4c2c3d7849308f60baa207c20b083e164c2c8820b0b2e123c71b420b8922029427684e70416060c274420b814a139c26d85970b2616546018e311be645a4105832f1b75082e2cb8593014a37cc0f087e903be0bac25286632c4638e20f4d3610b8a45a20f0c1e9014a164c2c884db09ce135410581e1090e145c28c87f903ea15542478e1e83c307a423080a509b6139c26a820b22d2165c2c985911b7a38dc57c934d086a375c20781e10a45103e05285f1092d07862c8859703d2029426d84e709aa082c2c98e37269a375c22c843515f245a46de84eb0822103c20487a90a4e0782275c1e9014a136c27384d50416165c2c88e0e8417165c2c984eb090e060c24f8e0c8307082c3f8818289d7145c448851889ab1354274c5970b2a127c02644d58b2616542c887af08aa3902268c4a50b22165c24984a11c1d125e05285970b221c44383870b03c3367c71e81e11c7d114e05285970b2616542c884ed09b6139c9a691691c8238c424b8e1480bf017c98042cf9d0e3b8405284ef09d2117426b82cf0b2616447ae8ebb2d5a3d5a167d6b111e6240c75382cf2d523d9a218cef7059e3baa0c1c7ef039501362488e0a8087165c2ca8143080a39d402680430305092677084ef014907a627680a482171b340858d6c835316fc91940a5814a10c40d48ea303d23c1c1248e9909a23a7c48d845d1d2d0926052843104923a0c783859322ca240447880a5035210c475181e908ba5ad474b4249814a06a42188ea303d23c1c1248e9909d6247474f443188d607a21f7c5950b2205a4ad98142849313640f4c1e9014a06a478382491d2a3d1c7a1891b08c63ce2124c1e91dee06a47818f070bda5aec48f88dd07dd07a605281a91e0e11bc22f8ea31d2a3a5cb5a88f3229a240c46b916f1d065af4b6040a59e0e09242f480a5007a5ae48bf96cb11ba247cb5d81e91eae117c7b341e9814a3c1c12485e92d9607a4218845f09aa3aea218c03d0bd245fc21888dc83d33c1c12480a5007a17a48bf88dd123e5aec77b81e9014a04841f68571083e16bc3f1441f8b26164470f40a5814a3b8422e8eea814b3c1c1248597276a23cc48f96bb08a63d0c22080a50352164c2c8872b0b1215c42be8e57192238dc2498495083e357a229c4670b2e4ed44798431923e5aec77b440b8b2e1654205441f8cca02a45bc42cf811a165c2c996a7059d09260d482491e8e11747b0808d035209247a38f070b2e164c22688f31206247cb5e8f6909b23b0c16784d11ef509260f481a91e0e17b401e841f1ee60924b658f7d1ec2114c7a984312db23da2229c1a91e0e523446b88e30286490473f44318b2e164c3058487082a10be25e8e0c883f00f478385ed0352107c91d8f68883f06a4b6681a91e0e164c2c896db11ba247c2b381a7099e3b0a0f4c1e9083e10bc770441f83523c0c0f485970b2a114c20f8ee1086210cc7a88e7d00a6101447388f1276a11747af441f883e10947a2445388a6107c2dc44539e0e07a477987390b2e16542c884531e6e14ac487914d276a11747a544539de61ce42ca859108a507a62ec81e91e0e00f40d4861122f23d4a308c5ed2d9600f41fb88d711ba238c48f938d1e96117cb5d8f4e8bb307a401e81a90bb210dc21c8f511efa39f41fb9185028517661f685b98b2e164c2c8849f091e16e471b41e99e0e17b4b65803d03521094211948d03d223747be8f5f123e5aec22f8f7883d33c1c2f696cb007a06a4a46824911ba3dcc7ac891f2d76117c7b741a983d206a22ddc4bd0f5d07a633187e90b2e164c0f487db0b221184250846d0946127c2478e371c761ebc5b88d59231e16ec64345658f2a25ea229c811271906a60d4846908e23c1c77085ed2d963a1a1b3caf50ce906a60d4846908c211c47838e971e723aecb6d88d711c60d9c7a58143248239e21b3d6db11ae23f4b5e8f57007a133c15a8f5904923d7c3598b94835311a423084711e0e164c2c881a906ce1842124c5950b2209221b3cf0708e2118423485650bca06a4b65861e859f164c2c896aa8353165c2c985911d2a3a5c236916f1d3e235c46e88a9229a247c229844d0896159c74580890c8606a41388e9306b60d9c1678e8c8acb176474a8e971d4217bc359846d22de3a7c46b88dd229a247c22985651d161e54a1b45d98b2616442ec86119e7211b48b78f5d0c2223722ecc5d90c3f164c2c8846d2d625b447a14611834e5b3a2ecc5ed2d95171e3a193248b7f46149c64249849252322b2c5930b2215922ddc4bd0f5516e6a6d87ae830710ec8ba41438b2e16540c1406b81f601ac25191f881b3022c046904880d701acb82823d043603e414284a3088e162409f92f5114d01ae07c821b09520c8ca82849500e2128c07684a7069614fc2c481432ab25204035813f20720ce4083849b07660d9c06c829c8ad312a45ec947d0ad116a633e92808b3b16349614303861a0c0a1d0c3a1079d163e254863e8af719943524417882e10540109413268512160e4848485470a5c15145618ac21f4a2bbcfbf04f23fda2b6cfdf034e43122b5d0cf1fc24044866812d21a1158631a87ca802340ec7e29037207a40c481985e90021153e7c08f8b034e3e922a1c06f1a66354c9888d3e861f5c1c18740ddae0e0372143d707050d0576b83815c81b3) (ReplayFast.packedGroup 6 0xd6409a418385ca04d609a831e812f1eb43dc8045023a1f1400d86c92e090116ac687c30f8a11c489480970d9e200400d85f50cc61c0cb33821b0066074c0c6866f008a128c3a182990a7e10fc145410b8ca6042cb8240978e061f1400d85f50cde1d0cb338097265105be14d86e904e61fac13b8ffc82870d3c11f865282574914593852502550006000935a826f000449a411f8f761ec408e41118f0e5502085c50306ad03ce46f843c81cf14fc35c40cd846e033443e8def16c24c0c37d892503c64b3a04fc6f90952027c7148b6b190237a46a880a9102e4a0c06180e38926383a04fc6f90952027c2b18d5716de37bc05488232506030c2498e12813f56642548c8500de2d14636809f11a22184071833101cd038e2548b450186024e2498c7a80af38a45b58c811bd2354440b88b503c60b6a023c7030da21fec3a7876109520a1402384a108d6038c04981fd11ea0fa4a3380570a11024e35b846b09e620ac254828508c6129407993df0216015c049410b8ff620ac05284c4812758243fd8323050a476c19383e3098e088407f8389033e3ff404981b681e71fec18a40e38e9e119428389210c31024e139829b0dd205a416e4057814a1e22023c7030ec2011c26d80eb00ae06fc04989a109421adc0758137037e1d84415933f09b60adc02380570ff61c0c14280b5115607fc03282f90a0e038a049c6b701d604dc0df882b267e0adc0238057050a024c3bf88ab03fe1124250806101c7038c03e97531461038e54a829b1951037e5468a3e818b2a5402740a7817602d40bb87c709e645f408f83750c910296b828451069d017e22183bc809b02ec05a81c50062046427c4043869e003600482fc8017002434f4005837a0aba000c04d0002109430580a50be2134431d400180023b9c0028ef30016003402180a51dfa3bbc05384e71d4d002e0058043000a16547798efd1db2108c287825519d5002e052805f000a3bcc77e80a509ce010c0f08eef014e002a02fc05f09c63b82053d6af291d017e00280c508d63cfa002c00d000a00fc02185950b2205a4296891311ba45fc2f580c508e23c0a021ce6f018a010c026c0011dcd010e0798040801b077c7704005818a00140c18249000b029400284db001a127c00680011d6e1034002848f0b75003602185930b2a164470b800d1c3d010e2cb8595009a00142cb8593092210ba006c4bd000b0014753400b814a164c2ca948f11ae223447e84b7021603fc75680a706020c2c0064005801600042ca85911dfa3b9c77784250c16010c737803900be14b4295816f0e5e001490a89031e0623741fb405f8b261654487891311fa237408884b48017002c021c001018a03cc773842700bd002e73785e70b2a164401c917f11ae237447e89130a5a05bc002c0a50b2616547778ed9096e042c07f8ed32862114c0534001800a3bbc00080a509b63a9a000c00b000206a477e400b83be00047a2938d11ce23c40f24001859e077c06280011e7e079447788e50816010c7868eb307de037c73a4001818a118c071800111c6235c00588e711e2165c2c996c30b6a112a005d4971ec1000606284630b2e164c2ca814308161014201800b000216cc8bf88d7229a113473c80df1e210b3e00281e11ddd082e3ae894883cb031423884631e8e5ad479c41e1899a0292002c0c508d6001477041df88d60312021d38d00863d120c1c46b1d6500369d68eaa800b165c2c98595030612dc25a80050019060e2cb859511fe240c47288dd080610142d99464822316dc8bf40e388e2031206fc43b0915003600685b727761012062c0e308be037c06281df0306037c24881110b2e165470541df81be124408885970b263832088c49f01bd031674382cf007a164c2c881e502220bac06f852101c6078416780a50dc63adc24384232b7611841058eab1d8639a40628ec10a665b8a088ce87059e038c0f080a502220d2476084611d8647840ef88d686933a1c167803d0b261644175c1a70ace247ca0d420b8872037c07184870a664f920f2c1e11d7e038c1678e87014a13347b396a9120623748f084611ef5077e4718143081639a49078eaa82230b3c2f38e87007a16fc8bf40e39d0e038c0f084311d4d038e2be80df8b26164406f81df1922165c71b8e87092a2ddc0548d5e81bf15c406f84a903be3a1c2cb85910926038a06fc2cf07da0294088820b24de123c22a849508ee0a142fa847b0f3e4ba42a881f70f321b4c373848d05d612f43f081e50b2a16446ec96c916e6392406f92e11ae10bae2fa87b90cde0b8c2e7420b8222077c74385970b22321c71d834908c2082c13c85bb05d637d21a4c2cf07da029423b847b0b761542088c1110b2e164424a8d5885d7165c2c881df190e1f849a693111bad044616783ed014a16542c88111095e115423b8d5d08f649d2088c5970b220442105c1e11d0e3b0c0d38f7a83bf078405281df0926082c23681d505d64c54a2b42eb814a082c0f0846d03aa1f141c2866303be124c37187e90fc2164c3ed85911ca6395c3d2897912a24e146af420b8b12077c24782cf07da164c2c8847708aa387a0efc20b0b2616442cb8e370f5e078416783ed014a1b8c3f381df08be07541c28c051bea12f427985210a6e38f41a4919e8417164c2c885971c6e06443d785792dc10786207820b03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x57a4121802b14c603ec038804d86462aaa015d5e90952090c9068047001603e407680fd0c0e1fec3f9880101f657e4442810715ea590c09a8071148e24dc0328a8b069e554c25e815b011e00aa023c00b009a03e4254805f064622143af97052c8657a4149804705da018455580659a26002c54594db017e00ae499802a80c303ec30d81b32a5a01840b480638aee4032030c4a917e62fe45fd840117c9017e0058216808f12a4121920d009a03b407e87fb03060d3c0838807061a07d4a48859d0bfd002eaf480f90192129c023920d0952090c24e85210c0e19dc07d95f9020e0184005838500be018c14e8a3e80c70e14400861315562a04035831b0562270a005c4a9020e181cafc849d0a4203ec30d87cd148e347c00580d50c25002e17b87fb0cee12a40318483262e4f8c499800b0729018e15895b7025d01863fd86770586017c1c291250f9a0b4ca1d93170fe9017e07d861b0952017ca3e919d1a8a0a74671405f89522b5c50981eb15321bdc2ea8d42808f4834023804d1a720324254849d0a4203e407680fd0ff6200424a82430b3a018c02f806106360b9c2238a1315550186087813f14b9017e40080610cf6017c4d040638952041a030c67b063d017e1b086ca809b181c25495f8808f34e406484a9093a03e407e920d2baa34e41c6880114220b4c89388c50d760ae418f8157115500ae33b88010c3612a4253920d001635145db8d63130a471419d8323088a319c1798d22801701bc69c94011a862ed492b8c6500560cbc19d8717064634ac18c8d208013347c6cd86651b2d001600580090e12010c00286bd00161284252846f0d620f340269705052a12a405294cb00be011a026c3cd0ec21d3c38184a90099011e3838046809b0c8c14280c50492597405d80b522460a141a78a310f8e18740d495fe80130024021c4a1001b12a4042400b894212a4042800b001300240af400b8d7a0014235846f08c6129425086b100160be435b882b09520a1402185f91092003402683c72d8a0314518807d03a65d4a006c6b7105612a414285f910920d34134859f0ed618c40fb81f10a4201840068385009e27ac6e3961b0f3a1dea030c2050582516ca334043800a11ac2378463094a128435e97050d62002c17c86b7105612a414285f91092010c03082690b3e18c425f84ff03ee07c41dc838903a21a42030c285040a173c02682670991010e35b882b050a17e4424970505f2010c1dc81bf04ce1cfc31840438d6e20ac25482850bf25c1403081fd052209a425c80430ed5018635b882b095217e417c859f15fa013614287f9013a1b7a005c32308d6118c25284a10d7a1ac441586b7095217e4b828295051e09a408e876b0a420134188834d0616017c005404d90561af435b846b0bf2118c23784a509521ac4b82828f04d21dac08e8295069e0134006826d0a6e1d2a026c28513fa017c032804d28ce140202fc44328ce08844d0827f06e2241c0ce400b80162c32004c6bd0d621afc002846b08de118c25284a10011016e68f835d17610026254805b0ee2237c0798015003e008405e800924ee081a02dc72f0d361c24031805b22e2145412584e70bf60c94837907b0ab21cc202dc05d00e21c2401083cb00c2017403287070e061b8c290874d00b6133402f85cb048224840b186a900ce110c0534067a972019a0b1c4a909761eaca08405f850a1e2c1dc805e80c71c1c384870327be018a053d4e306be019e1ea82d719da33bc65e8c2723be33d2031c72327c21484142805f07725c14228878a80bf597406f40418eda237c3918a7c800b124c25284a1014e0104137801f050a017c002817706550016002853700be0104002876108d611bc2498463094a1284053826f00ce5a7c20a839126860d3a02fc041000a1d843b4846b08de124c23184a50942029c137806300ce008400f882b069a5a0412c954502c6081c3c286a900be27820b1c4a9041100160f2870908d6124c250969f03fe1c0c2378463094a029c020826f00c6019c010801f095206b43978285152a0014a088177088614240b186a90711001625484a1008206b423584932d3e07fc053882b03c61adc1428707152a5824342874f094a09bc0338021003e00542098abd0f16141c26d94132822067c002816f158a347a137c1ad2d3e4f443578a95048f0c8c51e41a986d60ee40d483b680831284249969f095201040af40a78942124cb4f8521014e057c2168246814f12840d68521014e0796250849303c9029e25084932d3e129414281ff0e9e1c0c35883cd0e120c8c290969f08de11ac1a78249014e5c12124c39f0e3e0f04aff4247a7c24e2c0af41ff8ebe10b40af41e58d7a28820f1c27d0da61a2caf141e194360d4a0efd5b9027e0bbc27a41d385de0bb41eb41c584de13da0dfc28507720274a4841bd8e021bd435089b683531e043db83b3076a50ec3c187ef0ff60a040138271273e167c0f89441039e45f43d8846b09f105fe172817e83071d7c1ac4153949e14fa08bc0fd01da045a09ac5f1048e18ea08fc135076a0ecc3dd87b1023e132415286d5045a2b0a08fc13507661b541da82bf0576054c385811f062e0a94901815e823f1b54116811f063e1a1415141358e160a94413858b0aae04d44609378826b162c15288270aae50c4ba186d5045a4aec14387030306) (ReplayFast.packedGroup 6 0xa425480d1094e00cc3fd93170cee198c236804b2ac6031415a81330269012e04b81b0805300640198015033e128cb8282972bf60a0c5ba95ff0b4a02e4230846914d615bc033825f0c9a292200cc015094657ecb82829716ea0064aff803301f211b453582ab0add006633b832309520344251866319b658b46134015895203e4236801516ea00ccb82865301fa03b4b34805f05de0bb42308469094e13e402584fb023200646f0802902ae532c01889a1047a0d5c3aa854d040d006600a803309521efc3da8082802b12a4234810b09465c1414b8283002a270c3f98801084219dc1c283230cc60064068813319b504d6290823480330d6c25195fb16ea00cc2d2856f011640b43bd96db11ae4524131864d08c2292200ac4a902162dd410d846d0c9e11a43f9880108421fec019970501da0a0c14b8025002a2b9c33a8461056a00a493b8159069e0bb400c813b026a520427c8a0b2b3905660ac82e102761f1a0acc15929210056254810b16ea086cb828283004a0a5c076846d08d21fcc400842100660ecc1da834f06b2118442c8193002a22ac0f24193804a299433c87c704821fda085c0b908ea128c23984a90fe6200421095fb1386042c0c9819b2e0a0a5c1b4834f06ae344c176845715ce2bec27c410b93861fec01989ed0706344c181834e81075c1414180250106042a0e0c2a502231c0c14286bd0d6e162c8c48af303fa5a8c4128111000a1ac4b8281c109660d3c0f891d71b62288a0f8c70310de13942fc41c18d6e1c0c2c581c10d7a4624579852103fa021419187810f065a8c4128111000a599c26e81cd04e1070638186bd0d6e162c8c48af30a4207f404283230fa61e04b518d3b104a044400286b12cce07bc0f881c1069e09bc190811b04e32c34159971b27a909be140939f004e4c1c2cf426d8df2027c02b95fd019a261463642698b12073c932955e84cf23b49c4418b864612546f483eb1c1d0356305818b039e272c06a41f789963f5c26c8fbf07f6135c2348fd92cee27044b68787113202447c0816903ee099c5fb855f170d099e69d96a3290245f44d841f79f7e3f5c7c0816917f1034613382a4819f086c0fb80cf01a222ac0e74267894633c212cc71d0dc1092e32e8378825312a45f68c7502523622120c1a9065505261208033095220043fc87f1094e498c33789670291092600e81ea8483090469d92bb09520f9c25385210952090e4be907a8483129c10b82410a7d00be2c3802e84831cb44bb4221a5ae354a10fc9bf0442087a0ccc4d7033108e61a386210b0a0f643f2874483e707cc3c382390d1224da0fdd70b03f508ee17682ef09f100b61d585388033006401641f983ea0c3a0c5c1f5031503c60f780f082df20840b7419d8e06067208fc097023d07b60f681f8846f0e14500422d870a15d20cbc86b12dd00a60148196839b10640e641a1867606820c5c18d031507f6412837681e307f416640ef81e203ba110c2c905aa3fe210fd00f20d60b1c4df420d95ee4952102c521042d07fe1d6820d0ac619942bd87df23ed059e0d98a1302ce018a0ebc70f027e0ed417e41c3a9de2c2c5e5833d183d04e667088871a1904be29b890c823b1fe44e2831d05ce12ca05bc62b016d029e2e585c1038627d2033c0671f3e00d47e74083904a251408e40698ac20f0201dd12114b2029c7e7803b1ffd015600e8061066500767e5813914261adc10f846920de0f740ff8fcb208241e4045846120e61934110907509b641fc2f696db11ae23748a6893b089e4e2423c8541045a015403485cd0bb62b9c00e808280d3136c08a9041044a4fb4034905722ee1b1444585fb01061cbc486977526ca1efc1618a5c80d30b9c09781d72a0a01a445c4055a0ee41cc82096db11ae45349c4854101161934227847911ba24ec47088570bda00f483d8055046e4fb427e88530b4215742af86eb0702081436282c3095e415c038842703ad08de360856515cd08b67e590411426118483981ff20f2087c234906f055a0886bb6914d11ae160a10fca1308d241bc50986b703fe3f2c820877501160a940708a70840b038406c80aa83ff11b450941e58176012a0f1cd571aa20a2469f41d383a633bc4318cf483a701cc3be41d19ffa41b41639058832b065453341bf812a5c2a0d6d599046e31ca0d4c1b90382268201fc03f2989067641284ac82ef283c0ea416f903a205c730416389520db20acc50b0935055e3b3882e826b086c453412f85ce52f206ac9c9095d031e34191230ea65c2a062c633294e329205ec21f049502c60fb865a815b146c28b81591171029e2199240814b11a483e4067807a00e47c040458852296a00fc04516760114339866f0ce2007c38183230066019c4b884a32bf60244329406780d6007c1918229045a006caac83b5144901162c6801f0e06209419196672d460ddc69d861b0ede148402284a900ce00941c6955d17b219fc2b44067803e16343818323104a0ddc3e596a30e8e111a022c8250f960ddc14283650549007e1918067142e16341da966f008a007c36380b52b71011695d8045005d007e00a801f05521c6a04ec21b257e006c05883c903a9019e19180c7179901961b282d880c300ccac6405f86b20d3c391831108361b2a023c6050475002e253800a8057038406c80ac801712a4005804701f2)) (q (ReplayFast.packedGroup 6 0x42fa028c46908ba11ac00b821709460064009800b013212a424c80031fae0fec31d816302ca1cbc07081c5217e01241a792f90c1e1e1411683c12111004e070846908ba11ac2338017042e006405289c1026e0564251821708ce117424a80fb069e004cb4f830b00a20232092c64523b24f12046d0b921563e8c8519063216602341cc405189b2135c4d240138946085c1a78301002e117425380fb0952038454a8fa301a200d485590bb206a0f84046869d0446014430193091736223c42a883f00264f1405593b9028e049430b837f027105662358fd6826f128c10b8323094e2c32052c72f0e1242fc85c8fd700930b0c3ce838112be2154436825d2156401c19f82ed1671006625182170646129c25480190c7e28d200cc2170032128c253932922d20d5a00cc4a308d203ec26c84d702a1000600081371ba61de43549418802f006400b8323092a128c25380490a7e132c15e89768093005c19182168033012400b832308ce11ac25180a50ee213bc0b681590946005c1918049014a1dc427780fb092a11a4233816d0032250c8f2845d094e1c2426b86fd0aa20d2c97c8b8b223205f488d416d86465cbc8f2970f136e1bf2052c4e50a42006600c846708d6125405281d5070a035625384a901a208d48ce8ba319f20844b2b40a58032125425384a91a720e4c00c846708d611a40d28385092a129c25480d1046a46742d48cf88093186c00b8323009212a4251863f01f614dc0384049803212a406886a312aa24ac24a84a3094e28c411a837b19dd006600b832308d2128c07d84a90c9611a486380fb08d2005c12a8fa8802f11a424a84a3094e03ec25480170e5e006431f80a506ae371c1858a1b131a0122052c4a90946005c39780190c7e11a425390f71306188408540498952128c00b872f0c7e11ac22e846901f643dc88e835909c6288c06e4017802e006600c84a901a2125425184a71736012466d808fac4619f46744049842205b411a401988d203ec7d4401788d203ec7d480a501f611a400b80fd01da12542518dc72d3e05cc233846b08ba03847ee8035218e42c486190a51336023400c80ab033e069c0d5900d211e012403bc2ed05bd00663008053094e0384427885111c620dc42293712782188c03b84fd0cfa58ac21595911bd1005e052800308ce11a400c90c2800717cc25484a30c761744083858f0ea612642d8800b08ce11ac22e84a701f6000c04780d503aa005c0a7c5130ca5023e10d813f019e023c1a74003843607d4a40912d046201240018679069d0066251800b014a163c0b2877709520db43a994f90c3612542538d390032053c0c18c6d0316378cac1855f08564c946f34183895237aa0a7c4a71a72128c005861b08d212a43ab88bb1c4a591c64191f7029e38b200cc4a9003208820b9c17309de03ec234900d1f5205a42338469092a128c25384a917f62fcc5fc8be5218619f42d1962282e7138c23490bc82df3ff459c816905410566384817682af05dc1e0415181ba0d6209ac1350a4212a447484a3094e090a09dc52111d2090a09ac2ed06b100fe1148d3b2cee228c3a385f3007d04ce03e91c50aba2fdc2928b3c82571824303841b1bc1042e2548e2b1bd61b5c5fd40eb85ce0b4206dc293066d02de19d832918b502ce07c8a468107226410580711742128c04c4081a34a1d7c35e970b03060b9404c89bd003602043af83230dc6186c37f870f016e0d5c247849f0946484c69c812b1af20cd4606816f27fa08e449f8e3c8103060c35e875f0c7e0bbc00d82f105ca1d7c2f884a1010211bcba181fb06ad020617782f12abd012e33e804a80cf19f403381dd28f9019e33e91ab24e5017e040906e80972064353403f845218343208b5f01221074ab68200805306a40dd40199a96177469f4015ab1a11b425480330946006432984d3095200cc25180190ca600fc1ab9705002a00a411f804b094e26bcae09089155214fc59788da80970c2c00d84a3006612a41be89a908f6129c46d8aa9056900fe01f8029095200cc25180190ca608bc00a8323069a012c02f87cf078e37841a084a70df234e4844842b102601f484583d10ac6054202fc4a3002a00a401f87f900361fbc02f83510ce61be4254803309460064329803f069a1fe400a801b0fde017c1a88b750096166c57985370bee1d2ca26853b0e5e0b0c19181b701f20d0a02fc4a90066128c00c86530b36012c5798b75002a00a401f834d227614dc29d872f05865c1400d83231bc2036c3ca817308d21d2ca2684cf0812022405980672b8206dc39290910702420c82c908712b2014c130404b88f60f3201fc4a900660064b82801500360d640a183f5009619b40258015094612a401980190ca60d3c1858029046e3ff434f970502860c041ac801b16ea0f1c32883bf0bee00fc629908b034e03e44a9404b8952128c01997050032050cafc83590052005400d8b75064603ac02f83c709ca14dc29d865110160efc04e80830a82012a04ec38f0f0e1fd2041c355211619cc1ea405f805203ac25484a300665c1400c81432bf2194c1a7831306b200545ba8323255620b423487f50066128c405908b07aa1504a6d804b80ce11840db88b7210a099c8214029895200cc00c86532e0a00542368029069e08f404e4029802a11b405c95b88033005419195e90032) (q (ReplayFast.packedGroup 6 0x2aaa005c4a700021484005800f070a184a005c0010a42128c253804d0002148425184a71556128c68f800f01f61d24540806b0e46002c81c807f0b02278a005c4a92e0a03b425180fb0016126404a82990eee0dbc12d8542801f0004290846708d6128c25380fb03aa01bc7bf800f1a3e2aac191825505fe082c043400f8002138c235846703aa00042908469094e1f4c47582ff064607aa001c0fb094611a40a84001850a119c23580011fb2000c000801300321cbc1fd83fd0946085c00b846708d6117425380fb001e020426b87090e0600ac01b86a91076065438683bb0bf63fa47f68fe31fd60f8432285e3044e1b3449840378946129c1ea402b869e15bc0da83d4801f003c00180010026006400b846b08d2128c25381c50056270401b84bd07a900ae235800f042e071425180190092000400983fd08ce117425384a902ca1d4c0b18765020e2bd401592f9097a1ca41a781f7011900ae25484a3020e1d943a98499002e11ac23484a71fbe1e7403e819d13ba131c013814e801f000c000801300320ff42518217002e119c235845d08d2125425384a909de136400784990ea602b47ef879d00fa277407582ed11aa1f1c1a7400f93822bcc2a883d48007000400980190946085c00b846b08d2129c007802b09de136409f834f000645a44e080368057003c10b80fb0002004c00c801708ce11ac23484950946129c2549481114a00ac00189c1006e1c8428e969f0ade0fcc4ab403780fa1e747ef402b88d6086c00c8709007d003e233846b1fb200060008217001e004c2518323094e000c01580512be100ae251846708d611a425380fb1462586c08d87331515003e10b80010436119c23592ff0026006400b84690946129c015800f114a21cc01b870903be5c442638b0500fa174c13c879d039a415201bc46b0002003c015821b003200dc01fc70304d100de235846703aa0e144e5818d114a128c2538217002610ac067821b00320ff4191801708d201240e2834f000628c406593e70e46270440787c700fa0f4c117879d119a403c449813317f205a412b400f8056085c07d800108d6119c067801300320fec1fe84a3002e11742348495094e038427784d9027e0d3c00189c100fa1e8c3ce800f01ae444413d8fbb006a0492007caf303520c4430e9483061a029c12c800f2e0900ae00082170056136409f95488057006439084a3092a085c07d8001033e004c1fd83fd002e119c235846901c2520445881d522425c9428e841309ae5a7c0b1886f133605dc16182e1054e2854015900f1fea3e2c1298078805705a47d580c11f310006009801907fa128c10b846708d611742348495094e03ec01584ef01021d3c3ad84d70e121c0c000803714f20adcaa98abd0f920b8c0cc8b2d171624cc04e816e806f204c1ea81ab034e1aa410e4001803200ac381870909ae085c3ad874f0946004c04086e307fa0c8c233846b08ba1254253803f006e10ac40983c3102e0e94a7f82891192232c4a587a70fba1f7c000403f803200ac381870909ae085c3ad874f0946004c04083fd08ce11ac22e8495094e01f401bca79056e554c3e482e3165a0274845402b802600641fe821708d2128c2538049007e00ac3b28091006e01f40ce89dd01da03f40658076806f085c07d84a309522bd408380190eca058c3a9804902ca004c1fd83fd002e119c235845d092a055405685c70e524be426c834f0586023490f8fa5218a402483285e9006d024610b84a309522bd408380190eca058c3a9804902ca004c1fd83fd08d6117424a8795012202b42e3872925f21364046834e81231e5410b84a309522bd408384a707fa119c2158813074a422c07680fd012201de03b81c4812303f4076846708ba136406586a913a900ae2518019009200fc10b80fb00260c8c00b846708d6117423484a7012212c426c9121014a026421588131462230cb0d811b0e660364015884f229a4ee48564099803211a44e084a3042e0c8c2538098814b006423489c10026128c10b8323094e01f404cc71f00a3085c00c83fd08ce11ac22e8495094603ecb0d80fd2d3e0142048c01908d2270407d801307fa119c25184a7038a024403e899119e9024610b84a30646119c25380fb01da03f416f82ed01221854b0d95f0812310ac40983a5211501260058306807f085c009801907fa005c23484a3094e03b407e804902ca1d9401f88130356069c04c81c505be0bb44ee80912121026626c80cb201e1e14048c79d00f900fe1fd82170952128c024863b0bf62bd408380190eca058c3a981650c36129c24a846908ba11ac233801707fa004c07e803f0e5e0c8c0aa80c7015a171c39492f9011213641a7803b058602343ca921f0a1a005c07d84a3094e34e4233846b08ba024405285e90132417c01b9002814b403c0b4856d170d026600b864501c2128c25385e9070225644af895b229a215444a93b90156199c2af818a81233e847ca8fab1f163e641f08645046502363c9840706de0bf2024c4a7094611a422e8467002e006400989c115e6012439081cb07a900fe254969f012200fc579804900a30fa4394828f03f1012640983d500fa069c2a8879d09b2403a009c467217203f4076846908ba11ac00b821709460064009800b01320ff40018fd70eca1cbc070804905be080c02840498092) (ReplayFast.packedGroup 6 0x400580f908ee110400181770092466446888fb094e128c09e807d0a4203b407e810f092a03ec25486d71c2638bc716867d08024adc2408721002e186c6b783ff0cbe265c324807102860c9a023c4a3006647346f78033239a12a424a84a3007e084c6f597651bc500fe2518be4806703f407c8003070a0e242c491f0805f078c03740098946000c2548009005e000c25384a909461254b2c8d951b06365c2828d8e805f000c2518d1e804303f4076800b00060d3c18683730d9602ca00bc0030e424c2c25e80f1269a0ee2008c00306b1002e01984a3002a000c25380fb01f201c42908447001d000e008870f002e000c0088d1301f600542518587083601c400581488007128c00b8003004203ec17680dd0022002c00086ec8043004407d807100161bc4253801101f601c400584a911d214844be858721e5000e0088017094e03ec0108071001614fc00182e722ee25dc09a4003800200442ad80fb002e0084038800b094e130429f84a911d214841d88385000613e4a84851101ee00bc4be89a313c900be00880fb00e2002c37840218022156c00b800101f60bb406e800b09f5005e00b801510ee004200bc2ff094603ec03884cf0022002c253853f0952125415e89770275004625184a9002e00442538e24802f004400184a30027129c00b8495094e1c5c69c802100264952010c4a71bd100462518021000600fc00881ff0ac621f40c1401189520044015c02b18e900462538d390952128c24a80110cca00ba010c0030042011c2518c84804312a40108e08808f000c2538d39007e013402384a317fd0136254829f0b5a24bc46994930093128c6f74047807e000c00084a70a52128c2908def1c5e01f443e870929b60f5201fd4ad000601bc981892f11a649e401bc4a31a7d00be01b802f00de0e8c2828c7a806f1be42828e12805f158c1d2820c8057128c6368d3f004f07fc6f740218952088425180111c59005e28f8d5080230e8c8e285631905000e013802100060c8c00b8001094e12a406880110056148405f402b8c7219940f5401180060bc40084027800600541da80f9120a0bc4b88402180420ed4001801524fe1c3c010c021092a000c1918017094e12a406880c5004e3384b2a8cf8804f009c2518cda804f12a406882190946023a00cc709017d000e00180f92b6d000e1028019003e005c24a8002804b151c8ce402181f2086c1d7818f2645006600c801701f2007401040238a4210dc5554021894e03ec038852103d5006600b84a701f600640388521086e28f200cc033002e000425380fb0952038406880710a4203e4b8283e503d60a0c86986650c720ed402a401781f203ec00b80710a4201ac2538019094600cc007401981f203ec00b80710a4201ac2538019003a128c5554019827e086c07c931d000236c4a794017827e004600a821b000203ec251849501725584452858905de073c27d847701ba1224b9d400f803a2aaa005c00f002a002a007c8250e0a03f400789b900fe237c01783b5076200441e780230741004607c8d13000212a4008400f9a260b643c380f9000212a400780118ca600cc07a400f81fa344c07688250a6e0b643c280cb0f0e186c14280f90a7a1c142908001094e12a42cd83e50c1a003c1c283b50f6e02f427c811d028219e4220849513ca27ec0089257233a004e33e8e0e802337a46f1881f00cd003e2cc88c08017344c1e3834d0eaa1c1429b800b0fa6138417e8117243d002e3c2834d104a344c382800109520bb41f8823b040e009c0108abf0ca6091406980fd0195000e25480d1094e0e1406a80110c25000600084e50002138c001800b0002148400b846708d6117423484a3094e03ec0098385001e284c0b387330de61e7400c801f17f214848ce8b850abe132c9e68be8803330748ce8bf08027000c005801708ce11ac23480fb09520ccc16981d505fe1f4c15083db0fea044a007c00300160004290801708ce11ac25184a701f612a41c28013001e272c12589ff051e006457a903901a200463328a2e801f03ec2358013050608ac001800108ce117423484950946129c070800f0f2a4b0c00c87ef260e1e040348089004e0b0c265853106020d2c15e853f07f60f1439788df0bf6183401280111f560e044ac895f111a21540158f87008e3e0a015d1210a9e02aa008c02b201e004403a944b23d900ae1c08959111a47b40084025a0fe3e6c2b58381108247b200cc46708d2000429084950946129c254967702a6132c31f82bd12ee090a009c0030002119c235845d08d2125425184a703da272c4ec800f2cee054c27e84cb057a004ca0483b7179a087c1ad81051ff5004e17d81db04d62662007c86902ad000eb828001094e128c27180030eaa1d9c00580c90646148400b846708d611a407d828301a6009407e83fd001e0d3c009828f06e61f1c190826529020e3c034869f2bfe2c3a009c4a7094611a42358467002e000400580c909c6000c07e800f069e14dc1fd8283004a3f3402c819702ae11442ce83c4801f14dc3aa876709c61484161834d0032003c1c282e100261ccc37981d70f3a27aa00cc2fd01b63f32009c3850e5e14842658537001e28cc02c80630e6a1bcc39989e507be18043ce81a70702256408086c325363f1a007c15d0a25002e00582c30002148425184a70672)))) (q (q (ReplayFast.packedGroup 6 0x5b6c46e88d9127620dc37586c115ca07241289026800f3f2400a80030b0e4194339866f20ae41640d58007012e01bc13a8008800f006c30d906b05ee449c4b893a88007002c00386b715ce000c83585e5002a415c39d800108d211b4230847100c2416c832905f1f9240fca4a864d11ae23748a689130cd24e749c4906108f2150425793ed0b42133c27e852b20c5002e35b8ae7000641ac2f2801520ae1cec30d8ff905f6087c4e6877111be11a4236846108e2416c832905f1f92172409681a70f4241841d4905901fe53d429b84c6800f001c1fc905a800f001c2369064800f000c835861b002a415c00384610ab6000c835801520ae179435b8ae708e23f2401e917f11b220dc128902711c2215c46b914d07da37842eb873b0c36417c24f800b20c20454030903f27123c042a0905927da267426791770bc2488c12681b9027a00c405880a28017000c238905f20d617947e4803d22fe235c8a6976d0013018481f40079ff20bec4ce89cc800717d435b801520ae11a4236846108e2416c832905f1f92179c01e8003128e45fca1b88d711c2237481f914d109a244c9c4976d0a82418426d8ff9034e001c82e807b1f3210e4831874102d614bcb5982dc800f179c21384231f32418c12a87ea8007000c00086b7095e11e4234905b08e23f2401e85e708c2417c2fa86b7286e40fc476939c800711a482d84711f9200f42f3846120be11b483280010bea1adc00a9057093e1244a1b903f15ce37848bf88d711c2453442693892eda150483084db1ff2000c82e807b010a3e62001d4a3038e01c2000c0130012000c25384a3092a004400b83232d120084004802523ea000400580110026005c19189850ab602e423b8db12d121484251800309520d649618d3b255616c43299157000d00960088013002e0c8c4c2855b2d12148425180090016000c01283591a764aac2d88560804b004c008801706465a2424a84a30012000c253802182fe07843818008802f004400980090016000c07d8017003e285c19280712e0a1c8c290955d233a0e1404e81bd1221005e07d80130022151cb4440078016002424a8003000215843e5821b017203b423b8029000d004624a80090016000c0008587002e00444128703149e4b0c1a785610f061e1cb82821b01720534069847708b60a64188847c802f00242c384950946002c0018001094e2b5c00b8021004603e423b801d004a19ac6d8402588ee197c00e4023a65214fc83b402195062aaa00bc4a70006002c0048ad70b0e00044128703149e07f44b685610f061e1c05c814d003a008a009c4a70026128c6f44013807e000c00984a31b05004e00480250b16002c0128009002e1c0c076801f043600840098213000259dc3c280270056546c493887509f20484014814502e900ae29084f0804b005c00485870012209400580030e061582010c0130426129c25480251bfa00ac36e8c750042048c2af81810fae21e48d68915124a15242d384b10a4245a439b402b8012162c004801700161c0cb3b8285095211fc6f540278e064b0c41280cb0232056c0148206804b002c00b819d0011005e00980090006129c25480170386381cacf94d3124e242c0128dfd004e04a44c48df925b612f429a849503d225d2013c4a9043644f40c880ed0962268499d815b1bf1009625480171c0e129cacf80030386004c0048001004200946fc836313122d8c3718121096205c2012c009094e12a4703959f0042125400184a323ea0d644194021800612a436e8c7502520dfa00bc0170426546c49489510952128c24a8ded1bc602840254013842612a400980170042128c24a8de30cfa0284a3e40219c0e03946d7401789465442009c003069e00dc004800b033a004c00184a9003e0ca405b8bd91b560e9cbb0401380121c0c412812f001603e407e801d02ba161c05740098012004c0108017092a009403584a919c6128c33283230006129c01385210856049c37e4027894e08d2012c06b19cd005e0048003004a0cec00b84a31b35005e0048003094e2b5c01083a3002e0022012c0210006129c2548495004a2f3c1ed8bc917962f141d18504804b00841cd8009064603ec2a38003094e467456b40218012000c01040138012000c00980218946016a009c003094e002456b8013000600243fa801781f60c8c01240138946129c6f484a9004100262548017094600bc0048013004300ac25480271bd5004e25384a900263802004c0210ab6128c00180170fea129c25491cd0012004c64b4009894e005c69c80030fea0f44468887f0042156c8e684a30012004c25384a91832397401685711ca50086000800b01f211dc24a8003002e0f04017833300060f0400580b300422bc2017c4a7002e128c017401781f2002c00094f3008e128c01984a708be29fc0db8ba70a42005c5414047892a128c25384a9008e3894707867d1bd238a4332962a808f03e4001858902ee0484000800b094603f407684a709520a7c023804915822f945a3898913a206446f285bd1341012602380490aba12a414f80f9000616240bb8121092a128c004951f0a4201344c486d700a2042c71080171c3101468cc88cf12a2232c4a5866515c2151435186e31c223834705861b118d013624a84a3006612a41538bfb0a0a2fca024c58909460024024951f17fe) (ReplayFast.packedGroup 6 0x180417782e105da414c806899b000608940458623020620d2009c01b1a7e352c0118a68800f0024920803900221af4017882b000a1adc003801300860ba2003c11b165a001c81c4013a482010c00f40098042004c29084a5000a1adc00b9705051e009c38183c1148e0022013c029002e1af4b828027004200bc14780130a42004425280050d6e00cc02e82e914fd00a600b8013005e1d543cb8323007e00b200bc029070a004c25282c3002e14844f28a7f013e00c2014c013094a0b0c00b80210a42002400286b70236291a010c01300221af4252800b248240e419180210586005c0164021869e40e2009c013248201c419187030059004e35e877106461adc4e0802c8023004402184a5006e004c1c28a3e8027129401b824700261c2435e877109ca0bfa009c045094a0044191803d147a004c01040118d7a01142528189002200a2022c4a5000a5c1492080430a8e057c1478249001628e2021c00b069d00f641584a50d6e1c0c01c84ad0a1900460088680806f1af425285210dca28c2017c68d2e0900ae27384de804f0e14013401f8672008c7cd400795fa0d62002c043000900066f78e2910460002002c4a1000a005400284a1094a1bc4038815f2e0a0a5414780070a421adc05a80bb155600ac2bf801f0885001e003802f094a128401e402f89421bc2013c03f0fe900665ba8f9a802f148429e80110072005c01f83850e06209451d8c531b2a156c2af87cb0f0a364a008c53d008e5c14012868d006e26e401f83b10072148400b8385033a00446f48045004e234443086d913ca2fe40748018802346744f28de7002202a401740478a7a00fc290838514fd00fe00b89dc8007000c8344033905603ca018c033006100be0c0855f1c350006000802e807b000413640398002070201bc28500c900ce00080cc8063000402b402b8002039a014c001009d009e000818680470004b8d401f850a177a00dc00116ad00660008b6a802f1adc01240078b0e1e5435b869b0942001c8c487d3051a0014231846b01de005c378906f1f3600e483e914b00bd005e2508005002b002c1ab4007ae0a001c002870f06b1001e041868d08c6129400284a10952010c038815f0a420a541478015016a02ec08f801b0886082400f800705ea2c3200ac04300e214840af80150f621e1c387838f01bd005641382850d6e1212005c4a500320c8c00a80010d72148466d8b611bd2005c5f2801f00e637bc40a81a30015006600b80150002336c5b08de900562f9403980191bda04446f78815246e37942498de30346460c290885f0d7245a450e8929069a45f401485aa80330424a694017800200540d68b6119b62f9403980172306002a00bc01517ca31b46f4800116c2336c42e885b10be21d48d689292606534c6f78ded0e461af44dc8d83004e04c40918521085615cc6f340158002005400b83230046026c2528cef16d62fe464080730032217c46783d107b20e74086834d1b29009e35b838503e60e1a011c0170646005400084a519de2dac5fc80730926383c06185fd030a04340888e28802f005400b872f103a1bc4252800119de2dac1828bf90b8601cc2a588cd03ce21d40bc85210d7100668c180e2802f005c00a800100322db45b5853b02c1006600b80150002085400c966719de389c5fc8111068a01cc35e8e29030a4f8440b81e7035d006600a8019002e0054415802302c21af43b6853b28d1008e41596e90a7633bc5fc8c810a6e01cc0d0814b1c2d00662528e26802f1c8c378872d094a008a00ac0172d12148400a80190d7a076200cc0172d1226142ad80150b421adc99484930061005e00a800106461bc408886bd0e464f8403f86870a420e1c8ce40158002208c01785a1002a1bc44c296890aba1484994849325b638345b481d30bf900564158723002a0c8c22386bd26c500560008823005e26142ae801517ee33b45b48073092617f47064015ad1214840008823005e26142ae80370b42124c00b802700320054518402780020a14b4485210e4600cc1a68823005e26142ae855b000a20ac01b85a10d6e124c00b93150032030c00a854b09861c643b580270f522eec344823f08a24644a418416806f0004411802f251216840108b4506622e1c1a285fd012500ce41587730d2618bc31486ad0f122a7a017c02f16dd00c6290872d14364be409391b706b22914460401581c20a142fe89850512074c00a8330805f33d42498e130186152c5ff402d89521294136402b841e2f92014c55b02f62d1a013d1992d122344290801911f64adc220927708ee1eac26b8af2802f148401284a9050a005c00a8b68804b0004152402199de336c53b8a292389006e1428a4b0bbe039a00cc52115ba2fcc707852912720054708401786122cda00ac19107164bb40f792928027148400c401180022d82005c4931bc5002637c8a7e800f07441628ffb0596415a001c00320ce0024003843b1f31001e00190670d6a17bc0038675261e0e5c03681be8013000c83385ef0d6a0d9c003c00320ce020c83580070f2a0a140019067002a415c234905b0bda19bc2388fc92db6237449d80090e5e1cf44749062801317bc00a86eb07021b04893812b0b9d001e00186b520cd000e001846920b5000e23885e7002a000c339866f0f2a415c7e480070f7e1f143da906b0e76)) (q (ReplayFast.packedGroup 3 0x1adc0018a4700463e74008965c8007000400492410d7a20ac0028007051e000c038802b0081000e0008009000a000a008c00100120014adb40078d7a002492080110002001481c8003801656dc1a7400180361cbc24986bd0022002492080070026000c252803900020014aad969f002d006e00984a5001200e4000872f09261af40089241000e000c08d903905de1dec3ce85892c35005e39780050d6e1a6c51982e90e6a0bbc17686010de600ec398879d2c82119c39940038d6e371cb4f811b0005004e2528009007200040058011092634fc694832d0025000e00286b71fba1a6c0d98a330e6a0ba401a83df00a6) (q (ReplayFast.packedGroup 1 0x340af824f0de20072003c007000601c4290800b02be093c00084a5000a12ac007400780da002c00084ab0032000e00a8001800200249208039000a) (ReplayFast.packedGroup 0 0x1284a10016000c0008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33041 : (runProg 6 (evenMask 217) (s33041,get4 s33041 0) p33041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h76 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3257 127),(R (R Z7044 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4144,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z5030 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R Z5747 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3458,(R (R Z7238 u18 18) u82 82),(R Z190 u84 84)⟩,⟨(R Z1100 u24 24),(R Z4378 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z1998 u40 40),(R Z5153 u36 36),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2820 63),Z6028,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3701,Z7692,(R u1 Z411 1)⟩,⟨Z1341,Z4644,Z1341,Z1341⟩,⟨Z2192,(R Z5301 u84 84),Z2192,Z2192⟩,⟨Z3002,(R (R Z6226 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z622 15),Z3881,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R (R Z4904 u76 76) u84 84),Z1497,Z1497⟩,⟨(R u106 Z2387 106),Z5531,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3151 127),(R (R Z6714 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3273 63),Z7165,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4190 u84 84) u86 86),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1847,(R (R Z5057 u84 84) u86 86),Z1847,Z1847⟩,⟨Z2665,(R Z5780 u36 36),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3536,(R (R Z7259 u18 18) u82 82),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4464,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5194 u84 84) u86 86),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2881 u24 24),Z6091,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1393,Z4712,Z1393,Z1393⟩,⟨Z2242,(R Z5336 u86 86),Z2242,Z2242⟩,⟨(R u127 Z3050 127),Z6432,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z679,(R Z4010 u36 36),Z679,Z679⟩,⟨Z1514,(R (R Z4932 u76 76) u84 84),Z1514,Z1514⟩,⟨Z2454,Z5573,Z2454,Z2454⟩,⟨Z3196,(R (R Z6756 u18 18) u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R (R Z7190 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z962,(R Z4250 u84 84),Z962,Z962⟩,⟨Z1871,(R Z5080 u86 86),Z1871,Z1871⟩,⟨(R Z2699 u84 84),Z5853,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3591,(R (R Z7287 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z4514 u36 36) u96 96),Z1287,Z1287⟩,⟨(R u106 Z2113 106),(R Z5234 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2912,Z6159,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z505 106),Z3797,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1409,(R Z4752 u86 86),Z1409,Z1409⟩,⟨Z2295,(R (R Z5365 u86 86) u96 96),Z2295,Z2295⟩,⟨Z3091,Z6552,Z3091,Z3091⟩⟩,⟨⟨Z709,(R Z4068 u76 76),Z709,Z709⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z4968 u76 76) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),Z5641,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3219,Z6890,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R (R Z7221 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z1048,(R Z4298 u86 86),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5128 u36 36),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2750,Z5872,Z2750,Z2750⟩⟩,⟨⟨Z353,Z3641,Z7576,Z353⟩,⟨Z1315,(R Z4566 u36 36),Z1315,Z1315⟩,⟨(R u106 Z2175 106),(R (R Z5264 u84 84) u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2961,(R (R Z6195 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z574,Z3849,Z574,Z574⟩,⟨Z1465,(R (R Z4849 u36 36) u96 96),Z1465,Z1465⟩,⟨Z2358,(R Z5411 u86 86),Z2358,Z2358⟩,⟨Z3113,Z6623,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z731 15),(R Z4110 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4998 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z5704,Z2541,Z2541⟩,⟨(R u63 Z3239 63),Z6920,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3261 127),(R (R Z7049 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),Z4158,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R Z5042 u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),(R Z5751 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3465,(R (R Z7243 u18 18) u82 82),Z194⟩,⟨Z1148,Z4392,Z1148,Z1148⟩,⟨(R u104 Z2009 104),Z5171,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),(R (R Z6036 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3716,Z7706,(R u1 Z424 1)⟩,⟨Z1366,Z4680,Z1366,Z1366⟩,⟨Z2204,(R Z5305 u84 84),Z2204,Z2204⟩,⟨(R u106 Z3007 106),(R (R Z6232 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z634 15),Z3902,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1502,(R Z4915 u76 76),Z1502,Z1502⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5539 u96 96),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3162 127),Z6727,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),(R (R Z7176 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4202 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1852,(R Z5065 u84 84),Z1852,Z1852⟩,⟨Z2678,(R Z5785 u36 36),Z2678,Z2678⟩⟩,⟨⟨Z261,Z3553,(R (R Z7266 u18 18) u82 82),Z261⟩,⟨Z1236,(R Z4474 u36 36),Z1236,Z1236⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6104 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z471,Z3761,Z471,Z471⟩,⟨Z1397,Z4724,Z1397,Z1397⟩,⟨Z2261,(R (R Z5342 u36 36) u86 86),Z2261,Z2261⟩,⟨(R u127 Z3061 127),Z6472,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4028,Z690,Z690⟩,⟨Z1518,(R (R Z4936 u76 76) u84 84),Z1518,Z1518⟩,⟨Z2477,(R Z5602 u96 96),Z2477,Z2477⟩,⟨Z3201,(R (R Z6762 u18 18) u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3355,(R (R Z7194 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4262 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1891,(R Z5085 u86 86),Z1891,Z1891⟩,⟨(R u49 Z2712 49),Z5857,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3614,(R (R Z7291 u18 18) u82 82),(R u15 Z317 15)⟩,⟨Z1292,(R Z4530 u96 96),Z1292,Z1292⟩,⟨(R u106 Z2163 106),(R Z5243 u84 84),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u49 Z2927 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3814,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R (R Z4773 u84 84) u96 96),Z1413,Z1413⟩,⟨Z2318,(R (R Z5372 u86 86) u96 96),Z2318,Z2318⟩,⟨Z3096,Z6568,Z3096,Z3096⟩⟩,⟨⟨Z715,(R Z4076 u76 76),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4975 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z5660 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3223,(R (R Z6904 u18 18) u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R (R Z7225 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z1065,(R Z4306 u86 86),Z1065,Z1065⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5136,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2776 u38 38),Z5959,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3647,Z7666,(R (R Z379 u24 24) u40 40)⟩,⟨Z1321,(R Z4576 u36 36),Z1321,Z1321⟩,⟨(R u106 Z2179 106),(R (R Z5269 u36 36) u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2978,(R (R Z6200 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,⟨Z1479,(R Z4863 u36 36),Z1479,Z1479⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5415 u86 86),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3117,Z6667,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z739 15),(R Z4120 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5007 u76 76) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z5713 u36 36) u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3244 63),Z6984,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3265 63),Z7056,(R u1 Z15 1)⟩,⟨(R u15 Z764 15),Z4172,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1800,(R Z5046 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R Z5766 u36 36),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3506,(R (R Z7247 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z4412,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5183,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2847 127),Z6056,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3726,Z7722,(R u65 Z437 65)⟩,⟨Z1375,Z4688,Z1375,Z1375⟩,⟨Z2219,(R Z5309 u84 84),Z2219,Z2219⟩,⟨(R u106 Z3011 106),Z6263,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3976 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z4920 u76 76),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5545 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),Z6744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R (R Z7180 u18 18) u82 82),(R u65 Z34 65)⟩,⟨Z922,(R (R Z4214 u36 36) u84 84),Z922,Z922⟩,⟨(R u104 Z1856 104),(R Z5070 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2685,Z5823,Z2685,Z2685⟩⟩,⟨⟨Z275,Z3564,(R (R Z7270 u18 18) u82 82),Z275⟩,⟨Z1262,Z4494,Z1262,Z1262⟩,⟨Z2083,(R (R Z5204 u84 84) u86 86),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6124,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z484 u42 42),Z3765,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1401,(R (R Z4734 u76 76) u84 84),Z1401,Z1401⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z5352 u86 86) u96 96),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3073,Z6492,Z3073,Z3073⟩⟩,⟨⟨Z694,Z4044,Z694,Z694⟩,⟨Z1533,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1533,Z1533⟩,⟨Z2503,(R Z5606 u96 96),Z2503,Z2503⟩,⟨Z3210,Z6819,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R (R Z7199 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z979,(R (R Z4274 u36 36) u86 86),Z979,Z979⟩,⟨(R Z1896 u38 38),(R Z5104 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),Z5862,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3618,Z7339,(R u79 Z331 79)⟩,⟨Z1300,(R Z4542 u96 96),Z1300,Z1300⟩,⟨(R u106 Z2167 106),(R (R Z5247 u84 84) u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2943 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3829,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z4780 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2342,(R (R Z5378 u36 36) u86 86),Z2342,Z2342⟩,⟨Z3105,Z6591,Z3105,Z3105⟩⟩,⟨⟨Z720,(R (R Z4082 u36 36) u76 76),Z720,Z720⟩,⟨(R Z1627 u24 24),(R (R Z4980 u76 76) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),(R Z5667 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3227,(R (R Z6908 u18 18) u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z155,Z3432,(R (R Z7229 u18 18) u82 82),Z155⟩,⟨(R Z1074 u86 86),Z4316,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5143 u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2793 102),(R (R Z5964 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u88 Z391 88),Z3665,Z7679,(R u88 Z391 88)⟩,⟨Z1330,(R Z4584 u36 36),Z1330,Z1330⟩,⟨(R u106 Z2183 106),(R (R Z5274 u36 36) u84 84),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2990 u42 42),(R (R Z6212 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z586,Z3868,Z586,Z586⟩,⟨Z1483,Z4879,Z1483,Z1483⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5495,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3121,Z6676,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z744 79),(R Z4126 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5011 u76 76) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2569 113),(R Z5726 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3249 127),Z6991,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3269 63),Z7107,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4184,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1814,(R Z5051 u76 76),Z1814,Z1814⟩,⟨Z2645,(R Z5776 u36 36),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3525,(R (R Z7254 u18 18) u82 82),(R u65 Z227 65)⟩,⟨Z1181,(R Z4432 u36 36),Z1181,Z1181⟩,⟨(R u104 Z2062 104),Z5188,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2855,Z6079,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3739,Z7792,(R u65 Z447 65)⟩,⟨Z1388,Z4701,Z1388,Z1388⟩,⟨Z2237,(R (R Z5317 u36 36) u86 86),Z2237,Z2237⟩,⟨(R u63 Z3025 63),Z6404,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3996,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5549 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3189,(R (R Z6751 u18 18) u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R (R Z7185 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z941,(R Z4238 u84 84),Z941,Z941⟩,⟨(R u104 Z1862 104),(R Z5075 u86 86),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2695 u84 84),Z5829,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u102 Z288 102),Z3575,(R (R Z7283 u18 18) u82 82),(R u102 Z288 102)⟩,⟨Z1282,Z4506,Z1282,Z1282⟩,⟨(R Z2107 u42 42),(R Z5222 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 Z2902 104),Z6136,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u106 Z495 106),Z3773,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1405,(R Z4745 u76 76),Z1405,Z1405⟩,⟨(R u106 Z2279 106),(R Z5360 u86 86),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3085,Z6539,Z3085,Z3085⟩⟩,⟨⟨Z703,(R (R Z4056 u76 76) u84 84),Z703,Z703⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z4950 u76 76) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2514 49),(R Z5615 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,Z6835,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R (R Z7216 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4290 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1906 102),Z5114,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),Z5868,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3633,Z7440,(R u79 Z341 79)⟩,⟨(R Z1309 u18 18),(R Z4550 u96 96),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2171 106),(R Z5257 u84 84),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2953 113),(R (R Z6187 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3842,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z4797 u86 86),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2347,(R Z5393 u86 86),Z2347,Z2347⟩,⟨Z3109,Z6611,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z726 15),(R Z4100 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R Z4988 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),Z5694,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3234 63),(R (R Z6913 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3451,(R (R Z7234 u18 18) u82 82),(R Z164 u36 36)⟩,⟨Z1086,Z4356,Z1086,Z1086⟩,⟨Z1977,(R Z5147 u96 96),Z1977,Z1977⟩,⟨(R u63 Z2808 63),Z5999,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3684,Z7686,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1337,Z4634,Z1337,Z1337⟩,⟨(R u106 Z2187 106),(R Z5288 u84 84),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2995,(R (R Z6220 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z590,Z3877,Z590,Z590⟩,⟨Z1493,Z4898,Z1493,Z1493⟩,⟨(R u102 Z2383 102),Z5518,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3127 63),Z6691,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5017 u36 36) u76 76),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2593 u82 82),(R Z5740 u96 96),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3253 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3258 127),(R (R Z7045 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z4146 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),(R Z5031 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),(R Z5748 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3460,(R (R Z7239 u18 18) u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z4380 u96 96),Z1129,Z1129⟩,⟨(R Z2001 u40 40),(R Z5154 u36 36),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2821 63),Z6031,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3703,Z7697,(R u1 Z414 1)⟩,⟨Z1343,Z4648,Z1343,Z1343⟩,⟨Z2193,(R Z5302 u84 84),Z2193,Z2193⟩,⟨(R u106 Z3003 106),(R (R Z6227 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z630 15),Z3883,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z4905 u76 76) u86 86),Z1499,Z1499⟩,⟨(R u102 Z2389 102),(R (R Z5532 u36 36) u96 96),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),Z6715,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3274 63),Z7168,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4191 u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1849 104),(R Z5061 u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2668 u36 36),(R Z5782 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z244,Z3538,(R (R Z7260 u18 18) u82 82),Z244⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4466,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5195 u84 84) u86 86),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6095,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z460,Z3758,Z460,Z460⟩,⟨Z1394,Z4714,Z1394,Z1394⟩,⟨Z2248,(R Z5337 u86 86),Z2248,Z2248⟩,⟨(R u127 Z3051 127),Z6448,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z686,(R Z4012 u36 36),Z686,Z686⟩,⟨Z1515,(R (R Z4933 u76 76) u84 84),Z1515,Z1515⟩,⟨Z2467,Z5576,Z2467,Z2467⟩,⟨Z3197,(R (R Z6759 u18 18) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R (R Z7191 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z963,(R Z4252 u84 84),Z963,Z963⟩,⟨Z1885,(R Z5082 u86 86),Z1885,Z1885⟩,⟨Z2700,Z5854,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3594,(R (R Z7288 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1288,(R (R Z4516 u36 36) u96 96),Z1288,Z1288⟩,⟨(R u106 Z2115 106),(R (R Z5236 u84 84) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2920 49),Z6163,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3799,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R Z4757 u96 96),Z1410,Z1410⟩,⟨Z2300,(R (R Z5369 u86 86) u96 96),Z2300,Z2300⟩,⟨Z3092,Z6555,Z3092,Z3092⟩⟩,⟨⟨Z710,(R Z4070 u76 76),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4969 u36 36) u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z5653 u36 36) u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,Z6899,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R (R Z7222 u18 18) u82 82),(R u65 Z127 65)⟩,⟨Z1049,(R Z4300 u86 86),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5130,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2753,(R (R Z5886 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z364,Z3642,Z7577,Z364⟩,⟨Z1317,(R Z4568 u36 36),Z1317,Z1317⟩,⟨(R u106 Z2176 106),(R (R Z5265 u84 84) u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2965,(R (R Z6196 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,⟨Z1470,(R Z4853 u96 96),Z1470,Z1470⟩,⟨Z2364,(R Z5412 u86 86),Z2364,Z2364⟩,⟨Z3114,Z6628,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z732 15),(R Z4112 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z5709 u36 36) u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3240 63),Z6960,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3262 127),(R (R Z7050 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4160,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5043 u76 76),Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R Z5762 u36 36),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3467,(R (R Z7244 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),Z4400,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),Z5179,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),Z6043,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3719,Z7710,(R u1 Z426 1)⟩,⟨Z1369,Z4682,Z1369,Z1369⟩,⟨Z2212,(R Z5306 u84 84),Z2212,Z2212⟩,⟨(R u106 Z3008 106),Z6244,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z645 79),Z3918,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R Z4916 u76 76),Z1503,Z1503⟩,⟨(R u106 Z2393 106),(R Z5540 u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3163 127),(R (R Z6731 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3295 127),(R (R Z7177 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4206 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1853,(R Z5067 u84 84),Z1853,Z1853⟩,⟨Z2679,(R Z5786 u36 36),Z2679,Z2679⟩⟩,⟨⟨(R Z269 u38 38),Z3560,(R (R Z7267 u18 18) u82 82),(R Z269 u38 38)⟩,⟨Z1254,(R Z4476 u36 36),Z1254,Z1254⟩,⟨(R u104 Z2074 104),(R (R Z5200 u84 84) u86 86),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2886,Z6107,Z2886,Z2886⟩⟩,⟨⟨(R Z481 u42 42),Z3762,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,Z4726,Z1398,Z1398⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5348 u86 86),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3062 127),Z6474,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4034,Z691,Z691⟩,⟨Z1519,(R (R Z4938 u76 76) u86 86),Z1519,Z1519⟩,⟨(R Z2478 u40 40),(R Z5603 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3203,(R (R Z6763 u18 18) u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3357,(R (R Z7196 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R Z967 u84 84),(R Z4264 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1892 u38 38),(R Z5086 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),Z5858,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3615,(R (R Z7292 u18 18) u82 82),(R u15 Z318 15)⟩,⟨Z1294,(R Z4536 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2164 106),(R Z5244 u84 84),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2930 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3823,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R (R Z4774 u36 36) u84 84),Z1414,Z1414⟩,⟨Z2319,(R (R Z5374 u36 36) u86 86),Z2319,Z2319⟩,⟨Z3099,Z6571,Z3099,Z3099⟩⟩,⟨⟨Z716,(R (R Z4078 u76 76) u96 96),Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4976 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R Z5661 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,(R (R Z6905 u18 18) u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R (R Z7226 u18 18) u82 82),Z139⟩,⟨(R Z1070 u86 86),(R Z4308 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5137,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2778 u38 38),Z5960,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u88 Z382 88),Z3649,Z7674,(R u88 Z382 88)⟩,⟨Z1324,(R Z4578 u36 36),Z1324,Z1324⟩,⟨(R u106 Z2180 106),(R (R Z5271 u36 36) u84 84),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2986 u42 42),(R (R Z6203 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z581,Z3863,Z581,Z581⟩,⟨Z1480,(R Z4864 u36 36),Z1480,Z1480⟩,⟨(R u106 Z2375 106),(R Z5416 u86 86),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3118,Z6669,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z741 15),(R Z4122 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5008 u76 76) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z5714 u36 36) u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3245 63),Z6986,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3266 63),Z7095,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4174,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1811,(R Z5047 u76 76),Z1811,Z1811⟩,⟨(R u113 Z2634 113),(R Z5767 u36 36),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3510,(R (R Z7248 u18 18) u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),Z4420,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5185,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2849 127),Z6059,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3729,Z7724,(R u65 Z440 65)⟩,⟨Z1376,Z4692,Z1376,Z1376⟩,⟨Z2224,(R Z5310 u84 84),Z2224,Z2224⟩,⟨Z3013,Z6276,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z656 79),Z3978,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5546 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z6746,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R (R Z7182 u18 18) u82 82),Z35⟩,⟨Z925,(R (R Z4216 u36 36) u84 84),Z925,Z925⟩,⟨(R u104 Z1857 104),(R Z5072 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2687,Z5824,Z2687,Z2687⟩⟩,⟨⟨(R u102 Z277 102),Z3566,(R (R Z7278 u18 18) u82 82),(R u102 Z277 102)⟩,⟨Z1264,Z4498,Z1264,Z1264⟩,⟨Z2096,(R (R Z5205 u84 84) u86 86),Z2096,Z2096⟩,⟨(R u104 Z2897 104),Z6131,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z485 u42 42),Z3767,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1402,(R (R Z4735 u76 76) u86 86),Z1402,Z1402⟩,⟨(R u106 Z2269 106),(R (R Z5353 u36 36) u86 86),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3074,Z6497,Z3074,Z3074⟩⟩,⟨⟨Z695,Z4048,Z695,Z695⟩,⟨Z1536,(R (R Z4944 u76 76) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R Z5607 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,Z6825,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R (R Z7200 u18 18) u82 82),(R u1 Z92 1)⟩,⟨Z980,(R (R Z4276 u36 36) u86 86),Z980,Z980⟩,⟨Z1897,(R Z5105 u36 36),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z5863,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3619,Z7341,(R u79 Z334 79)⟩,⟨Z1301,(R Z4544 u96 96),Z1301,Z1301⟩,⟨(R u106 Z2168 106),(R (R Z5248 u36 36) u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2946 113),(R (R Z6183 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3830,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z4781 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2343,(R (R Z5379 u36 36) u86 86),Z2343,Z2343⟩,⟨Z3106,Z6595,Z3106,Z3106⟩⟩,⟨⟨Z721,(R (R Z4084 u36 36) u76 76),Z721,Z721⟩,⟨(R Z1628 u24 24),(R (R Z4981 u36 36) u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),(R Z5668 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3228,(R (R Z6909 u18 18) u82 82),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z158,Z3433,(R (R Z7230 u18 18) u82 82),Z158⟩,⟨Z1075,(R Z4330 u36 36),Z1075,Z1075⟩,⟨(R u102 Z1969 102),(R Z5144 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2796 102),Z5980,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u104 Z392 104),Z3666,Z7682,(R u104 Z392 104)⟩,⟨Z1333,(R Z4588 u36 36),Z1333,Z1333⟩,⟨(R u106 Z2184 106),(R (R Z5275 u36 36) u84 84),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2991 u42 42),(R (R Z6215 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z587,Z3873,Z587,Z587⟩,⟨Z1490,Z4890,Z1490,Z1490⟩,⟨(R u106 Z2380 106),(R Z5510 u96 96),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3122,Z6683,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z746 79),(R Z4127 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5013 u36 36) u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R Z5727 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3250 127),Z7032,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3270 63),Z7115,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4186,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1815,(R Z5052 u76 76),Z1815,Z1815⟩,⟨Z2647,(R Z5777 u36 36),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3527,(R (R Z7255 u18 18) u82 82),(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),Z4448,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2063 104),Z5189,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2859,Z6080,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),Z3742,Z7838,(R u65 Z449 65)⟩,⟨Z1389,Z4704,Z1389,Z1389⟩,⟨Z2238,(R Z5328 u86 86),Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6412,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4002,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1511,(R (R (R Z4927 u36 36) u76 76) u84 84),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5550 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3191,(R (R Z6752 u18 18) u82 82),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,(R (R Z7186 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z943,(R Z4240 u84 84),Z943,Z943⟩,⟨(R u104 Z1863 104),(R Z5076 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2696 u84 84),Z5832,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u102 Z291 102),Z3578,(R (R Z7284 u18 18) u82 82),(R u102 Z291 102)⟩,⟨Z1283,Z4508,Z1283,Z1283⟩,⟨(R Z2108 u42 42),(R (R Z5224 u84 84) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2903 88),Z6139,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z502,Z3774,Z502,Z502⟩,⟨Z1406,(R Z4747 u76 76),Z1406,Z1406⟩,⟨(R u106 Z2280 106),(R Z5361 u86 86),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3086,Z6540,Z3086,Z3086⟩⟩,⟨⟨Z704,(R (R Z4058 u76 76) u86 86),Z704,Z704⟩,⟨(R Z1549 u96 96),(R (R Z4956 u36 36) u76 76),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2518 49),Z5627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3216,Z6838,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R (R Z7217 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z1023,(R Z4292 u86 86),Z1023,Z1023⟩,⟨Z1923,(R Z5116 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z5869,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3635,Z7442,(R u79 Z343 79)⟩,⟨(R Z1310 u18 18),(R Z4552 u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2172 106),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2955 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3845,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z4820,Z1447,Z1447⟩,⟨Z2348,(R Z5395 u86 86),Z2348,Z2348⟩,⟨Z3110,Z6612,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z727 15),(R Z4104 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z4989 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z5696,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3235 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3452,(R (R Z7235 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z1096,Z4364,Z1096,Z1096⟩,⟨Z1989,(R Z5149 u36 36),Z1989,Z1989⟩,⟨(R u63 Z2811 63),Z6012,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3686,Z7687,(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1338 u82 82),Z4636,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2188 106),(R Z5298 u84 84),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2997 106),(R (R Z6222 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z591,Z3878,Z591,Z591⟩,⟨Z1494,Z4899,Z1494,Z1494⟩,⟨Z2384,Z5519,Z2384,Z2384⟩,⟨(R u63 Z3128 63),Z6695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5018 u36 36) u76 76),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2594,(R Z5741 u96 96),Z2594,Z2594⟩,⟨(R u127 Z3254 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3259 127),(R (R Z7047 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4148 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),(R Z5032 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),(R Z5749 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3462,(R (R Z7240 u18 18) u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1141,(R Z4382 u36 36),Z1141,Z1141⟩,⟨(R Z2002 u40 40),(R Z5156 u36 36),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),(R (R Z6034 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3704,Z7699,(R u1 Z415 1)⟩,⟨Z1355,Z4676,Z1355,Z1355⟩,⟨Z2198,(R Z5303 u84 84),Z2198,Z2198⟩,⟨Z3004,(R (R Z6228 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z631 15),Z3885,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1500,(R (R Z4910 u76 76) u96 96),Z1500,Z1500⟩,⟨Z2390,(R Z5536 u96 96),Z2390,Z2390⟩,⟨(R u127 Z3153 127),Z6720,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),(R (R Z7173 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4198 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),(R (R Z5062 u84 84) u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2670 u36 36),(R Z5783 u36 36),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z247,Z3540,(R (R Z7263 u18 18) u82 82),Z247⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4468,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5196 u84 84) u86 86),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6100,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z462,Z3759,Z462,Z462⟩,⟨Z1395,Z4716,Z1395,Z1395⟩,⟨Z2249,(R Z5339 u86 86),Z2249,Z2249⟩,⟨(R u127 Z3056 127),Z6456,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4018,Z688,Z688⟩,⟨Z1516,(R (R Z4934 u76 76) u84 84),Z1516,Z1516⟩,⟨(R Z2475 u40 40),(R Z5588 u36 36),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3199,(R (R Z6760 u18 18) u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R (R Z7192 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4258 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1886,(R Z5083 u86 86),Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z5855,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3595,(R (R Z7289 u18 18) u82 82),(R u15 Z314 15)⟩,⟨Z1289,(R Z4522 u96 96),Z1289,Z1289⟩,⟨(R u106 Z2116 106),(R (R Z5237 u36 36) u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2921 49),Z6164,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨Z1411,(R Z4758 u36 36),Z1411,Z1411⟩,⟨Z2313,(R (R Z5370 u86 86) u96 96),Z2313,Z2313⟩,⟨Z3093,Z6559,Z3093,Z3093⟩⟩,⟨⟨Z711,(R Z4072 u76 76),Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4971 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z5655 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3221,(R (R Z6901 u18 18) u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3403,(R (R Z7223 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z1063,(R Z4302 u86 86),Z1063,Z1063⟩,⟨(R u102 Z1957 102),Z5134,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2768,Z5930,Z2768,Z2768⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3644,Z7638,(R (R Z377 u24 24) u40 40)⟩,⟨Z1318,(R Z4572 u36 36),Z1318,Z1318⟩,⟨(R u106 Z2177 106),(R (R Z5266 u84 84) u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2966,(R (R Z6198 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨Z578,Z3858,Z578,Z578⟩,⟨Z1471,(R Z4855 u96 96),Z1471,Z1471⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5413 u86 86),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3115,Z6656,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z734 15),(R Z4114 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5002 u36 36) u76 76) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z5711 u36 36) u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),Z6979,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3263 127),(R (R Z7051 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4168,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,(R Z5044 u76 76),Z1796,Z1796⟩,⟨(R u113 Z2624 113),(R Z5763 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3498,(R (R Z7245 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z4404,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,Z5181,Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6051,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z429,Z3722,Z7711,Z429⟩,⟨Z1370,Z4684,Z1370,Z1370⟩,⟨Z2214,(R Z5307 u84 84),Z2214,Z2214⟩,⟨Z3009,Z6255,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z646 79),Z3958,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R Z4917 u76 76),Z1504,Z1504⟩,⟨(R u102 Z2394 102),(R Z5541 u96 96),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3164 127),Z6736,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3296 127),(R (R Z7178 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4210 u84 84) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,(R Z5068 u84 84),Z1854,Z1854⟩,⟨Z2681,(R Z5787 u36 36),Z2681,Z2681⟩⟩,⟨⟨(R Z270 u38 38),Z3561,(R (R Z7268 u18 18) u82 82),(R Z270 u38 38)⟩,⟨Z1259,Z4482,Z1259,Z1259⟩,⟨(R u104 Z2076 104),(R (R Z5202 u84 84) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2891 104),Z6119,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z482 u42 42),Z3763,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1399,Z4732,Z1399,Z1399⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5349 u86 86),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3063 127),Z6476,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,Z4036,Z692,Z692⟩,⟨Z1520,(R (R Z4939 u76 76) u86 86),Z1520,Z1520⟩,⟨(R Z2479 u40 40),(R Z5604 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3208,Z6788,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R (R Z7197 u18 18) u82 82),Z88⟩,⟨Z969,(R Z4266 u86 86),Z969,Z969⟩,⟨(R Z1893 u38 38),(R Z5087 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z5859,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3616,Z7335,(R u15 Z320 15)⟩,⟨Z1295,(R Z4538 u96 96),Z1295,Z1295⟩,⟨(R u106 Z2165 106),(R Z5245 u84 84),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2932 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3826,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1424,(R Z4778 u84 84),Z1424,Z1424⟩,⟨Z2340,(R (R Z5376 u36 36) u86 86),Z2340,Z2340⟩,⟨Z3100,Z6584,Z3100,Z3100⟩⟩,⟨⟨Z718,(R (R Z4080 u76 76) u96 96),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4977 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z5662 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3225,(R (R Z6906 u18 18) u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z141,Z3418,(R (R Z7227 u18 18) u82 82),Z141⟩,⟨(R Z1071 u86 86),(R Z4310 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5138 u36 36) u96 96),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2782 102),(R (R Z5962 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3661,Z7676,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1326,(R Z4580 u36 36),Z1326,Z1326⟩,⟨(R u106 Z2181 106),(R (R Z5272 u36 36) u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2988 u42 42),(R (R Z6204 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z583,Z3864,Z583,Z583⟩,⟨Z1481,(R Z4866 u36 36),Z1481,Z1481⟩,⟨Z2377,(R Z5444 u36 36),Z2377,Z2377⟩,⟨Z3119,Z6672,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z742 79),(R Z4124 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R (R Z5009 u76 76) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R (R Z5715 u36 36) u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),Z6989,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3267 63),Z7098,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4176,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1812,(R Z5049 u76 76),Z1812,Z1812⟩,⟨(R u113 Z2635 113),(R Z5774 u36 36),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,(R (R Z7251 u18 18) u82 82),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R Z4426 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5186,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2850 127),Z6063,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3733,Z7727,(R u65 Z441 65)⟩,⟨Z1381,Z4694,Z1381,Z1381⟩,⟨Z2225,(R Z5311 u84 84),Z2225,Z2225⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),(R Z3986 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,(R (R Z4923 u76 76) u84 84),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5547 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,(R (R Z6748 u18 18) u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R (R Z7183 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z926,(R Z4230 u84 84),Z926,Z926⟩,⟨Z1859,(R Z5073 u86 86),Z1859,Z1859⟩,⟨Z2690,Z5826,Z2690,Z2690⟩⟩,⟨⟨(R u102 Z282 102),Z3572,(R (R Z7281 u18 18) u82 82),(R u102 Z282 102)⟩,⟨Z1265,Z4500,Z1265,Z1265⟩,⟨(R Z2104 u42 42),(R (R Z5206 u84 84) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2898 88),Z6132,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z491,Z3769,Z491,Z491⟩,⟨Z1403,(R (R Z4740 u76 76) u96 96),Z1403,Z1403⟩,⟨(R u106 Z2270 106),(R Z5355 u86 86),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3082,Z6516,Z3082,Z3082⟩⟩,⟨⟨Z697,(R Z4052 u76 76),Z697,Z697⟩,⟨Z1545,(R (R Z4948 u76 76) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2510 49),(R Z5611 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3212,Z6827,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3378,(R (R Z7201 u18 18) u82 82),(R u1 Z101 1)⟩,⟨Z990,(R Z4282 u86 86),Z990,Z990⟩,⟨(R u102 Z1899 102),Z5109,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z5864,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3620,Z7348,(R u79 Z335 79)⟩,⟨Z1304,(R Z4546 u96 96),Z1304,Z1304⟩,⟨(R u106 Z2169 106),(R Z5254 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2947 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3831,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4783 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2344,(R (R Z5380 u36 36) u86 86),Z2344,Z2344⟩,⟨Z3107,Z6600,Z3107,Z3107⟩⟩,⟨⟨Z722,(R Z4092 u76 76),Z722,Z722⟩,⟨Z1629,(R Z4985 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R Z5671 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3229,(R (R Z6911 u18 18) u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z162,Z3434,(R (R Z7232 u18 18) u82 82),Z162⟩,⟨Z1084,(R Z4332 u36 36),Z1084,Z1084⟩,⟨(R u102 Z1970 102),(R Z5145 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2801 u86 86),Z5991,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u88 Z393 88),Z3668,Z7684,(R u88 Z393 88)⟩,⟨(R Z1335 u82 82),Z4628,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2185 106),(R (R Z5276 u36 36) u84 84),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2992,(R (R Z6216 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z588,Z3874,Z588,Z588⟩,⟨Z1491,Z4892,Z1491,Z1491⟩,⟨(R u106 Z2381 106),(R Z5511 u36 36),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3123,Z6684,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z747 79),(R Z4128 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5015 u36 36) u76 76),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2572 113),(R Z5728 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3251 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3271 63),Z7119,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4188,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5053 u76 76),Z1817,Z1817⟩,⟨Z2654,(R Z5778 u36 36),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z237 65),Z3528,(R (R Z7256 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4450,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2066 104),Z5191,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2870,Z6084,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z7846,(R u65 Z450 65)⟩,⟨Z1390,Z4708,Z1390,Z1390⟩,⟨Z2240,(R (R Z5329 u86 86) u96 96),Z2240,Z2240⟩,⟨(R u127 Z3045 127),Z6416,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,(R Z4006 u96 96),Z669,Z669⟩,⟨Z1512,(R (R Z4929 u76 76) u84 84),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5560,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R (R Z6753 u18 18) u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R (R Z7187 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z960,(R Z4246 u84 84),Z960,Z960⟩,⟨Z1864,(R (R Z5077 u86 86) u96 96),Z1864,Z1864⟩,⟨(R Z2697 u84 84),Z5833,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z294 u86 86),Z3579,(R (R Z7285 u18 18) u82 82),(R Z294 u86 86)⟩,⟨Z1285,Z4510,Z1285,Z1285⟩,⟨(R u106 Z2110 106),(R (R Z5225 u36 36) u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6152,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u106 Z503 106),Z3793,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1407,(R Z4749 u76 76),Z1407,Z1407⟩,⟨(R u106 Z2282 106),(R Z5362 u86 86),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,Z6548,Z3087,Z3087⟩⟩,⟨⟨Z705,(R (R Z4060 u76 76) u86 86),Z705,Z705⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z4962 u76 76),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2520 49),Z5628,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3217,Z6876,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,(R (R Z7218 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1025,(R Z4294 u86 86),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5122,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2744 113),Z5870,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3637,Z7572,(R u79 Z344 79)⟩,⟨Z1311,(R Z4558 u36 36),Z1311,Z1311⟩,⟨(R u106 Z2173 106),(R (R Z5260 u84 84) u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2956 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3847,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R Z4828 u36 36),Z1452,Z1452⟩,⟨Z2351,(R Z5404 u86 86),Z2351,Z2351⟩,⟨Z3111,Z6615,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z728 15),(R Z4106 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4992 u36 36) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),Z5699,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3237 63),(R (R Z6915 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3454,(R (R Z7236 u18 18) u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4368,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1990,(R Z5151 u36 36),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6019,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3697,Z7688,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1339 u82 82),Z4638,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2189,(R Z5299 u84 84),Z2189,Z2189⟩,⟨Z2998,(R (R Z6223 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1495,Z4901,Z1495,Z1495⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5521 u96 96),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3136 63),Z6703,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5019 u36 36) u76 76),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2595 49),(R Z5744 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3255 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3260 127),(R (R Z7048 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4152 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),(R Z5034 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),(R Z5750 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3464,(R (R Z7242 u18 18) u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨Z1142,(R Z4384 u36 36),Z1142,Z1142⟩,⟨(R u104 Z2004 104),Z5168,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2834 127),(R (R Z6035 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3706,Z7704,(R u1 Z421 1)⟩,⟨Z1364,Z4678,Z1364,Z1364⟩,⟨Z2203,(R Z5304 u84 84),Z2203,Z2203⟩,⟨(R u106 Z3005 106),(R (R Z6231 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z632 15),Z3886,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1501,(R (R Z4911 u36 36) u76 76),Z1501,Z1501⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5538 u96 96),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3154 127),Z6722,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),(R (R Z7175 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4200 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),(R (R Z5063 u36 36) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2671 u36 36),(R Z5784 u36 36),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z249,Z3542,(R (R Z7264 u18 18) u82 82),Z249⟩,⟨Z1235,(R Z4470 u96 96),Z1235,Z1235⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6103 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z470,Z3760,Z470,Z470⟩,⟨Z1396,Z4720,Z1396,Z1396⟩,⟨Z2252,(R (R Z5341 u86 86) u96 96),Z2252,Z2252⟩,⟨(R u127 Z3057 127),Z6464,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4020,Z689,Z689⟩,⟨Z1517,(R (R Z4935 u76 76) u84 84),Z1517,Z1517⟩,⟨(R Z2476 u40 40),(R (R Z5598 u36 36) u96 96),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3200,(R (R Z6761 u18 18) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R (R Z7193 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R Z965 u84 84),(R Z4260 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1887,(R Z5084 u86 86),Z1887,Z1887⟩,⟨(R u49 Z2707 49),Z5856,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3613,(R (R Z7290 u18 18) u82 82),(R u15 Z315 15)⟩,⟨Z1291,(R Z4524 u96 96),Z1291,Z1291⟩,⟨Z2135,(R Z5239 u84 84),Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z6168,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3813,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1412,Z4762,Z1412,Z1412⟩,⟨Z2317,(R (R Z5371 u86 86) u96 96),Z2317,Z2317⟩,⟨Z3094,Z6563,Z3094,Z3094⟩⟩,⟨⟨Z714,(R Z4074 u76 76),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4973 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z5659 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3222,(R (R Z6902 u18 18) u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R (R Z7224 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z1064,(R Z4304 u86 86),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5135,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2774 u38 38),Z5934,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3645,Z7650,(R (R Z378 u24 24) u40 40)⟩,⟨Z1320,(R Z4574 u36 36),Z1320,Z1320⟩,⟨(R u106 Z2178 106),(R (R Z5267 u84 84) u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2976,(R (R Z6199 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,⟨Z1478,(R Z4862 u36 36),Z1478,Z1478⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5414 u86 86),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3116,Z6659,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z735 15),(R Z4116 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5006 u76 76) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z5712 u36 36) u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3242 63),Z6982,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,(R (R Z7052 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4170,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,(R Z5045 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2632 113),(R Z5764 u36 36),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3505,(R (R Z7246 u18 18) u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),Z4408,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5182,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2846 127),Z6052,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3725,Z7721,(R u65 Z434 65)⟩,⟨Z1371,Z4686,Z1371,Z1371⟩,⟨Z2217,(R Z5308 u84 84),Z2217,Z2217⟩,⟨(R u106 Z3010 106),Z6256,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3970,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1505,(R Z4919 u76 76),Z1505,Z1505⟩,⟨Z2401,(R Z5543 u36 36),Z2401,Z2401⟩,⟨(R u127 Z3165 127),Z6737,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3316 u96 96),(R (R Z7179 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z917,(R (R Z4212 u84 84) u96 96),Z917,Z917⟩,⟨(R u104 Z1855 104),(R Z5069 u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2684,(R Z5788 u36 36),Z2684,Z2684⟩⟩,⟨⟨(R Z272 u38 38),Z3563,(R (R Z7269 u18 18) u82 82),(R Z272 u38 38)⟩,⟨Z1260,Z4492,Z1260,Z1260⟩,⟨(R u104 Z2081 104),(R (R Z5203 u84 84) u86 86),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2892 88),Z6120,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z483 u42 42),Z3764,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1400,(R Z4733 u76 76),Z1400,Z1400⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5350 u86 86),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3071,Z6488,Z3071,Z3071⟩⟩,⟨⟨Z693,Z4038,Z693,Z693⟩,⟨Z1532,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1532,Z1532⟩,⟨(R u104 Z2491 104),(R Z5605 u96 96),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3209,Z6818,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R (R Z7198 u18 18) u82 82),(R u1 Z89 1)⟩,⟨Z978,(R (R Z4270 u86 86) u96 96),Z978,Z978⟩,⟨(R Z1894 u38 38),Z5103,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),Z5860,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3617,Z7337,(R u79 Z328 79)⟩,⟨Z1298,(R Z4540 u96 96),Z1298,Z1298⟩,⟨(R u106 Z2166 106),(R Z5246 u84 84),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2940 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3827,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z4779 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2341,(R (R Z5377 u36 36) u86 86),Z2341,Z2341⟩,⟨Z3101,Z6587,Z3101,Z3101⟩⟩,⟨⟨Z719,(R (R Z4081 u36 36) u76 76),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4978 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R Z5664 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3226,(R (R Z6907 u18 18) u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z152,Z3420,(R (R Z7228 u18 18) u82 82),Z152⟩,⟨(R Z1072 u86 86),(R Z4312 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5140 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),(R (R Z5963 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z390,Z3663,Z7677,Z390⟩,⟨Z1327,(R Z4582 u36 36),Z1327,Z1327⟩,⟨(R u106 Z2182 106),(R (R Z5273 u36 36) u84 84),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2989 u42 42),(R (R Z6211 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z585,Z3866,Z585,Z585⟩,⟨Z1482,(R Z4867 u36 36),Z1482,Z1482⟩,⟨Z2378,(R Z5472 u36 36),Z2378,Z2378⟩,⟨Z3120,Z6675,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z743 79),(R Z4125 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5010 u76 76) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2568 113),(R (R Z5716 u36 36) u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3248 127),Z6990,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),Z7101,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4178,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1813,(R Z5050 u76 76),Z1813,Z1813⟩,⟨(R u113 Z2636 113),(R Z5775 u36 36),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3521,(R (R Z7252 u18 18) u82 82),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z4428 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2061 104),Z5187,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2852 127),Z6071,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3735,Z7728,(R u65 Z446 65)⟩,⟨Z1382,Z4696,Z1382,Z1382⟩,⟨Z2236,(R Z5312 u84 84),Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z6348,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3988 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,(R (R Z4924 u76 76) u84 84),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5548 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3183,(R (R Z6749 u18 18) u82 82),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R Z7184 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z940,(R Z4232 u84 84),Z940,Z940⟩,⟨(R u104 Z1861 104),(R Z5074 u86 86),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2694,Z5828,Z2694,Z2694⟩⟩,⟨⟨Z284,Z3574,(R (R Z7282 u18 18) u82 82),Z284⟩,⟨Z1267,Z4502,Z1267,Z1267⟩,⟨(R Z2105 u42 42),(R (R Z5207 u84 84) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6135,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u106 Z492 106),Z3771,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1404,(R (R Z4741 u36 36) u76 76),Z1404,Z1404⟩,⟨(R u106 Z2271 106),(R Z5359 u86 86),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3083,Z6535,Z3083,Z3083⟩⟩,⟨⟨Z702,(R (R Z4054 u76 76) u84 84),Z702,Z702⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z4949 u76 76) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2511 49),(R Z5613 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3213,Z6834,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,(R (R Z7215 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4284 u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z1905 102),Z5110,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),Z5865,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3632,Z7349,(R u79 Z340 79)⟩,⟨Z1307,(R Z4548 u96 96),Z1307,Z1307⟩,⟨(R u106 Z2170 106),(R Z5255 u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3832,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z4789 u36 36) u86 86),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2345,(R (R Z5381 u36 36) u86 86),Z2345,Z2345⟩,⟨Z3108,Z6607,Z3108,Z3108⟩⟩,⟨⟨Z723,(R Z4098 u76 76),Z723,Z723⟩,⟨(R Z1630 u24 24),(R Z4987 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),Z5683,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),(R (R Z6912 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,(R (R Z7233 u18 18) u82 82),(R Z163 u36 36)⟩,⟨Z1085,Z4340,Z1085,Z1085⟩,⟨(R u102 Z1975 102),(R Z5146 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,Z5992,Z2806,Z2806⟩⟩,⟨⟨(R u104 Z394 104),Z3680,Z7685,(R u104 Z394 104)⟩,⟨(R Z1336 u82 82),Z4632,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2186 106),(R Z5286 u84 84),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2994 106),(R (R Z6219 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z589,Z3875,Z589,Z589⟩,⟨Z1492,Z4894,Z1492,Z1492⟩,⟨(R u102 Z2382 102),Z5517,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3124,Z6688,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),Z4132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5016 u36 36) u76 76),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2573 113),(R Z5739 u96 96),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3252 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3272 63),Z7126,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R (R Z4189 u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1845 104),(R Z5054 u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2656,(R Z5779 u36 36),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z238 65),Z3531,(R (R Z7257 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4456,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5192,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2880 u40 40),Z6087,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z4710,Z1392,Z1392⟩,⟨Z2241,(R (R Z5330 u36 36) u86 86),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6428,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,(R Z4008 u96 96),Z671,Z671⟩,⟨Z1513,(R (R Z4931 u76 76) u84 84),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5562,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R (R Z6754 u18 18) u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R (R Z7189 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z961,(R Z4248 u84 84),Z961,Z961⟩,⟨Z1868,(R (R Z5078 u36 36) u86 86),Z1868,Z1868⟩,⟨(R Z2698 u84 84),Z5834,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z300,Z3589,(R (R Z7286 u18 18) u82 82),Z300⟩,⟨Z1286,Z4512,Z1286,Z1286⟩,⟨(R u106 Z2112 106),(R Z5231 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6155,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u106 Z504 106),Z3794,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1408,(R Z4751 u84 84),Z1408,Z1408⟩,⟨(R Z2293 u76 76),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3088,Z6551,Z3088,Z3088⟩⟩,⟨⟨Z708,(R Z4064 u76 76),Z708,Z708⟩,⟨(R Z1551 u86 86),(R Z4966 u76 76),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2524 49),Z5639,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3218,(R (R Z6884 u18 18) u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R (R Z7219 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z1046,(R Z4296 u86 86),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5127 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2745 113),Z5871,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3639,Z7574,(R u79 Z346 79)⟩,⟨(R Z1314 u18 18),(R Z4560 u36 36),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2174 106),(R (R Z5262 u84 84) u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2958 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z569,Z3848,Z569,Z569⟩,⟨Z1464,(R Z4839 u36 36),Z1464,Z1464⟩,⟨Z2352,(R Z5408 u86 86),Z2352,Z2352⟩,⟨Z3112,Z6619,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z730 15),(R Z4108 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4996 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z5701,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3456,(R (R Z7237 u18 18) u82 82),(R Z189 u76 76)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4374,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1996,(R Z5152 u36 36),Z1996,Z1996⟩,⟨(R u63 Z2815 63),Z6023,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3699,Z7691,Z406⟩,⟨(R Z1340 u82 82),Z4640,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2191,(R Z5300 u84 84),Z2191,Z2191⟩,⟨(R u106 Z3001 106),(R (R Z6224 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z621 15),Z3880,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z4903,Z1496,Z1496⟩,⟨(R u106 Z2386 106),(R Z5522 u36 36),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3140 63),Z6713,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4142,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R (R Z5020 u36 36) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z5746 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3256 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33041 ok33041)
