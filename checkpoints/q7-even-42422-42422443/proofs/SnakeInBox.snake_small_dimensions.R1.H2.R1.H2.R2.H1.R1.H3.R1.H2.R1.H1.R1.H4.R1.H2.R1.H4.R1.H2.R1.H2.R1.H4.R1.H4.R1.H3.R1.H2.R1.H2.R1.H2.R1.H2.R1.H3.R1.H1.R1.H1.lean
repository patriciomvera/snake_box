import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 7674692302657953431590) (lf 57349)) (node (lf 103914386186381) (lf 16107724912) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 123156577386536) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218653) (lf 1004417076045676564) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 92919001325701) (lf 3375425) (lf 111063023042616) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 6862972500923845558288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027366541) (lf 1080983764853276716) (lf 14027366541) (lf 14027366541)) (node (lf 16040911015) (lf 13154902084) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817677) (lf 3178861) (lf 129755928952906) (lf 114909770817677)) (node (lf 131403384971431) (lf 1080947480969183256) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 8265096210403906191418) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194287) (lf 7969741112153366380552) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 8855256896282189807644) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 9298239990318203011150) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905708208312) (lf 7969840193544191967244) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1204363) (lf 3178773) (lf 7969822195638356869162) (lf 1204363)) (node (lf 221207) (lf 1080981571400237142) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1080959575597105196) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537232) (lf 1004410480452206634) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11476770955) (lf 3293511) (lf 7674728343549600366652) (lf 11476770955)) (node (lf 57728185999399) (lf 1116971880478670864) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806795) (lf 1080959575597252654) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905372803301) (lf 1062972121162809418) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3219847) (lf 8707908158857985982556) (lf 12013707411)) (node (lf 7583834159) (lf 10201071640) (lf 7583834159) (lf 7583834159)) (node (lf 46734814781461) (lf 981901273039798336) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161873) (lf 7231970428395444469768) (lf 7584161873) (lf 7584161873))) (node (node (lf 101715094462601) (lf 117660831105068) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023577) (lf 116558702215196) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 8855446081551400173658) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 120955675049996) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1155205) (lf 3408159) (lf 129753781469226) (lf 1155205)) (node (lf 1826959) (lf 7895891089861657165840) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1080966172666970156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 942187) (lf 11946156082) (lf 942187) (lf 942187))) (node (node (lf 10537246859) (lf 3227987) (lf 115461338054716) (lf 10537246859)) (node (lf 1044936279962468488) (lf 8265123208911926280208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 9150548926545760272430) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040960235) (lf 14093639762) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 878297594512916496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 9150548914451132366872) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 136353267253326) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577880243) (lf 118756383326216) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822190145161576584) (lf 107214598045750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33539064422427) (lf 9298167905236374257692) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104999932092) (lf 7231970434992514236436) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 129754318340146) (lf 13356032135)) (node (lf 10805780625) (lf 756683906530738192) (lf 10805780625) (lf 10805780625)) (node (lf 13893197963) (lf 15033172012) (lf 13893197963) (lf 13893197963)) (node (lf 7315693637) (lf 1004413780195098684) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892706443) (lf 3277149) (lf 120959433146436) (lf 13892706443)) (node (lf 33538124898317) (lf 9150287705672744402968) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 1135007169977516086) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13429788193594314358828) (lf 15839518828) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14295474325) (lf 13087473688) (lf 14295474325) (lf 14295474325)) (node (lf 12685041813) (lf 85766202294300) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061472918) (lf 138553498501216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 1080971125435793466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 8855220874082240544808) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 882810539720867852) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 8117540251321749930004) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 548869) (lf 3178761) (lf 107763280150566) (lf 548869)) (node (lf 103914386137229) (lf 963883583041880142) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 8855392010868080934952) (lf 516151) (lf 516151)) (node (lf 16980353181) (lf 12819005460) (lf 16980353181) (lf 16980353181))) (node (node (lf 756683911430455428) (lf 3522881) (lf 8707800052675719594040) (lf 756683911430455428)) (node (lf 100616656707719) (lf 819734301314039824) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611397) (lf 1135030259721961516) (lf 15906611397) (lf 15906611397)) (node (lf 9076870068535266164902) (lf 936857586962661446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936828446616682632) (lf 3342701) (lf 8560280156475442823248) (lf 936828446616682632)) (node (lf 1071961176664260774) (lf 95667712540696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 9298239979323086733370) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040911023) (lf 7674611221371986198536) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043033) (lf 8855419056655101018196) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615707) (lf 103363488743436) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 3293461) (lf 7969840210036866383914) (lf 1089541)) (node (lf 1319063) (lf 1117012567442522202) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 100059853537324) (lf 1728707) (lf 1728707)) (node (lf 123709890961617) (lf 936853737262678058) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624369291) (lf 3244363) (lf 7969885255928744820796) (lf 13624369291)) (node (lf 7046766601) (lf 119856431841296) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465358) (lf 117659421818926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621465828) (lf 1004418179583852624) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 7583670313) (lf 1134990677303099416) (lf 7583670313) (lf 7583670313)) (node (lf 51132995510293) (lf 1135024762163740736) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 8707709954294892953608) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307817394325) (lf 131954482479148) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622839) (lf 136349911810076) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 9298240000213807661152) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727731888189) (lf 7674593213570546450452) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1613957) (lf 3162407) (lf 103366038880306) (lf 1613957)) (node (lf 2214830097) (lf 6198808649475800924176) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 113254932676652) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990885) (lf 1004413779926663224) (lf 1990885) (lf 1990885))) (node (node (lf 10537246853) (lf 3359063) (lf 8560280145480326545468) (lf 10537246853)) (node (lf 90068884532266470469812234) (lf 8855446040869469945872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271052884099088) (lf 9150593962542034059310) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943819) (lf 14497079384) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 13087408144) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 8855446045267516456984) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 131955623329876) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1126035163082014898) (lf 127552476479496) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 6107144219) (lf 963877534855512118) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 837761893560320040) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 1004417075240370184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 103364025614356) (lf 1007735) (lf 1007735)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 7674692312553558081592) (lf 22541666230281)) (node (lf 319523) (lf 819734300642869264) (lf 319523) (lf 319523)) (node (lf 14027415749) (lf 954876376337989676) (lf 14027415749) (lf 14027415749)) (node (lf 15906676933) (lf 12819333180) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 114362497499206) (lf 7600842263877932630150)) (node (lf 7315365933) (lf 756688304577249304) (lf 7315365933) (lf 7315365933)) (node (lf 50033483997203) (lf 8855392018564662329398) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104396091621) (lf 7674476113383164837896) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691192343) (lf 981891931351760920) (lf 3691192343) (lf 3691192343)) (node (lf 1515669) (lf 963856087935975452) (lf 1515669) (lf 1515669)) (node (lf 66526426882133) (lf 8043735292514105196622) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 8707628891700623392780) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 116561319460928) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 8855256902879259574312) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 1004417075508805644) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 8707854076080038838292) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 6936696433977169445004) (lf 963886881576763476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 9298239969427482083368) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 1004421475300212774) (lf 778327) (lf 778327))) (node (node (lf 1138699) (lf 3227973) (lf 8117540271112959230008) (lf 1138699)) (node (lf 1035923583082487942) (lf 837748699823554576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062970472298791108) (lf 819750793988456494) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 108807751488355205487820840) (lf 13288128575) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1204243) (lf 3539315) (lf 129756331606096) (lf 1204243)) (node (lf 3154485289) (lf 9150368770466037219352) (lf 3154485289) (lf 3154485289)) (node (lf 8929206032956583854226) (lf 14630469696) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584211053) (lf 6936804508817045258248) (lf 7584211053) (lf 7584211053))) (node (node (lf 48932092846089) (lf 13087604776) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558569) (lf 927827290380304412) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904298930329) (lf 9150593983432754987092) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980599019) (lf 7969930265536739541004) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 103365502009386) (lf 1409392645)) (node (lf 1269911) (lf 1135030264486920288) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 1080963973643681836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1013431976714764448) (lf 12819185706) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 24740957921293) (lf 3457359) (lf 8560199080687033729084) (lf 24740957921293)) (node (lf 15637749927) (lf 138548129792016) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 138550143057966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465768) (lf 1044949475577888848) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 4362412049) (lf 123155503644696) (lf 4362412049) (lf 4362412049)) (node (lf 119311307530389) (lf 1117015860944044096) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124990160) (lf 7969930263337716285448) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 101715631349897) (lf 107214061174830) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 8855364982673246896156) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439179) (lf 860268901815189512) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227422780) (lf 7969759133148945661972) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 7969930286427460468786) (lf 4765048839)) (node (lf 4362346521) (lf 7600761199080276983824) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 123151745286188) (lf 1663051) (lf 1663051)) (node (lf 1892547) (lf 972882535221231672) (lf 1892547) (lf 1892547))) (node (node (lf 5301723147) (lf 3539287) (lf 129754989428796) (lf 5301723147)) (node (lf 102266259726474) (lf 9298239956233342550032) (lf 102266259726474) (lf 102266259726474)) (node (lf 16174948559) (lf 8855274924974350483510) (lf 16174948559) (lf 16174948559)) (node (lf 15772246187) (lf 14764728412) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321931657349) (lf 1008913528579162128) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308920467) (lf 9298275989428408090648) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 131955757547606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 7231790286609372577804) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537361547) (lf 1116999922186387510) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 1008898681950535720) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1062954524547579912) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 108861583835156) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 8560136028093227171896) (lf 9740061028098481635332)) (node (lf 1876137) (lf 927820693310373904) (lf 1876137) (lf 1876137)) (node (lf 14832722117) (lf 981901273039798316) (lf 14832722117) (lf 14832722117)) (node (lf 7047274567) (lf 1004411581708681284) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3539297) (lf 127556637229126) (lf 44531361882121)) (node (lf 1433647) (lf 9150341748868272947224) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 12482773050) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 1116978477548273692) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 8265105228598277226574) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 7674674273965792755724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127537679366701088780) (lf 131954482479168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 954855485616947240) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353243) (lf 12818939916) (lf 16980353243) (lf 16980353243)) (node (lf 8657969217) (lf 129752305074196) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 120957419880486) (lf 1597573)) (node (lf 8117414155484147122316) (lf 1117009268907638868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 11677319212) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 860285396771553322) (lf 1827031) (lf 1827031))) (node (node (lf 5033385995) (lf 3162439) (lf 120958627840056) (lf 5033385995)) (node (lf 3825541159) (lf 963849490866372624) (lf 3825541159) (lf 3825541159)) (node (lf 1062970471896088716) (lf 11677466670) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13282196226605860028456) (lf 936859785985917002) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5570453523) (lf 3449251) (lf 129756465823826) (lf 5570453523)) (node (lf 4362461225) (lf 9150404799263056248856) (lf 4362461225) (lf 4362461225)) (node (lf 48933972369477) (lf 16912449600) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584194665) (lf 7969822176946659196936) (lf 7584194665) (lf 7584194665))) (node (node (lf 84628054252200188107194376) (lf 107214866432044) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136297) (lf 1080949679992602652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117012018962530456) (lf 8855446079352376918102) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16846315707) (lf 115458116829196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 7969930282029413957674) (lf 10000343173)) (node (lf 1237135) (lf 6420151563962208682000) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 12482723884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 1004418177570586674) (lf 876645) (lf 876645))) (node (node (lf 9887652997285959254020) (lf 3260753) (lf 8560226102284798001212) (lf 9887652997285959254020)) (node (lf 12416524425) (lf 8043735258429244735504) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092016033906830) (lf 8855392014166615818286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255283307) (lf 14966980688) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124825265393434640) (lf 8265069170114444247064) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237829) (lf 117661569302606) (lf 121510599237829) (lf 121510599237829)) (node (lf 8255332403) (lf 114358336749576) (lf 8255332403) (lf 8255332403))) (node (node (lf 6789122479188201341064) (lf 981891932828155950) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1116994424628641944) (lf 9298113862040845713436) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 138003407855819) (lf 860288693024784392) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 7674674278363839266836) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 115460666966066) (lf 13355786375)) (node (lf 6510092321) (lf 9150287701274697891856) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 13825065004) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1089999768121016514) (lf 12819300408) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 9731956871) (lf 3391835) (lf 8707800059272789360708) (lf 9731956871)) (node (lf 1053944579064422538) (lf 702645109048705048) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16175079633) (lf 981884780365217846) (lf 16175079633) (lf 16175079633)) (node (lf 13429788193594314408036) (lf 15570108511) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117108257235077) (lf 107212584615960) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376620322962) (lf 8855193845887406506012) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748119) (lf 136354072559706) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 81373255860236) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 783718698434543656) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 860268902083624972) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 8707800032884510294036) (lf 2023615) (lf 2023615)))) (node (node (node (lf 92918464454791) (lf 3440955) (lf 8707746009480191049784) (lf 92918464454791)) (node (lf 30239724216359) (lf 1008885487811002384) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722061) (lf 1135023662652096556) (lf 14832722061) (lf 14832722061)) (node (lf 16577798375) (lf 1004417079266902084) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059469) (lf 3211625) (lf 115462277578826) (lf 114908697059469)) (node (lf 3154436111) (lf 83567179038744) (lf 3154436111) (lf 3154436111)) (node (lf 133605092925651) (lf 1116994970222854202) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159251) (lf 107212853215260) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 8043564128240474112028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769369) (lf 9298140911126400680014) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775325369) (lf 101164465455116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736230924) (lf 14228676692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 1116985074618204200) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 1004403881905946644) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195139) (lf 7969822193439333613606) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560136018197622521894) (lf 90117)) (node (lf 88521223348365) (lf 16644595832) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 131952670539816) (lf 138551150198940) (lf 138551150198940)) (node (lf 16980353237) (lf 1004421474092253204) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001391241) (lf 3408193) (lf 7969930289725995352120) (lf 92919001391241)) (node (lf 100617059377319) (lf 783705504295010320) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611409) (lf 1135026961187029036) (lf 15906611409) (lf 15906611409)) (node (lf 16577781959) (lf 13154115652) (lf 16577781959) (lf 16577781959))) (node (node (lf 114909770817673) (lf 3195245) (lf 7969939310119389642832) (lf 114909770817673)) (node (lf 131403384971407) (lf 1116976278525018136) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 8855419042361449857082) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 8117315064743311228936) (lf 16040943823) (lf 16040943823))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 9150404801462079504412) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764505) (lf 8265105231896812109908) (lf 119311441764505) (lf 119311441764505)) (node (lf 1121531562716496056) (lf 8117414146134136815628) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597579) (lf 3195157) (lf 8707691958588081111082) (lf 1597579)) (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1116988373152940076) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537184) (lf 891817740988891178) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 13624254603) (lf 3342663) (lf 8560172059089269456956) (lf 13624254603)) (node (lf 57727112241161) (lf 1134986279256588304) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 1116988373153087534) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388457) (lf 13556596799) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 3375485) (lf 127558113624156) (lf 14161191059)) (node (lf 7583686673) (lf 1008889885857677336) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076869) (lf 1008922871206674496) (lf 51133264076869) (lf 51133264076869)) (node (lf 111225898279995991999184976) (lf 7674692286165279014920) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 119307280507017) (lf 119859854393388) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524279021593) (lf 119857237147676) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626206978123) (lf 9298167939321234718810) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 127552744914956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 7969822200036403380274) (lf 13221601413)) (node (lf 8191210140627507527822) (lf 8264825971336519286800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1116994970222805036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720901) (lf 3277139) (lf 8117540273311982485564) (lf 86321394720901)) (node (lf 1400875) (lf 8855419019271705673744) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 8265123225404600696878) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846266603) (lf 14966997074) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981046451145187332) (lf 878301992559493136) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11289920813158002606098) (lf 8265123213309972791320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8117540287063797563540) (lf 117661971955796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315731) (lf 8560280116893024223240) (lf 16846315731) (lf 16846315731))) (node (node (lf 7969822190145161560200) (lf 13087719478) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67624059232299) (lf 9298239962830412316700) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191345281055680184474) (lf 909832137216704520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548160517701820) (lf 7674692292762348781588) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 7231970454783723536440) (lf 7305658333200028598407)) (node (lf 15100813465) (lf 92368640737296) (lf 15100813465) (lf 15100813465)) (node (lf 15772377291) (lf 16107044908) (lf 15772377291) (lf 15772377291)) (node (lf 15906709733) (lf 1004417078730031164) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3318163) (lf 127556503011396) (lf 11745222791)) (node (lf 59927477723179) (lf 9297861658262689251352) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 5460866824533992112136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408773) (lf 927848735823216664) (lf 14295408773) (lf 14295408773)) (node (lf 1466517) (lf 10469343260) (lf 1466517) (lf 1466517)) (node (lf 9076798001593970114710) (lf 136355548954736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 6789167508031340363788) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 9297942731852075089960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 891817738975625228) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067569) (lf 8707836061681529323540) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 90119) (lf 3211529) (lf 111061815083046) (lf 90119)) (node (lf 121506572181645) (lf 981897981551394894) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 8265105207707556298792) (lf 516143) (lf 516143)) (node (lf 9298167940976811344028) (lf 9932890132) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 756688309476966532) (lf 3547567) (lf 114361557975096) (lf 756688309476966532)) (node (lf 127005875314855) (lf 100065222246416) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832672909) (lf 1117024657037197356) (lf 14832672909) (lf 14832672909)) (node (lf 1908841) (lf 1004417079401119814) (lf 1908841) (lf 1908841))) (node (node (lf 936836693155233932) (lf 3285391) (lf 8707854109065387671632) (lf 936836693155233932)) (node (lf 1071961176664260750) (lf 7895990173451506008088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 13825065024) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 8707628889501600137224) (lf 16040714415) (lf 16040714415))) (node (node (lf 48929945329673) (lf 1135014318951071772) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 8855274910680699322396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 9150566961834990714964) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389615675) (lf 7305793435686459179020) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3326229) (lf 8117414162626811232298) (lf 872488965)) (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 12214255660) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1004423674591936554) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624500363) (lf 3260747) (lf 8707755018878469062716) (lf 13624500363)) (node (lf 57728185999369) (lf 123154966773776) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 123156980039726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 1004421478118785104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 4362444817) (lf 113259898847256) (lf 4362444817) (lf 4362444817)) (node (lf 12544200349672429731860) (lf 1008926169741606976) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507057856721) (lf 103363220307976) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094446217) (lf 136352529055788) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 138548935098396) (lf 101717107875993) (lf 101717107875993)) (node (lf 67626072629275) (lf 9298276037806919712880) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889492541) (lf 91269397528596) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1105927) (lf 3211559) (lf 107764085456946) (lf 1105927)) (node (lf 4362346525) (lf 702640709660016656) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 116553870213164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876163) (lf 936853738202202168) (lf 1876163) (lf 1876163))) (node (node (lf 702640716170477700) (lf 3408215) (lf 120958896275516) (lf 702640716170477700)) (node (lf 102816082649227) (lf 9150593946049359642640) (lf 102816082649227) (lf 102816082649227)) (node (lf 12396716473473078771728) (lf 9298167915131978907694) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943787) (lf 14496292952) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 954870333050617872) (lf 10537312403) (lf 10537312403)) (node (lf 16308953267) (lf 9150593950447406153752) (lf 16308953267) (lf 16308953267)) (node (lf 990910679573102740) (lf 136353669906516) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 981891933365026870) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 92363272060968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 1004421473286946824) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 7748515297854340235284) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 7748479288848530505784) (lf 79790579942186610048679940)) (node (lf 352291) (lf 837748699420786704) (lf 352291) (lf 352291)) (node (lf 14832771275) (lf 1008919572671741996) (lf 14832771275) (lf 14832771275)) (node (lf 1941733) (lf 12617244732) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 3473761) (lf 115462009143366) (lf 1187857)) (node (lf 7315234829) (lf 92369177608216) (lf 7315234829) (lf 7315234829)) (node (lf 63228026216531) (lf 8855419040162426601526) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177957) (lf 7969624018563054534664) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838675991) (lf 1008913529116033048) (lf 5838675991) (lf 5838675991)) (node (lf 1548437) (lf 981870486713892892) (lf 1548437) (lf 1548437)) (node (lf 48934106603545) (lf 8855392031758801862734) (lf 48934106603545) (lf 48934106603545)) (node (lf 66527500640313) (lf 7231925394598193938444) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 117660831105088) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 9150404808059149271080) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853205) (lf 1004421473555382284) (lf 14832853205) (lf 14832853205)) (node (lf 8658034785) (lf 120956211920916) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 115459861659686) (lf 1106053)) (node (lf 8117288054694580748428) (lf 1008922877850550356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362575929) (lf 819750793317302316) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 12819152934) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3260741) (lf 8560262128882793775160) (lf 1006739467)) (node (lf 1035927981128999046) (lf 9664200720) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 990906280788394124) (lf 837765192497971246) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13282160193960349040680) (lf 13289119814) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1543675923) (lf 3252619) (lf 118761349382226) (lf 1543675923)) (node (lf 4362461229) (lf 819738699360550936) (lf 4362461229) (lf 4362461229)) (node (lf 8929206034056095482002) (lf 15033172032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584211049) (lf 7231952413996934955016) (lf 7584211049) (lf 7584211049))) (node (node (lf 84628054144109948558278664) (lf 1008913530189774888) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 954848888547180572) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117015867454570708) (lf 9298167936022699835476) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16980599003) (lf 8117504218126684389388) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 107763548586026) (lf 4630618117)) (node (lf 1269903) (lf 1117024662070427760) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 1116992771199516716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1013431976714698912) (lf 14966669354) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887580933094851559428) (lf 3178833) (lf 111063291478076) (lf 9887580933094851559428)) (node (lf 101716168335497) (lf 8855364976076177129488) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 8265069182209072152622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117024664621449384) (lf 1062963874087403600) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 15944596496403) (lf 3408255) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583834153) (lf 131951596797976) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785989) (lf 1135030259721961536) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507124957392) (lf 8117504215927661133832) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 119307817394313) (lf 13087653934) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711622825) (lf 9150512887853136592924) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 1004384089891045384) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 93468420816916) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 8117504239017405317170) (lf 9597689991)) (node (lf 6509830169) (lf 8043483056850111528976) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 131948912050220) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990891) (lf 1004421476508172344) (lf 1990891) (lf 1990891))) (node (node (lf 5301723143) (lf 3227993) (lf 108864805060676) (lf 5301723143)) (node (lf 128655344124075) (lf 9298275985030361579536) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027448465) (lf 12214337590) (lf 14027448465) (lf 14027448465)) (node (lf 9224444023324234301610) (lf 14967079004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537345173) (lf 1080971122617221136) (lf 10537345173) (lf 10537345173)) (node (lf 133603213631667) (lf 756690502258327580) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 136353804124246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 7674512144379207122956) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 1080956277062205480) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 12818907144) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 111060607123476) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740061028098951421958) (lf 3506487) (lf 8707709980683172020280) (lf 9740061028098951421958)) (node (lf 1876101) (lf 954842291477250064) (lf 1876101) (lf 1876101)) (node (lf 15906463941) (lf 1008922871206674476) (lf 15906463941) (lf 15906463941)) (node (lf 7047274535) (lf 909834889686761540) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957261) (lf 3162467) (lf 129755660517446) (lf 5435957261)) (node (lf 3154468903) (lf 783709901133545496) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020455122562727954) (lf 954865381221597242) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 6936642379230459625480) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 107212853051420) (lf 10268893319) (lf 10268893319)) (node (lf 31339772698647) (lf 1134992876326191132) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 9150548944137946316878) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872528070709319761976) (lf 7969822179145682452492) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736280084) (lf 136352529055808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 981877083783823400) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853149) (lf 9396019212) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 97867675353126) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 129753513033766) (lf 1138823)) (node (lf 8117414157133615890572) (lf 981902379597906006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 927837185984806956) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 1004400584847409194) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 3211591) (lf 8707908139066776682552) (lf 5033517067)) (node (lf 2751782921) (lf 981863889644290064) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472298741900) (lf 954858784151830574) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136905372803303) (lf 1004417079669555274) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 120960775323736) (lf 82814444134824463330082835)) (node (lf 3154452497) (lf 837753097870065688) (lf 3154452497) (lf 3154452497)) (node (lf 48933972369429) (lf 954876376337989696) (lf 48933972369429) (lf 48933972369429)) (node (lf 8657969261) (lf 8560117987306438590472) (lf 8657969261) (lf 8657969261))) (node (node (lf 84122774184073) (lf 13086752812) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 1116978477548437532) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454570648) (lf 9150593984532266614870) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846250203) (lf 8117540246923703418892) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1122437) (lf 3490077) (lf 8117504234619358806058) (lf 1122437)) (node (lf 1564823) (lf 6715299469142098378768) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 954865381221548076) (lf 47834057990151) (lf 47834057990151)) (node (lf 827427) (lf 1004421476105519154) (lf 827427) (lf 827427))) (node (node (lf 9887652997286160605188) (lf 3293521) (lf 8707800054874742849596) (lf 9887652997286160605188)) (node (lf 15637881001) (lf 9298113855443775946768) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 9298113871936450363438) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 1004421478253002834) (lf 7315742795) (lf 7315742795))) (node (node (lf 83418980732527781374738436) (lf 136352529055779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161132335120) (lf 9150512885654113337368) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 121510599237781) (lf 119860592590926) (lf 121510599237781) (lf 121510599237781)) (node (lf 7718199347) (lf 115457848393736) (lf 7718199347) (lf 7718199347))) (node (node (lf 7969714099905612644488) (lf 1008913530592428078) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 8265123215508996046876) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 882810539452432392) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 8117396136133673811988) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 118759201898546) (lf 11208351879)) (node (lf 10805813401) (lf 9297861653864642740240) (lf 10805813401) (lf 10805813401)) (node (lf 12175328513094792527882) (lf 14227767340) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1876069) (lf 12348809272) (lf 1876069) (lf 1876069))) (node (node (lf 11745239183) (lf 3490139) (lf 114362363281476) (lf 11745239183)) (node (lf 4094009387) (lf 8043483061248158040088) (lf 4094009387) (lf 4094009387)) (node (lf 15101206673) (lf 1008906378532094006) (lf 15101206673) (lf 15101206673)) (node (lf 13429734148749317144620) (lf 15571083368) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14295441557) (lf 878301993096364056) (lf 14295441557) (lf 14295441557)) (node (lf 12685090995) (lf 783712100156801052) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061571270) (lf 138553095848026) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 6936723446222775697420) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 95668786282536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 860280996711710732) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 114359142055956) (lf 1958111) (lf 1958111)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 107764488110136) (lf 92919001325703)) (node (lf 30239724199943) (lf 1080943082922672144) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463885) (lf 1008923970718318636) (lf 15906463885) (lf 15906463885)) (node (lf 15638257863) (lf 1004423676336767044) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3228009) (lf 118760812511306) (lf 114908697059465)) (node (lf 7449468967) (lf 10200907800) (lf 7449468967) (lf 7449468967)) (node (lf 118211795902611) (lf 1135009369000771642) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194347) (lf 81372987424776) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 8855220867485170778140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438565912) (lf 9150593980134220103758) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136904835801273) (lf 7231970430594467725324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86322065875085) (lf 14362894422) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1134999473396121640) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 1004410478975811604) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 8560118003799113007142) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 8707709970787567370278) (lf 155653)) (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 136350717116456) (lf 532543) (lf 532543)) (node (lf 14832803997) (lf 1044940126843371540) (lf 14832803997) (lf 14832803997))) (node (node (lf 6198790635083801870468) (lf 3440961) (lf 8117504242315940200504) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 95667175669776) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832771213) (lf 1080987063388209196) (lf 14832771213) (lf 14832771213)) (node (lf 16577781927) (lf 14966882372) (lf 16577781927) (lf 16577781927))) (node (node (lf 720655664502898824) (lf 3244397) (lf 115462680232016) (lf 720655664502898824)) (node (lf 131403384938639) (lf 1134990677302935576) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 8855446063959214129210) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943791) (lf 91268592222216) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 837755296893321244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 8855401042256591503444) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904768684216) (lf 8560136003903971360780) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1597587) (lf 3227925) (lf 7231970447087142141994) (lf 1597587)) (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 1135002771930857516) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095471648) (lf 909832139498405930) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11476787339) (lf 3162443) (lf 8707746011679214305340) (lf 11476787339)) (node (lf 3825541129) (lf 113259361976336) (lf 3825541129) (lf 3825541129)) (node (lf 61028197556295) (lf 1135002771931004974) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 13556768842) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013723795) (lf 3391869) (lf 129757136912476) (lf 12013723795)) (node (lf 4362444841) (lf 1080947480969347096) (lf 4362444841) (lf 4362444841)) (node (lf 51133264076821) (lf 1135023662652096576) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107241) (lf 8117414143935113560072) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007063) (lf 123158389325868) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639145) (lf 123155772080156) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 9298239996915272777818) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019293) (lf 129751768203276) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1220741) (lf 3490079) (lf 101167015591986) (lf 1220741)) (node (lf 1318945) (lf 8855121781696298680336) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 1135009369000722476) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 891817741928415288) (lf 1892581) (lf 1892581))) (node (node (lf 9731940485) (lf 3391829) (lf 8560262131081817030716) (lf 9731940485)) (node (lf 32438747504683) (lf 9150566924451595370512) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756686) (lf 9298140893534214635566) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15906726091) (lf 1062972122102333528) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 878304191582781456) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289920815357025861650) (lf 8855419023669752184856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990910679573217428) (lf 119860995244116) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16846315699) (lf 120955406614536) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 927848737836482614) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 783718697226567720) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 1004413776705437704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104060407996) (lf 7969840197942238478356) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1122313) (lf 3244337) (lf 7305757431078695960632) (lf 1122313)) (node (lf 15100813457) (lf 8855193839290336739344) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 16643981356) (lf 14698504331) (lf 14698504331)) (node (lf 15638241477) (lf 1004418178241675324) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706439) (lf 3375457) (lf 129755526299716) (lf 13892706439)) (node (lf 59926403964941) (lf 756688303235072024) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 131953610063926) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177963) (lf 6789032397843495747592) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548473) (lf 927827290380140572) (lf 1548473) (lf 1548473)) (node (lf 1777753) (lf 138554572243056) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 6936741460621285212172) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 819747495453573160) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 909832137485139980) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 118757188632596) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 8117504232420335550502) (lf 155655)) (node (lf 121508719730837) (lf 1008919579315667022) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 9150593959243499175976) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 14966489108) (lf 794719) (lf 794719))) (node (node (lf 756688309946753158) (lf 3178821) (lf 8117513249515194957880) (lf 756688309946753158)) (node (lf 819750800968704134) (lf 8855256889685120040976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906414733) (lf 1135039055815114796) (lf 15906414733) (lf 15906414733)) (node (lf 66528037642281) (lf 1044943978019749958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936836693155233928) (lf 3457393) (lf 120960238452816) (lf 936836693155233928)) (node (lf 1071961176664227982) (lf 8264925054926368129048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 14227767360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 7674647250169005228040) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48932092846101) (lf 107213658357800) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 9150422815860589019164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 9298140914424935563348) (lf 123709622493337) (lf 123709622493337)) (node (lf 8255135803) (lf 107761535320076) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 8560136020396645777450) (lf 1409359877)) (node (lf 1564833) (lf 1080987068958376032) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139394) (lf 954863182198259756) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1013431976714764496) (lf 1044940128319766570) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 108864268189756) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 131951059927056) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 131953073193006) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080992019110461608) (lf 990906280049344592) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 7583834157) (lf 116558433779736) (lf 7583834157) (lf 7583834157)) (node (lf 121510599237843) (lf 1135026961187029056) (lf 121510599237843) (lf 121510599237843)) (node (lf 1085498367919587536) (lf 107761266884616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 119307280490633) (lf 138551552344108) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297257) (lf 8043708243428550230044) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 860264503768612872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 6936741465019331723284) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 108863597101106) (lf 2617319431)) (node (lf 6509830173) (lf 702640711002193936) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 117653516058668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 1004417078461595704) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3424599) (lf 8707908141265799938108) (lf 1171471)) (node (lf 129205167055019) (lf 9298167898639304491024) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756624) (lf 9298239972726016966702) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846250187) (lf 14967046232) (lf 16846250187) (lf 16846250187))) (node (node (lf 117108525670547) (lf 963877532305375248) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 9298167903037351002136) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957988797898440714) (lf 1008913531129298998) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 11274649640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 990896930509520904) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 8117450179329202356244) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9739988966106397196292) (lf 3277107) (lf 7969840217733447778360) (lf 9739988966106397196292)) (node (lf 417827) (lf 79169132527632) (lf 417827) (lf 417827)) (node (lf 15906513099) (lf 1080977167783411756) (lf 15906513099) (lf 15906513099)) (node (lf 1876165) (lf 14966816828) (lf 1876165) (lf 1876165))) (node (node (lf 1140973581) (lf 3490145) (lf 118760544075846) (lf 1140973581)) (node (lf 59927477723149) (lf 8264898033328603856920) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618214931) (lf 8855446061760190873654) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980517101) (lf 8117197971152999383048) (lf 16980517101) (lf 16980517101))) (node (node (lf 3691175955) (lf 1080971123154092056) (lf 3691175955) (lf 3691175955)) (node (lf 103366442500244) (lf 1008892084880769052) (lf 103366442500244) (lf 103366442500244)) (node (lf 66526963769431) (lf 9298113889528636407886) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259286072) (lf 97865930522636) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 51131384569877) (lf 119859854393408) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 837761893963087912) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766869) (lf 1044940126306500620) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 8707908119275567382548) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 8560262118987189125158) (lf 1138821)) (node (lf 8117414157133615939732) (lf 1080980466318344227) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8657575993) (lf 837765192095219756) (lf 8657575993) (lf 8657575993)) (node (lf 1843423) (lf 11140849702) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3293509) (lf 8707836081472738623544) (lf 2885787659)) (node (lf 1035927981531652230) (lf 927820693310537744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062963874826322060) (lf 8264979110216524578862) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13282196222757368004648) (lf 13288333382) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3422724115) (lf 3375481) (lf 120960372670546) (lf 3422724115)) (node (lf 3154485265) (lf 100065759117336) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 16107044928) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 7453313342881852227592) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84628054252200188107210772) (lf 107214061027372) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 981870486714056732) (lf 66524816023607) (lf 66524816023607)) (node (lf 1008925627905638552) (lf 9298239993616737894484) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16980598971) (lf 8707800028486463782924) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 3195163) (lf 7969885246033140170794) (lf 4630683653)) (node (lf 1564827) (lf 1135039060579942512) (lf 1564827) (lf 1564827)) (node (lf 15369674949) (lf 1135007169977434156) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976446263456) (lf 1004403883919212594) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9887652990688889487364) (lf 3211601) (lf 7969930291925018607676) (lf 9887652990688889487364)) (node (lf 128105521160359) (lf 9150512881256066826256) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 8043735274921919152174) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1925227) (lf 13959299135) (lf 1925227) (lf 1925227))) (node (node (lf 15944596496389) (lf 3441023) (lf 15944596496389) (lf 15944596496389)) (node (lf 7583637521) (lf 136349643374616) (lf 7583637521) (lf 7583637521)) (node (lf 121510330785941) (lf 1117024657037197376) (lf 121510330785941) (lf 121510330785941)) (node (lf 132506990739664) (lf 8560226073697495678984) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 119309428072601) (lf 954870335063883822) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711622809) (lf 8043735265026314502172) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 860280996443275272) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498287898684) (lf 97866467393556) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 8707800049377184710706) (lf 10134560903)) (node (lf 4362346513) (lf 8264843985735028801552) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 136347495432236) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925315) (lf 1044940129259290680) (lf 1925315) (lf 1925315))) (node (node (lf 5301985295) (lf 3277145) (lf 8707773037675025088580) (lf 5301985295)) (node (lf 128654538793098) (lf 702645107706527768) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573265) (lf 954863182198341686) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941613) (lf 1062977068226936936) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 1135014318145765392) (lf 117108525703317) (lf 117108525703317)) (node (lf 133602945163411) (lf 756690503600504860) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 123159932829786) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 7969660049559096819724) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 107214866481210) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 1116985074618040360) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 9127583752) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 8117504222524730900500) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061028098951421956) (lf 3522871) (lf 103366441533496) (lf 9740061028098951421956)) (node (lf 15302197380) (lf 963849490866208784) (lf 15302197380) (lf 15302197380)) (node (lf 13624713357) (lf 1080980466318344236) (lf 13624713357) (lf 13624713357)) (node (lf 6912794663) (lf 1004413780731969604) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957257) (lf 3195235) (lf 7969930299621600002122) (lf 5435957257)) (node (lf 3154468879) (lf 819738698689380376) (lf 3154468879) (lf 3154468879)) (node (lf 102158438020456222074355730) (lf 1008908577555349562) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211023) (lf 8117233999950018412552) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282175639) (lf 878301993364799516) (lf 12282175639) (lf 12282175639)) (node (lf 65424767508519) (lf 783712101364776988) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332377) (lf 8265123242996786741326) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456473) (lf 8117396131735627300876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280076) (lf 138551552344128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 1008898681950699560) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766813) (lf 14966423564) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 6936804525309719674918) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 97867943788586) (lf 1204359)) (node (lf 270363) (lf 1008923977362178134) (lf 270363) (lf 270363)) (node (lf 581699) (lf 954858784151683116) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1004406082405629994) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3227975) (lf 127555697705016) (lf 9597722763)) (node (lf 7046766631) (lf 1008885487811166224) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 981880382318706734) (lf 1695823) (lf 1695823)) (node (lf 132506789404841) (lf 1044946177043005514) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3539321) (lf 127557845188696) (lf 10134659219)) (node (lf 7583686697) (lf 8855274908481676066840) (lf 7583686697) (lf 7583686697)) (node (lf 51132995625029) (lf 1008919572671742016) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584194641) (lf 8707691939896383438856) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715094462613) (lf 1597484) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 1134992876326354972) (lf 35737953443865) (lf 35737953443865)) (node (lf 1117015867454554264) (lf 9298167937122211463254) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16846250171) (lf 118756651761676) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 8707800044979138199594) (lf 13221568645)) (node (lf 1826967) (lf 684626312492679184) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 963872580610506796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 876647) (lf 11945893938) (lf 876647) (lf 876647))) (node (node (lf 86321394720907) (lf 3342673) (lf 114361826410556) (lf 86321394720907)) (node (lf 15637749897) (lf 8265105194513416765456) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192783) (lf 8043744282121173909550) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981046451145187346) (lf 878285499884830736) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11216124835161132302352) (lf 8265105198911463276568) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311307415701) (lf 123159127523406) (lf 119311307415701) (lf 119311307415701)) (node (lf 13651140118578511626290) (lf 8560262102494514708488) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 7969822190145161576596) (lf 1080971124630487086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064487979) (lf 9298140883638609985564) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1004410478170505224) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105000063196) (lf 8707691946493453205524) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 120958225186866) (lf 13355835527)) (node (lf 10805813393) (lf 756683905188560912) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 14362001452) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315726437) (lf 14966784056) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892722831) (lf 3178845) (lf 115461874925636) (lf 13892722831)) (node (lf 3020251149) (lf 8264843990133075312664) (lf 3020251149) (lf 3020251149)) (node (lf 16174948497) (lf 1080963973643763766) (lf 16174948497) (lf 16174948497)) (node (lf 13429788193594314407980) (lf 15839256684) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537312389) (lf 878304192119652376) (lf 10537312389) (lf 10537312389)) (node (lf 1515699) (lf 819740897712635932) (lf 1515699) (lf 1515699)) (node (lf 8191327264458147414166) (lf 131956428636256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 7231871351402665394188) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 7822203205952626606120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 860288693293219852) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 8117513229723985657876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 84122371432581) (lf 3522875) (lf 7969885253729721565240) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 1116971880478507024) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771269) (lf 1135024762163740716) (lf 14832771269) (lf 14832771269)) (node (lf 15638257831) (lf 1044942878508122180) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417976457) (lf 3309929) (lf 120959835799626) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 954846689523761176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361361107) (lf 136351925076026) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194343) (lf 6789149491433807593480) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498008) (lf 9298167932724164952142) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905708339416) (lf 7305757406889440149516) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 103914386186389) (lf 14631329882) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091067) (lf 116559507521576) (lf 16980091067) (lf 16980091067)) (node (lf 16980386013) (lf 891817739512496148) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 103365233573926) (lf 286725)) (node (lf 103914654638221) (lf 954876383787122766) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 138549740404776) (lf 516155) (lf 516155)) (node (lf 139103053717661) (lf 9932627988) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 684626317392527492) (lf 3506497) (lf 8560226100085774745656) (lf 684626317392527492)) (node (lf 127005338443943) (lf 8855220860888101011472) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906513037) (lf 1117015860944044076) (lf 15906513037) (lf 15906513037)) (node (lf 15503777959) (lf 909835989198389318) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674566190327676371080) (lf 3309933) (lf 118761215164496) (lf 7674566190327676371080)) (node (lf 855780147877691534) (lf 783709902341521432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 9298167921729048674362) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 6936741458422261956616) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759301641) (lf 1080971123422527516) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 102265050841116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509721) (lf 8265123246295321624660) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056315) (lf 8707709956493916209164) (lf 2056315) (lf 2056315)))) (node (node (node (lf 873778601320824964) (lf 3277077) (lf 7674692304856976687146) (lf 873778601320824964)) (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 837769590141796396) (lf 1663171) (lf 1663171)) (node (lf 106390194929471083827036192) (lf 1004413778987139114) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 11476885643) (lf 3195211) (lf 107764756545596) (lf 11476885643)) (node (lf 7046897705) (lf 116557896908816) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 116559910174766) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803241) (lf 14966931530) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161207443) (lf 3416479) (lf 129757942218856) (lf 14161207443)) (node (lf 3020234769) (lf 1116976278525181976) (lf 3020234769) (lf 3020234769)) (node (lf 48933972254741) (lf 1008923970718318656) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107217) (lf 8560136001704948105224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954912905) (lf 131948912074796) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 131951865233436) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 9150666047623862812768) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019261) (lf 6936723450620822208532) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 8560136024794692288562) (lf 13221666949)) (node (lf 2214830105) (lf 9150269686876188377104) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 524332) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925349) (lf 1004411580903374904) (lf 1925349) (lf 1925349))) (node (node (lf 10537279629) (lf 3424597) (lf 118759872987196) (lf 10537279629)) (node (lf 90068884478223274941366282) (lf 9298140877041540218896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513262256791076880) (lf 8855446057362144362542) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906726059) (lf 14496235583) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 107212047908880) (lf 10268876947) (lf 10268876947)) (node (lf 12550856883) (lf 9298140881439586730008) (lf 12550856883) (lf 12550856883)) (node (lf 972894631594852500) (lf 123159530176596) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959660571) (lf 954870335600754742) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949019) (lf 819747494782402600) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029609626) (lf 936853734980976648) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 8560136008302017871892) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13745036271623) (lf 3326257) (lf 7453331383668640809016) (lf 13745036271623)) (node (lf 1008894837687255184) (lf 783705503087034384) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8634058124478159274122) (lf 16912449580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908965) (lf 1004421476776607804) (lf 1908965) (lf 1908965))) (node (node (lf 13892968591) (lf 3408225) (lf 111063962566726) (lf 13892968591)) (node (lf 4094009357) (lf 6715371531134182948888) (lf 4094009357) (lf 4094009357)) (node (lf 63228026200147) (lf 136351656640566) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980484331) (lf 6936606350433440595976) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 963877532842246168) (lf 1237015) (lf 1237015)) (node (lf 12685090965) (lf 954848888547016732) (lf 12685090965) (lf 12685090965)) (node (lf 53332287348821) (lf 138555109113976) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 7969759128750899150860) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569883) (lf 1597504) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 100066832859176) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 936853735249412108) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 8560280123490093989908) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 8707800042780114944038) (lf 155659)) (node (lf 121508719730829) (lf 1135020368882270286) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 9150666016837537234984) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1004410480183771174) (lf 778331) (lf 778331))) (node (node (lf 756688309946753156) (lf 3195205) (lf 115461069619256) (lf 756688309946753156)) (node (lf 1035927981531660455) (lf 9150404794865009737744) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906611341) (lf 1135043453861691436) (lf 15906611341) (lf 15906611341)) (node (lf 13282196226605860044900) (lf 1062958376529264710) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 936836693155217544) (lf 3482023) (lf 127557308317776) (lf 936836693155217544)) (node (lf 8781505959233624260750) (lf 8855220865286147522584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 14362001472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 97865662087176) (lf 1974385) (lf 1974385))) (node (node (lf 31338296188937) (lf 107213658521640) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 10469507100) (lf 1515577) (lf 1515577)) (node (lf 136903762026649) (lf 8855446078252865290324) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980599027) (lf 108861046964236) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 8707709972986590625834) (lf 4630585349)) (node (lf 1826977) (lf 1117015865977405536) (lf 1826977) (lf 1826977)) (node (lf 1459212463387459588) (lf 1008906378532012076) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8302034753247350751392) (lf 1062954526829281322) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155085) (lf 3359055) (lf 7969903270327254335548) (lf 1155085)) (node (lf 11342766217) (lf 136349106503696) (lf 11342766217) (lf 11342766217)) (node (lf 131405532717255) (lf 136351119769646) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117020816129425576) (lf 1004423677142073424) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583670289) (lf 117657945423896) (lf 7583670289) (lf 7583670289)) (node (lf 119311307530437) (lf 1080987063388209216) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 111059801817096) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119309428007061) (lf 878301994572759086) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614297241) (lf 8265069172313467502620) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 1004379691844468744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 7674611227969055965204) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 111062620389426) (lf 4764803079)) (node (lf 2214797329) (lf 85771570872336) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 119852807749676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 972878680487878712) (lf 1990887) (lf 1990887))) (node (node (lf 5301739535) (lf 3490135) (lf 127555966140476) (lf 5301739535)) (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101206735) (lf 837769590544482358) (lf 15101206735) (lf 15101206735)) (node (lf 16846250155) (lf 14764703807) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408787) (lf 981891930814890000) (lf 14295408787) (lf 14295408787)) (node (lf 16308986035) (lf 9150666008041444212760) (lf 16308986035) (lf 16308986035)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 6936642381429482881036) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 954855485616783400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 1044940126038065160) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 107762072190996) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061023700435124228) (lf 3359031) (lf 8117414170323392626744) (lf 9740061023700435124228)) (node (lf 1384581) (lf 9664036880) (lf 1384581) (lf 1384581)) (node (lf 14027415693) (lf 963886874261880876) (lf 14027415693) (lf 14027415693)) (node (lf 1892455) (lf 891820491177246788) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3514795) (lf 120959567364166) (lf 1140957193)) (node (lf 11068532865973856059404) (lf 8855193843688383250456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222141603906) (lf 9150666024534118629430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484325) (lf 8559919828922833928200) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838921751) (lf 1116999920173121560) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 1080949679992438812) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 8043744299713359953998) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543862660726840) (lf 6936804511016068513804) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 51131384569869) (lf 123158389325888) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 11274813480) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733455517) (lf 1062954524816015372) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 127553281785876) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8560280133385698639910) (lf 1204357)) (node (lf 8117414157133615939724) (lf 1080980471888609364) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 95661806960684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 14966636582) (lf 1827035) (lf 1827035))) (node (node (lf 5033271307) (lf 3342661) (lf 118759604551736) (lf 5033271307)) (node (lf 1384489) (lf 954842291477413904) (lf 1384489) (lf 1384489)) (node (lf 1062970472298791052) (lf 8855274920576303972398) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13282196226605860044840) (lf 14966898758) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5570207763) (lf 3424633) (lf 127557442535506) (lf 5570207763)) (node (lf 7583686701) (lf 8855256894083166552088) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076883) (lf 16643981376) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129722695761) (lf 7674674271766769500168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252200188107210760) (lf 107214597963820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772715033) (lf 1008892084880932892) (lf 31339772715033) (lf 31339772715033)) (node (lf 9150593986187843240088) (lf 8855419057754612645974) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16846315739) (lf 114358605185036) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 7969903260431649685546) (lf 9463472261)) (node (lf 1826971) (lf 684626311150501904) (lf 1826971) (lf 1826971)) (node (lf 14295801989) (lf 102258876825644) (lf 14295801989) (lf 14295801989)) (node (lf 843877) (lf 860290894866645042) (lf 843877) (lf 843877))) (node (node (lf 9887652997286160605194) (lf 3244369) (lf 8117504244514963456060) (lf 9887652997286160605194)) (node (lf 128104447402121) (lf 9298086833846011674640) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 8265096203806836424750) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976939) (lf 13959422032) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834129) (lf 138548666662936) (lf 7583834129) (lf 7583834129)) (node (lf 117112149942421) (lf 1135039055815114816) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 8707800026287440527368) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 963877534318641198) (lf 119309428007049) (lf 119309428007049)) (node (lf 136901614182553) (lf 8265096193911231774748) (lf 136901614182553) (lf 136901614182553)) (node (lf 138003542139083) (lf 1004400582565707784) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 6936804515414115024916) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 114361155321906) (lf 11208302727)) (node (lf 6509830161) (lf 8855139796094808195088) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 138546787123244) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990851) (lf 1062954527768805432) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3359067) (lf 111063828348996) (lf 9731956875)) (node (lf 128655344099466) (lf 6715317487938654404632) (lf 128655344099466) (lf 128655344099466)) (node (lf 132505178595473) (lf 963870381587300406) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727060930605) (lf 15570821224) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876933) (lf 878287699444989976) (lf 10268876933) (lf 10268876933)) (node (lf 133603213598867) (lf 92369446043676) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415315) (lf 131956025983066) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 13087752250) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 1134999473395957800) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 14966390792) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 8560226080294565445652) (lf 2023647) (lf 2023647)))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 7969876246530466807864) (lf 84122371432583)) (node (lf 1368103) (lf 981863889644126224) (lf 1368103) (lf 1368103)) (node (lf 15906611403) (lf 1117009263874179116) (lf 15906611403) (lf 15906611403)) (node (lf 16040927463) (lf 936856487451033668) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3178857) (lf 114362765934666) (lf 79724190736521)) (node (lf 7449468971) (lf 837753097467297816) (lf 7449468971) (lf 7449468971)) (node (lf 120410953392339) (lf 1080966172667019322) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449960527) (lf 8559955857719852957704) (lf 7449960527) (lf 7449960527))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 95667980976156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 8855419053356566134862) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 8707691942095406694412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663780156267462668) (lf 13826023502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 1080956277062369320) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305045) (lf 1004396185324437524) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7453313359374526644262) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 6936804527508742930474) (lf 1597575)) (node (lf 270359) (lf 1080981565829988387) (lf 270359) (lf 270359)) (node (lf 614467) (lf 1008901980485435436) (lf 614467) (lf 614467)) (node (lf 53332555800657) (lf 882810541734133802) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10403029131) (lf 3260743) (lf 129754720993336) (lf 10403029131)) (node (lf 31338833174537) (lf 1080943082922835984) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 1008901980485582894) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835915945) (lf 1062960575552520266) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 3187075) (lf 129756868477016) (lf 10403094675)) (node (lf 4362461201) (lf 9297996766251510611992) (lf 4362461201) (lf 4362461201)) (node (lf 51132995624981) (lf 1135020364117164096) (lf 51132995624981) (lf 51132995624981)) (node (lf 8657969257) (lf 101164197019656) (lf 8657969257) (lf 8657969257))) (node (node (lf 119307280507029) (lf 116561319460908) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023593) (lf 113260167282716) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8560280119092047478796) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 127554758180906) (lf 10000375941)) (node (lf 1564815) (lf 83572547584016) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 1008908577555300396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 942183) (lf 12819251250) (lf 942183) (lf 942183))) (node (node (lf 9731940491) (lf 3162451) (lf 8560235109484052758588) (lf 9731940491)) (node (lf 128105521160329) (lf 9150548910053085855760) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 8265105211006091182126) (lf 53331750412305) (lf 53331750412305)) (node (lf 7181262891) (lf 14093533247) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182981044251920580612) (lf 107212047745040) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124835160998084624) (lf 8855401009271242670104) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 121510330671253) (lf 131955220676686) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 8707836055084459556872) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822186296669536392) (lf 878304194132918326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 67624059232307) (lf 8855446047466539712540) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 891817738707189768) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105000063164) (lf 101165002326036) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 11208417415) (lf 3522861) (lf 127555295051826) (lf 11208417415)) (node (lf 15100813469) (lf 6420223621556246741008) (lf 15100813469) (lf 15100813469)) (node (lf 14698537163) (lf 14630469676) (lf 14698537163) (lf 14698537163)) (node (lf 7047258181) (lf 1004410481660166204) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3244381) (lf 118760409858116) (lf 11745222795)) (node (lf 7315234859) (lf 8855139800492854706200) (lf 7315234859) (lf 7315234859)) (node (lf 132506252353681) (lf 1116992771199598646) (lf 132506252353681) (lf 132506252353681)) (node (lf 13429788191944845590572) (lf 15838576735) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525670533) (lf 107212584779800) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 837755296490553372) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 136354475212896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 7305658327697637818380) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 1008913531397734458) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 8264925063722461151272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1004403881369075724) (lf 68725718556701) (lf 68725718556701)) (node (lf 1126035162746568894) (lf 115458653700116) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 7969903268128231079992) (lf 92918464454789)) (node (lf 88859811084653856798556166) (lf 1134986279256424464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513093) (lf 1008926169741606956) (lf 15906513093) (lf 15906513093)) (node (lf 16040911047) (lf 1062957277017636932) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697043081) (lf 3342697) (lf 127556905664586) (lf 114908697043081)) (node (lf 96218744414351) (lf 1008889885857513496) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 138550948364346) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194319) (lf 6936723444023752441864) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 819740898383806492) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 9150666037728258162766) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905708339384) (lf 7674692288364302270476) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 121506572230805) (lf 15033983072) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 117659019165736) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304989) (lf 1004413777510744084) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 7231970444888118886438) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p32826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43402d8290a4a70654928c8e910632464418430b851a0a4c340830a90832104112524f806a10ca926c1412393472421948cf91de233a438c91910e1492e02d8242a4931c04397524784c20432922c6850cfa1dfa921c6e30dd21962920c0610d0e113a91fc0e301be009a219c41b086548f600c864b04e948ee328801f052148e6207875b02ea0e2291bc60d0fe6188a91ac32706522a7a919c7f30aea176c09b8b1322c648a28f7d23323de2bac1c98be6a3df0e748f752339642334c1cb8beea463104406d9164a45f00ec8fc922d8c8a09d2915c67d2362004c149522984960fa4913c1c703e548960ee80d70485488e3f586112432139446b88d91262249c47288cb2446471241bc1c70c22486427288d711b224c44938837119607cc911c21f0aa1488633186aea43f1fac2b985db1626487612688f103e620f6445883ca437486c52e832d14c9486e195833717a548660e5878d09ca16b290bc261037148563ca83dc8c4f18343134439807a10e2909c6190c2a164a908c67d0d5d2cf62bb85730ad22cf2907c6fd0df6196277bc40f02ea0e125f2c8e9122f246448b4b138c1a09342ed862295cf2c4c5f28ae9072a2b9a5f2c3a107362f92589c3a307320e7c5894eef9e4e3bbc0f48ef69deb483c77a81ed03de3b8a77acef503d23bb2907cef31dce07ac79251c78cda471a28dcfcf21be146c86e520d9fd64384290911499f31f343de4beb883600d409f91c908652bc65f58af0971b33e45cd8b8d07ce2dc2905d0071f5607a47b050139f56404c2909008a413383476185211d09481e7e490c10a42429a902c4270da2196267cccf918aa0fa462143df881a0f7a901c227046206e266fc03b00ae021242dc87f10b52fae66f839d07262faa66fcbf9072e337a900c22f047a06e2578cb1915e20e4459351ff824614428fed1f523f147ee1ac80270596076c1f051f980ae0a4a8fbc6170c32142a8fac6850d021f7a1a1c26d068547ce12d81b899f30fb41f98cf8a3e31e541ef450f8852143a8f7cb1507222c828f6c8fd101f238c40751eb84c207028f4c4250cf6112a8f3d0d321ae127c86d51e58cfa0a3a1f0c40d07c1478e206879507c13e1e0e982169ed31b4405582d6861b10441864f659ed23d9416f8f869ed30ba416d8f68a05f0b9c81746958cbe1a528f0ca5f14c20c8453250d58d7a1afc86a51df8612477638487050cb110be20d842ea3b715c42b78d5ea3b347640c8818b1e9947667b981891ea9475e32f8432a3ab2b1452c85d715a5474e07980f51dc947460bb855ea39f089c11881baa39b09ac04d82c8912b238c44a51cb844e08c40e0482991c620a28e4c897105721fc41551c7809209d289cc687227147162b98622a387136c31951c181b6042a8dfc7e7082d46f620d86610861463604a918ca3771e3c3ef51b9884a186c30c844e90d309948d147778eee1f7a0e1c09b058d043e48f88688213043c1158108837f06fc11481c2a36f04b4289437988120de28dac02f086201b48d9c80b111d46c63338274a35f00bc21851ad86fa44e21aac027227e0d541c451ab8cce46a6020827490c324c443051a7845a08fc08351a58c1a18940f8916391ce20e649388388f2315e48b1478f8f221e3c32c51a381b604328d0c6c90e19467e0e485ae896b186c07384b4a33b1e5c27e85c4a337221c476c8ef11d9466601f811d004d465e3c681cb0799086e206879d0df61f7a10cc219044e086a8c5c64323161b7a8cac67500a2110a405c9211015464e3808730a3231aec83f518f919224c4416518d805603c405a518b9202247c47951898e2e461e35d86da904f1af417286da9007224c4018827028146164488905922624128c1c20701fa032a8c0c67122ff1c64349517d8eca06041c447ff91221ffc4829178a2f703bc78c51798e321b6a8bbc1eb0171069e0d3819b048545d639287dea2e71d940c0855ea2e309341128623107e24c4472516f9216209a452c8a5123e204a8b6c1970ee245ae41988ef123545a626891678dfe1cc28b2c7010619458e20481690e9e0dec3b8886f126224528b0c7930b89023e05080ca811b023c009808c8c6b185431a515f8d5245763ba87dea28f192c0fd8203228d456e33e82b506fe1b8602f82928dbb1b8431c86dca2b33f241b28fbea2af0d7c7da51558f3a0f7208ec11f023a090a25ac70b0969454e208830aa2a3186c38584b8a28f090c89e805f023a44fc8a08182801300240019146a29f05d41d381b8a29b186c25a48518cce438a403c80710a1228647188a09133247c45247f78fee2262003c007000219cc13f4853923e214a8a5c89b114d45260bb82429187200c46148f98012000433884408ff71fec47c486d900621b244dc7fb1135451e35d845aa28b22a448988c090972484425430788220c1a8a1c53d10d5212648f884890d7108c21c485790d6244c42b514182f605fc013513f82fa05e4013513d82e605c4013513b8e62198c399513980c20a4a89bc8771262248a89ac07900fe009a817c2eb05ba40ba5a0c5750ae6159c5a0509b8e421c7484d5133845208c410b5131803e194414a49bd845608cc10b4941928227c44a38323136125064a089bd063e254a897c71d0e4243324a0c321066e2502896c05b00be090a7eec5190a463f72895c41b0a4e10ba894c259082d) (ReplayFast.packedGroup 6 0x4c1e2ba9291a522188a43ac8750f954c162898548a6070a1495251bf8fca46fa980d23f06194bfe21484270b854bf6073830ca5f7074c10a51718c0a08c40b9817124e64aa48b852f98ea60de297bc4b51ed24892232c46503ba171a97ac1d904854bce94181f4a5e320ec43d52ef8cbe10c2976c03f011d4bae01f80caa5d307242d652e78466171a321c7fb0c8521661418309060e1f5442c52e585060c3442cc239071520a64148858a5c71a1c030844ca44b039c91252e1816a207444b52df8ff6223a96ec06504ee4b6e34582c0a5b3097c31952c3881a4b0a96bc039233e009a96ad19f01094b4e8da8622a5a308cc08652cf82ea06f2942c2d505a21b4494252cd9192239431352cb80ae009a436c1cf03a244d2400c86d100149460e39250a593073c0e88026a56709dc160525187e24aca0ccc62724a20662963c81d12114b163ae87dea5871e641ef92c18e821f7a95fc887257b23b431352bb838e0fa40fa52b98bba1f9431252b78f9e0f8295ac1c725671e2c1e752b18d8e0b4a8a4c61922914abe3d992ad91ea220a935c151028a009a111c0cd044649aa955c62724a2065a954c0c902be084a953c5fd12254a96183830d0e0a0b5a951c06502194a860418261251e4a7e11c81b8a53b13648c9529b84c618c294cc41724ba065a94bd13f07154a5606a84aaa5271e7c2e4529191ce23d43d8528f81064a361308104a51705d41c452878f324a1a944c0d902194a1e0eb835707c54a160ef85c6a50720f449652818f1a0f3a2d7c1cb0b5d49fe1158239037549f60ba838aa4f7015c14851698dfe03748b4810b08f645328dfd1bf0c4949e612f86010c6549de2fe8632a35f097c8d7527583aa171a939c25b02aa084a938c45f096949be063810aa4db077c3cf85c6a4d70f3c1619152a4d3036c8a95267a2c607d2932c0db2469498e8cd8624a4c3071c0fa525f907607d2489c265122520be41c882ea4bb20cc443525ba33e0222920c1c90f1213942d652358e02454a912c70b22a5488e2c68630a433036c04451df89b618d28ebc8c3112547163c485aca38723d447951bf8f6646d647a88e6a35f17fc31951a5908623928cfc05300aa090a8c6c225108d460e01b80cb003602128b8c0c1004d455e37f872c91df1e244775147811e032c06f8306a2571c041845129815e042241bc5d5106d0d56207835495e318348b84939807e451a49bc74d244524d620891de926709348d24931883646d2497c7eb23891e461cd8790924f0c9491a49258c2e4892490c60f2431247e01791d692332b9c57849138c2a470a488c405237d243e20d91ae83871afc0e1490d85ca4632477c60f233d238e01b918291b70dac8ab42c984d60b22163c26b058d18963068624887b107421e4443883a110a1bdc40906f50a06134828084fb09a413e427f84d209fa22dc41f08b50dde20483768797101c1e542fd88160bf21a2c26d0689222e2029128882f101420b4431883610c2277c035225510b620d842c887f107421f4441883a1102210c42109dd13d621084f489e3108427845af8c1e16ba254c613095120d644588349113222c444487d911621f243ac88b10e9217e445885e844b23bc112483b91de20ea43fc8ef11b520ce4778832802321fc008486790fe219a40ec87f1039204643f88109177238c45d481b91c6206a485c90f121922c648788b0918f246446348cd9232233208dc927023523d6493892491b3249c46c48c5924e231242ec92710b9210e4988842900b24c440248d79262235a464c931119122be49888ae90ef24c443b486f926221ba470c90b11c1235648588d491bf244c46f48b7922622da454c913115121964898864902f244c40b48b5924222d2431c92110c520fe48f883e8feb247c3fa48bf923e22fa3e5c9390f9523ce49987ca908f24dc3e54845926a1f2a421c92f0f951cf6488873c8c8723d4321483f91e6190a112c845044920d64238224903f210c1124805907e08920e6c8350399046e40f811a802320140084801900200423fec7fd00211fe63fc80108feb1fd400843c9880e0f221e6c40707990f3e20383ce8b5b183c2d645518c2215422a9c6110aa512ae30984aa88b3107c22c445d883e117222bc41f08ad13ce21084f28c47183431146218c1a18827eec5271fb948de12c9236a45f0abc917522b856248aa90ac40d242910e62118438a2c3185c8b04cdf855e337a8e8c61923a147c620691f0a3ff10a48ff51ad8d0e46b28e6c6bf239946de3a391b6a32f101c8cb5195883a46528cec617233945962089164a28719948a15155881a4552428c66d10a10c262088308861f104418744b98c3612e22e0c6170b81119e21384668967186c25944b18c3612c225bc61b096d0e1e20783868717103c1c5438d881e0e32285c4290a150f8e20683e287bb10341ee43db881a0f6a289c4290a251436214850c889b109422645638c32158a2b0c6190ac1157e30c855e870b103c1c24389881e0e22227c425089d112e212844a888f10942234449884a1122288c4290a21156e30c855a8abb18642ae46318c2a18c22e4c6170b91171630b85c48b87185c2e145c78c2e171a317c6150c5d18b630a862c8c6718543195239884a49021d7c3af2471496633591a8a3ef10a48fb51738c3245ca8bec40f22f9495e3808732a4ab)) (q (ReplayFast.packedGroup 6 0x19c4712c65d22fd388e70993bf052e4e9c483890310361fec7168e250cba1c641758e291c264e9c6df8e2301de4ecc05a80971d0d38b632e91811bc538a633886929c4b241c40d890110a6025417282c7016a1c6418f8c529b6b070c72293d91c264e9c3ee823f045a4efc9c681051c3e38b46da8e231bb603bc23f8473096e38a439993a91c4939166e981c327b2384c9d393bf1c8a39f47468dcf1bda11fc23980ef05ba02547588e9d276e127c35f88131132116a722ce8108e611fc70993bf052e391411f822d020a4f6470993a71c9636b46f3cde701ea4eaa725c7dd27b21ccc70993a71c0a03bc037880d102e0b749db4e459c264efc11f822d020a4e9c72584731caa11fc7224e559b5a013c6f14e4b9b76013c7374e458fba4f647098733277e4e9c702804f1cde384c9d38e89047e1f7425b822d091218cc5524e05847e1f7425b8dbf1b8e370c39080f3093e2aca146c0f5051937f63d68baa9ba748b4709428d88220aa48f041c39c264efc21593d91c264f0414681c31b9e36c49da8431111a225c4478853103a1fec6e686930e321c846e88dc7271a11b42438db51b8636b435f809b05ba02d419182c69b9b0a9c1b48db883870a340e182a91b9a384c9d38e929b9b0a340e1842b27b24f04487888f0ff6225c4088411009e19c4037869306460cdc64c41c39c2610ac9ec93c1121e224448288971022223442993a71d1a4e8c7168e05009e09ac6e6806f01de03d46f68eb1090e11bc76a8e9d0d7a0b7c0e183230db537369ec82a506d23952146d3d9051a374c1548ed6851b384c21593d927824e9c1468dcf1b7e19c42188897111e20743fd86930e321c846e88dc7271a11b424184871b6a370c6e68dad01360b748bb428d8262384c21593d927824e9c11d822d081e10444878897111e20443fd8e4b0096013c14682951d1a0ab433781b91c8a1a4c0c48dfd06460cdc5834e4b9c264e9c7498e1308564f649e08411121e01c4037888f030a06243fd9381275e392c15693bb97de0c7c5ed53819c2610ac9ec93c1121e223c3fd93a7081e4eec15683b90ed24e040778deca75f384c21593d92782121c9e293af24594f169d3840f27024f14156876907714f66709840f08220ac48f24e4b81ea392a9ebc39314d14f56669839b1a2d4f4e70f93b31ce54f460178433236601ba9e7c50f0a2614b42e353cd902201c29e5c39b074230a26fec06f00ea013c0c48dfca77739146ee804f277548b62078411051a004c91653c9877a30da9e3d3bf1ba548b62078411245a0a3a9e2ce57230239129e1c01304e94e8e206840f08220b4c9d182d0a7833b5c32f8e80a77f0abc9bc53bd82d64cb48b5d16b03294eee077806ea773013c0c48070a76f025405a53b5a74e103c208866f0ce20a5402b8dbea767103420893b18da202ac16c52bda57a21ca44fc8c3113d2af62b8857915792afe55f8a470ade2b2a9d7c2ad1ca94eb630980d5044928ee51d839514794eae3ee84bb0e6608fc25b8ded1bc637949d4c49f0e422aca9d3c40f08224e96343806105294e8e326801b05294e86338843ca73f0164226539d891a084a9cdc40d081e04b43a38358a287011c8a153999a6a0e6c66e5397881a10449c2539580924e4e336886aa723062451b538f98aa0e4c619538d881a1044958538b85b60ef4622538989ba042a9c3c65d22f14e1605082d0a70719c40278442a70319c434a537f808e21aa9bec66508714dee0ad81bca6f3103c208937780ae0a329a8c57126a14dd6203878b10854dce4378880a6e322243e54aa5a6e22a9469e84c115552a9626184bd15494dc65568d3f097e3572283c64f0896141c2b152c18d4e1cba3a2c74525814dbe3c587b2a6db099426f8632a6d7099426f8634a6d308ac8a6536782ee06ea9b2c7d50e5d22c612b80cf1162189a9b1c0c704ba085a9b0c1df0f3e1712948c7e525214d7e06b80d9004d4d760e881cf26b701f403b8026879b071c3c583cca6b31d8c1c6535784be18c295ac3f9058a4ad29aac3f907e231029a9c5dd03e94d460b5874d0aa14d3e36b8c64a69b191c8d4534ba27e009c1a48388a33302848cc53498bae17546c94acf9abe2b3c6b15347897a2e9a9a2c24d03921744933d2670c454c8e1cd9322a6870e6c0b4874f06f5360e2b885771b054c9e59891db1a9d4ba69938b349eab1e2497448cf83da07bc7aa421f8e9a4cb448d88ed119e189c10f8550a6834cfc64185d116e54cfe2e785dd16d54cf602b803b01154cee9978bfea6731b5c3da53378302158a955c25325552b8e2e78ae2a66b1e248df533384a6065a998d32f1aa615e4597532f8ada15bc59a532d8e9a1db2991c16926454cae0e78210824f04ac09382429f0f085c7c381d105ad4ca62ba8d4aa64f15cc5965325802a006c04553238fd6094c2bc92aaa643074c1fd8210a63f10340e98242a63b074c1f0531b8b1a21aa6bfc1d508c6171a567c4bd1a812ad655a8da7159e12fc6bf4ab5956a130c2608d7a956b2b2c25e8ab4a6331c2c07384b6a5f305bc97c531781421ace36382d48d630b5405280a10215056635886450d6505260a48159004d4c5601b80caa5fb1c2c97e53138d9e0b5a988c7890f654bc697881f2a61f05e41c248b1895222c4475530d839e053410953078bb2094c983530b83021582984c1770ac1) (ReplayFast.packedGroup 6 0x14f42c9532f8c2a186430b8d591abe354c6a5932f0ba205545d44b398a7a2ce2069c0d327823b0c9f38ea6887713b421d87f4a7cf3b4c74280331db6197c28e8433111a22fc9ef923986c6390a738c6150c32166a338c6190c3619cc3388e0f9c1e48e473840d39d0a3b4c76d8bb31db63b343eb877d01a61dac1b48e5c9af700e40d58d7385663a325d9c6730ce2114e30c861b1c2e48e474b40d38066197c20d86190c2e3a9c76685230866223444c93e727d210a48db8e871c8609b441f8d590c2a186430d84531af635cc2e8856f1766055406953e98c2e150476185a11b153a2630c86171d114f9e30c86170c821cdc5598e891d854e9e0d7859a96731f5c9d38b38a7cb19a443553e3806602e440e889708614f8636386f0a7bf16846ee4803900610ba9eec9171089360e2bc8d82a7b7014433a8440a7b3378420b53d38c2e186c24f85a117594f1e12987eb0c464f165f28770a78314c474353bf8c8e0b5a9dac6bb0b42115a9d9c50d23ee005c9d7c64910d54eae30c861b1cf94ea608a813ea74f06bc3bf9212a74702e440c916f02854e0629b8e86a68f14bc21c53378ca6144a916c6150c2e2ee46c685d11b2547866928d95064232ea8d3c6170c36460605586d108cd39fe8b78893085d2d3600d80ca9673185430c859481a7185430d8b3881a3034406987f49677245c3b84b39967215b459d4b478c32185c73f4b4386ca1f02145c38907160d2c145865895c72b8c5a68b430bba2d1a5a6c5d10bae2d328bfc77f0b3545de1758e72a29704142704ed589061cba759c6ed0f793ac6376872e9d3f13743994e9d839224ca74cc06d01663a4e40b880c9d1f4ab43d84e8d80ae022a744c1230a253a1e30c86171d03048c2864e7f885246da6ecc6931bb201ba73ec05908911ed63f287b49cef18049ab4bb58b9e2ed2739c6bb1b7f19846df4e6f89b246ba734c60d0bb224bc72bcbe50ed939561fe91f0973f4d1c5cf4ae395b62b8c56e4e4b87560e2a722d2df0d252afe154917e957b2af455f4e2f80a209fa716c64109e538960a0889fa2de2062221c00d0885108644f84209c3f1e4c2e04e1381e202ea0dac097016906960da81a5048538162ce87590b2937be04b8dee9be319c402784409bdf1aec22d428d8ce20a32425c37d05251fe642587f89bdb02a405583e09bcf1d9499b484d84fe0ce4432884c9bc706ec15f81bc9bc320144404ddd82321cec2794ddba75a211a6ecc32304fd374e1d8859c923b222448e4dd185e60b1a6e7c40f0822304a6e6c35d06be37c47348e59272e370c7184dc783122faa6e1c1c3082236b616d8dac9b7f10cc8c286da9b7701340c4806a9b6b1af436f83f1239936c61798c189b5b0bcc2098c169a7f14842194ab3812e168422e428d809e0a32546c7170d25240e33886be915301bc8f686928d7f1c84349428d893e11020e1d3d91c26070c14686bf1bda4efc0158dce8d7f384c9df81c3051a1afc70993a7115200b40158dd91bc60da43388ddd0556389447d89051c8a1af435d8dda9153384c0e1828d1a7e36b40188db1274e36fc21586bf0daa4f643ee823f045a04143978dcd0e3238b447d89051c8a1aec6e3428d83860a3401793c71c250a3645486bf0daa4f6470993a70fba08fc1168903051a11e423a846f0c6639dc25b872d021a2a92481d3d9047e08b473e8481021a2aca146c8a90d7e1b549ec8e13274e1f7411f822d120636d4737828d1b7d240e36a93d90fba08fc1168e731b860a36240872d151a0434481828c9b6b1afc45481c300122a342408e80951b08fc1168e770cda043448191a88013127c004914b11f122a69df8e128d7f070c70993bf0d7e22a45468d3f9a7e00bc0158de09a7f36ec0198dac951b384c9df93d9274e1f7423f8473234e1ccc5468dcf1c0a36b2546d3d91c264e9c0158de6915337bc0158dd08d7f000c9ec8e13274e2a342408475091a3acc74f8ed51d1e127c47c889d1152116c35f93a31c5d2a367098a8d005e4f1a546ce1327b24e9c3ee823f1cde39f473f847b090e12e47398e77093e1ccc3908d3e8387070c5468dd31d02384c9df93d90fba08fc1168481091a1cb4759810d1daa374439080f51b69374e36a8a8d1ba6070c9ec8e130fba08fc116872f277e240c08693a3090239f470f871905be318a481c7dd27b21b543978e13277e2acc38c89031b6a1af435d93d3090211d474c80f51b852ace9ec8e7d156611d474e49039c264efc3ee93d90daa1cbc14b93a70cba1c646da8e4b0db6240c3fd8e81090238b474480f51b7d392e2088e23862a0cac6504db588222a7c543831314f52ace3ee8e13274e08fc22884b927b21b543978e7d1d1a373c2408eb10e3a127c07a8ab2951b374c14b81c327b2384c9d387dd047e08b46da93bf020a1cbc5468e7d1d1a373c76a8ded009e03bc1758a7b0e3a3ac42348e9d1bcb025c05a8815101601ba546c7dd27b2384c397823f045a4efc08282ad052e2a3471186bd0d76376c38c8dc69bb7376c9d98de49b8f384c9df82eb14f603bc0798dbb1b8e11a46e14a8d8fba4f64397823f045a041470993a7082239fc7478dd11cae37bc338804f01de01bc4068811102e23fc54687211d6611a474f8097016a0c5c5424a8d881e1a5c54f83951519388e7118e458cba384c38c86db05be0bac9d18dda9c5b))) (q (q (ReplayFast.packedGroup 6 0x2f2438c83f121754d4e063921b17ee29841978bca9b8f197c6e353398ae24ef20ccc2530331087e2b6821e86ab195c1aa4d3f806a34fa6ddc29f1b752a3632e8a8c9cd31f847344e138056384a55fc65d157d4cd62e79334916312fc45847e38fc64ce2983c24d26a547f63f29306a2e308a48b8516989ba45a249bc56d126d2d2e9bc91fc968309345a54b3d967a2d02719c5d11c6538ae2b68e2aa49f197c92751898cba46229d6c40b27594d262e89348a65315e499452a98c0a4aa2920c5d5248124be306892e8f231fac3c853f785ca4fda144c17d0511392e0ba8e4a879b0fc41e64d7f8be635fa95cc24d2571247e20d891e91171fcc44553eb80764faa9fdc2270466042a9fcc65f121d4fde04a86bd058d4fd695282d0a6171d9498553f38cee19e43ef4e698ae639a29f6c5ef27d90de63a78378a7e3199c16053ef814202748a953ed89ee4f0269dcd55155212fc69d53eb857a46c29e0c1d50b894ee63ea87cf0e92483a9dbc2310452084a283c01d02f6141a9a2c6c908cd4bd615f808c9f2319fc225428985120e2a798cf3101ea03cc7754f319e6203bc7c852cd84ba036412152bb865e0cdc62351f7857202328dcc67304fd46de30d80dd0485366e128819496971744311496792ce196246fc769264d230646f88c096832d045a58b410ad6366a8c5c7030cb145e605082d6a2ef1f3c3de492584c224949ad8ec58c2e4bd2757c26509be042a754c3df04620e12750c25b2542020c06180bd227a06e274ec5271d093a2e3ed8e7b89ba1cc2719c1c91c6538e612681f29c6709340fa4e2d84964aea068c0cf01a2204c05a47ff8ffe3a9a6adc6150c2e35545d185dd1ab538ae3f58253259a4d42713c49f0879388608b81151c7138762418ec49c1f1fac9a24d95855e02226c2c5a11c5a2aca621c03509d928566c2868b0a2a04c430a86190c2e285474285272412385c766850d23ee0ab400e864f188528567428515026208f430c87d70c2e149c9048e171d9a10a48db91f71b2a0e243278a149ab3185430c8d589bef0e2448c4dab805a4ee26d2c2110f7e182a6cac6150c321f5c900877f0b2d361628a93949af3186430d8e0e9ae708249754d69874e022a6acd2010b2933360db803d1ae5310e14983a70752165a564c11506852b0e4058822943f224448286d8942b0abc8fc40d38262034a483c8491011213605082d488871fdc22147fd9022228a38acd690bb235e2276ce0d01a713b4069848f1dc213b4069848506d21f6c396820b0fae1dfc3fe87d70efe034c2e580291db64fa430a86171ac62ea46af8d590e2a1c5c74e47fd8a76484a36fc48b1d0913b60148df481a71f4436f87bd1c1a1b7c0698ee11da61eb427640d39c1a1b7c3ed872f1db61f5c1b4877f01a61c6477040d39da61f6c12086150c2e32346d28da91b5634dc06985cd27d20c4c6ca93c10a7a33343fe91a722a5034e0698bc28ffb12643fe80c70e323234568832b1a6d1ff675085a11d791b7e01486df1bea121c75c46438c861a4236fc0291c1a12ec33587db0fa20dac36f86c70f821ccc37846df8dbe3a142468df48dbf3b6c3eb8df508f60d8c1b4877f1da6197c3fe93e927823b0c28e842d111a22fc36f47fd86d608dc3e883e109da38cc72183bd05b6310a36fcea71d86390c2d0851d1bb900a676d86170c3600a48d387fd08ee1b14236847308ce02444838a15109a38ac710836b25de387444b81ef103a1b7c05c4a15815e3b6c3ed82410c2a08bc11b8617006639ec73c810b0e660dac079872115862b2410b85d114ad213630b861b0d8a119c048847308da11dc76d884d1d5e39e41b592ef1cc6225c40e8a14909b11cc23684771db6287c42692ee943f02bc11782371cf60dac72f821705c207bc07980af048208bc0858a4a942b0b840f780b8920f37dc7008dfb0cbe00cc218884d912e207416e80f3276d1ff67068ee10ffa00a240dd2df0d291ffe8d38e328ffb1ff476d91a70cba3a14719803308620b9435e87fe8ffb3b6c3eb93eb0a7e14f43be8ecd0ffa3b4c2348edb0fb618543968eb90e2e187c6d347fd86d24fa221dc2f31099034e2e88da88053034c706843b005200cc74240298a7e00a49c946df85ce0b7470e44eb81224e042754671893e4f6a275c097012a389a21dc0d31c1a10ec770867109d63a9a338c2e709db0dac73644eb89d6122474244eb812e3b6c32f84831d7210c407992e0887738340698edb0fb61b54397843b0a2a14fc7538e850e3245da21dd32f1d4e13ac38c843a89d71aec32e86150c360bac8bc8907103606d407580f309c23aa221dc6bb012e107c32e86150c32185c17591790dbe240448389051132206c6f7845d036a02e407981e30c161e8c50f8433142a361427584ed0876462c3fe866f0ce2012c8dc847d1d15287e32e861909ca139c50f8bb323154fae02393928dbf1aec04b86150c2e225c448881d120a02e436f81e30f46182a9f3c673009a0a8c13f53b386d61efa9c0c6c705ad4cbe29a8e869b17185430c81b70b35034e0698e0c9673186430b852f2765034e76980d31d4e4f9c59c93810fae185c3be93eb265e3b0c2d085171b154cbe28a932ea7d7185c75d85a11ab14f9e76980d31d4e4e049f386150c2e3b3476185a11aaa186430b856d1a994fa6766876b1cb94f9e3b486150c32) (ReplayFast.packedGroup 6 0x45e405082d50602400c14c9027277a09c4820839517d20d1c75453bd84e22fda813c2e905d63e1438e832d065e1b5c81390b9154603fc9f84851800e1c8c49c8850a6ab4f143134ae78506392a428c7cf0f7e1f54333877f15ce42742098c5504e221445e583a307322be4614836325154d4e3a7877096771d3c59d40bb8f7e319a05bc0bb000602da69fc02f1a7d4b7e0ef85c8a59701648f450d986560c9c5fb5027865a1b5c1948bfa9e1712fc6364335866a29b41998a5c9e13311c1998bcc866b0cd419b8bca9a7f01bc8d9890e92731f3c3df82711271303e06d8bd984ba031c08249398cce24e417490ce92730da433387cf10a2433c49c8333191a40f41fb92de9697074c1ef4ae78cce433a428c6670c92196c6298c5717961c7419a8a6d219e1eb4891910f10a23fbc242846b006a3e8c87f81b503d220745b0889704ba18142f9932b1a7e144488b490b821a121408248eb81b60c1a391c007010909ce475890b0e4502163339126800f09cc0428d690cda09c434587d50efe0b7c1748719000e0a9c5fb8c0f072a0e845f48aef206205d4785838a800f0b7c17482eb0e32191c32d90631ede407c0508f0b05aa3fd4178829d000d225618f8c2084e72254042827121a20b6c3e787bf04e6409c15390d91e16408a139c66d0d161f543bf87cf0f7e192c3ee87db065a0cbc18b832916963c245308bd917f2074c98e825d01b60c041ef82cb048604941398347004e44f402a8ae71ffa41e47628f1ca083303c1968bf8912b0214138868b0faa1dfc3e787bf21a2410444a8bcd21b30a741538ffc912b43443e787bf0c963c2c1f081db03ae225415382a91e3a00ec9655041a07a4104346833318a941065e58bd707d62f22808c01b010d402e113823302093b160178907809a4f9c483806e9bdb09741084b4b865a2fec1f78bec92731f3c5eb93bd1792486c44acbd7277a2f240e99354810b09c404248758e42318a182c0590895001e3398006810b02141829010800f1a4c47b88fd109222540038430860b1c84323865b0f9e19b41b487bf060a0ba45e9903d053a24e48048fab006a10c41ae88911bda24148c4900a860b0c1416f887521b21c841b4866d071e196c8038673214e1a4c47e8895237a00d48ac48759e1640c21bfc78b10e90c163908bd3053a0aa480387cf0f7e323433684bb0fb624e4620878b060a126c2e5837f16960e3c1d38c53160209443f38e8f12210dfe25d81091dce03cc53d4305927231041c7864b0c8a1f743e787db015e01047958057169649ec1bf83a7060a314c5808cdf04a202fc06380fd1222009c5b78ec5110e320441d85d71c59404639084bb0c8e1f3c33687bf21a2404416d835d20824d4c8bc8f6909294d4e3e783df03a6409c1928d3707f22e62813cc1107ea2fda808c7cf0f7e2f4c81e829d203624e63239026810b021413889389c8b39142184d698e32318a49cc9391ad24044905c2e905ce3e92808d0d105d63e22785c6470c8a4ff2784c32d241535a63e784850f86191c80882e905b64d4c14e82a920360d746b48f0922f23c2a9a9d35324160fcc1968b58a4172fec1fc8b54a023191c86882df1e0a0a74154900706ba35a478491791e0d3c1638c8c02927324e478290110f9e1efc1b48bcd053a406c38c903d24164b7e5b781d324370d741ef5011a5be3c1678289390c8e1f3c6b487bf20220aa47a58719204e40f2808cbd317ae40445a98bcb0642486c5e280db27930974082501187e2409c5e44f05a1a21c645e982a91e5635a63e787db00ae00ec6b48b4a92731f3c24287c312724b7c80887cf00820d741ee83df0142074c06580ff26aa0a741548f04a6ab2f5c9aa8b52a5bf434438c8bd321b30a7480349398f9e12143e1864712724044813c35d1e11404681e90110666311a808d35317ae2f241f88b529273434438c8bd3055224e2807c33118a524e63e787db1e562d2c07f83a719bd021604282ad201e19b415c90db20223ce49fc86731271403e14b865b201e19cc33682b921b23cdc0178f0da7f23766026888d112e223c42488110ff6376249cd2df157d021604289391e1a0ba41738f949e1b3dfc17590ba927324e478686470f9e19b424a87bf27920d746f6c7cf1bda0f741ef82d503be1c2c9a249398c8e191449c902727fb0c04148905580360b5249cc6470f9e0d7478487bf12713c263e783dd07be0c0405382d49273191c78493c9217a24e418082d2927324e438c903d991a31041f58c529273415481e83bd127231029e4cbd317ae2f2438c90bb277b0fac5e54085909602149de911105d242f29dec84b1e1a4d4c5e98bd716a61c6485d935587ee2f2a786c29d2021212e3e787be810b191c32287cf010a0a3c148837d00360b5481383dd277a306418e8c62810b19143e787db06020c1404283dd07c24c741be884b044e027c5a58013021a032a042c0411e120c0481393bd0552021485e8f0d0e3224e481e4f0d96de4d5464649398e320ccc9e49054810b3c241809027060a192c3ee87db018e03049fe893901093c26324864506fa212c00e8358810b02147868f08810b1f743ed8057010a009c0d88171024e073c0974f0d9e6e3c3438c83bd18814ff63e787db1e46015c04283a716954ef69a993bca04f409c17482db2079409e85d82df204d4ef65a98bd317ae)) (q (ReplayFast.packedGroup 6 0x94c09b925316254be63808f08a3a310a421289a50ab615bc4d045518aa24be427183410e911f1e2bb857315fd1dce27c91d08edf1dcc3e3876e927f24fc32c4bf1a92e0c4c5424bdd97ba0c441898bf0a9270c6460e5481a9022f42611ca7d063e308a9ddd3bb14f1299ea498c18800f001ca468a66a9331c045425497950a0c5454954958b9617742e78b61189e031c0ea8212a9270c7c5375491909a0b54052928ea91f17c42e34a8599320cac542548d8dd6137433387349c6720e47194c25814a0b525fdc4dd0e692f8e6128be306260c445fd4be3994a0c945f14c25984a2f5c18c8c56a91717241188562a5071e240e487b1250607caa44c16b0e9a376a5eecc9b064a2f72a42c3f5257d2f7e5ef831129092f7e64f832517bd0f2e3c583caa90f0fd41d08910a34b0e848d2548586262fd25edcbdb064a0c4464c4bdb97b60c4c5f7548397aa315418c8c22a903307c18c8c50a4f72f3462383191831495693d9254a8ff094c73487c923f928e651c83131479306e624831f183551f6612831f18ad51e6579831f15f14eee628916b863e307a541d16b0ed9299e138947894c315e452fc7eb0c4d0c6e18d8a5f14c20c941888a8294c329b418c8a6694bf0c6c52e8a5f0626298218dd3bb064e0c6aa3cc0070e0251e4a3e8a850622298aa3ec00728f21c0418a832717b551ee0c0838ca8f32f3453780070e020c6e18d8c18a5a714b424c47b5848e1f842ee857925a61ed2a3bc16f0aa151d69ff92a4920f241c5e2521da43a1892a39c4c3097a29c28b1d1630c451ff602793830ffa01baa38c1690fd24c8c99987211066246c9a9526f84ba49baa37c5771a9133be1d0839319dd51b66468b6f28d717741fb919aa8d3181c3e0546784a609caa32c5f70c59518ea11848f12255186630945f897a4f143858c58a55705a4955545d86820de2930c24d07da4982931c7f324c6222aa2dc7eb2579001e3358006a4bb49746cd45538e9a154a9a1cb331ac633946ae8ba726860fcc43794599102222a95ec253150d2f863f7862697a70f8c61b4a87a68615e495e4851950e214453d8895912a314a18ecbd317c20c7462983191841515e7f69455a78a318aa29caf915e60c8458054519666513e1968b20961f2c3c18b832d160d2c3e5928313161d51365f482429c5347b4714544b9a2a0e4c6725449823a060aa23c74f07361dc2a22c32d097a50843858d0a84e71fbc1398626a88715d42bc8c76a88304a4121516d8e9e05a48b6543f8f5a42627aecf5d1c5e3e2aa1ec321183d50ee0ef81d70a2150e60c0838aa86f03d45375435803a021a911c5f7244550ce624833714e150c612c9334a85f4ba4a174e2f8cea38baa17d2bb18c550b62a48592a85730a419b8a68a853092c1fb89109e133c24631542791b2220aa12c1270a212f4e5f0831d17a5508e13284db02154bce0e492f3262108769538c8c83ef07dc10e81f8a82b1e2442252b9a68a1262807c1c7243d369e11081f2924f177495c91b50fc50cd6493833517a6403c53d4d9f9b4e2d3c2b78d9ea81f345c1968d62914319d402888a104fd2a5e196832f152d4a66196832f154146e60eb9134a10f21248dc4ffb8fda4a62003c271000d2a1e543832d065e0c5c5414f1ba136422438c90869dfb3fec78d829d1df93fee154829b1ff541068208325065234d2a01c4db0b354a661289298a5d3503c9744a65813e500a493ca65124e5052003d417000d3fb67f69421865a0c5c64c541f8be21ef2a0ecd63166635742bc8d651a2a35745d385dd23352f865f0831706522f6aa0bd41728370cb41948bee9fdb32b41898d1497ef077c1f14be19fda2fdc1898be0a8330184148541798060c9468a51b3a36601d2a0ac32f14c54ffe06f93fea6e71fb41289372a8270944a08c417123a1dc2a07c32f065a2a4aa06d34509212fa61198be9060d4ba6556832b1a29436699492e89c471e248fe4a9f9a5e0c4c6634a879c462a7c1898a869fdb0c941888ca094cb43644938a64920f00b44834fd7901201ba6c8cfed1fad237e46f8d909fdb1c8438e8fec9faf3f6438c8fd6a8171d3c0b4918c80ab015c02a838ca8131fac12985790c4d2d360098b4ca80b120408654038402032a95fc259257d12b6256806108954aee95d8a6ea0230054808540198ca0e846235373a6864dcc20b53fd872a2bd29dec4db10d1427613291de9143213c450919497d30f4c05392a4810b0f4c16b400797d2021484e8006a34b09449de509d8cce1f54138836517a61dfc64593fd21392fa65f48085000e199c3ea877f04e20d7c8d2909d2806501494594010732501e1ca8bcaa80b2b941998af8a8070e841d18bcaa80330a41998bc690cb219444853ff81420c1a6b4c20f0a952f169298626863b0c74190833317890c765e5831d182d02166b48084a77b15e495f4085a77a02129fec39f18a54ef69de8be904e22f4c153909ea7cf08e4082519ba46e466c44552bf8fe64afc44551eda3da01ba9dec6670faa2fa43bf93bca78b311c1908c18a77b09c48d2868d1799469662a833317a940b60278d3ea04f315419b8a7ca0071e348d24ea98042032a5f4c365000d24e630187bc90a32144191832114d9214660b833714cd1c8e19b8a7e800f001c391893910a20b7c17482eb0c8e1f3c3ea86670f7e1dfc8388f85205a) (q (ReplayFast.packedGroup 6 0x1f3c3ea94ff0696527c8be82310452165c836840307c61ac425d92bf26a553fea50947f184553f6625946b16cd53ee37d87cf068e53e6a2183dd29eb076c16a54ed8d620f8a81ec57904a61f3c6298c8d18ea0e84a35947f1cd22dbc81e874f299e30c2715c7cf1c5551e626e92dc9f5f08e40864fa99f5e0bcc7d4545da9da2dca9b8c997241d4c364748622a5bb031c302810902164fec986821300724d7a72bc239021538ae3768938984726b432c4c1b8daa1374345873497cb13740844099813229ba458c25314c22f9496e45a98f16222c255c74d26e1026605d85ab184602649dd825306360a5c9e280070de6225437f8c1b019e12fc53088e911ca245c45784ab0b52421ca7c92dd063e30a22d4c0bb18464eec12993c5112a1bfc60d84bf14c223943f586f30af222c422880cf0c1a001c3e787d528ba0e8460b899b0816483ca4f8167046206044028c4d1c56138c2d48e56a8bb1f5405d8c232776094c9e288950dfe306c25f85790fd6001c9a9831f257e26541f2920f293e0d2c0b3836d02622f129a9c7d50f9e266c907949f069606046268e2b09c61d22611d479146d16ae6118c548133026453743c78aa250520e6c87128ba518204cc0bb277615e43f58253071e183418d8297278a001c37988950dfe306c06784bf1162298447488e5106221c448b88af095653d4a7c840b063e266c61494f7241e05a43a793230aa20de49a994eb032a20144219383022a02641e385ab11360732a7cc25314c223a42bc87eb132a304c90792bd0aa22282a7bc871133630a490781690aa20de4626834128c153ae62594eb185153d605d83a5063553ce5b0831f16b54b762bc87eb25b953c637687bea8871bec3e783df07c20d3c16a8023241d2bf61a383888f8f1f1c5819443190d1f1e3e38afd18e553be63a94eb186153b661a8c7929d705a492954e98dda1cd2a73c1bf23e653960bb8592a9c752fc16054e184c21f743e787db23ea0a5402d8173251e090c0dc80af038a04c40f854df8e9a4dd2a6ec265297600fca1154db8caa1c32a6cc7cf07f64c74a648210a9af08c41f154d584a639a2a69cc2f185a51fc61a54d18d821bc2a67c1d307f60d1c1ef54cd8c0a0862a65c3e329931b2c42654c78f9e180c3e054c5848e188c47488e7106220e46d3cda70329232e3e784010f7d23162bb93510a56231446554c3a6ea1e2c1f889230f61490630892410f12236646c88f2a5e3177c1e683f1038e4bc2845d08b212e18a484c54c1910e20ec91454bf8cee1aa29e2c0bb2789462e1908b5a8e0f1c1c8c55433838e20d28b9c59d22e54be626d9246a57709643f983950ada50cc31347738b061dca254c5ab0951477e1a783dea13b1f843b649598742314a3d3c7d528bd02ee05d870118c502ee05d87a70aca427495d47a792b202ec95d82650f4e477c2c88afa8f4f02ec95d826523be001c97c80bb12b21e9c95d54bd8bfe244aa5dc7dd0fb604740b247a78b0a311c4ce8c5d0fe24774953870b18b2184c12884050e021c1437987d50de2319c1d9945f18560e4c3a98551110a211420b87a7213d52e61d9878092b302ec95d94b512b152de27e93c0a9570a0ca558386a96b17dc4894959800e4be405d92bb296a099406d84db284618d443480bf01062564a59d4b30b3152d60c287010e12001c97c80bb25761aa413280db1226136ca3194230bfe18d443480bf018a1664a59802512e6267c0b281371b2152ce38587d523ba141c89a54b198ca2beca57c57718b552b60e98e54a94b22143e083e5082d517e1d2828328bd51863e787d509f21d2205dc0bb18c150ae27e8748a4370ec4160493386ca486a1a9c283071a23ac1a99178875b00fc0b240bba5f21f743ed87ef01760eb495d80db28c22bec130928f01060edc057899d018e02fc0628b63227a090c8f581b9038a163c0988c5b0bb624ca1d6c0bb075a5184a158c650ada3172a2fc34b070d50ce2a888e89caf172462743ad81761c14384870b000e1f54a198e570aca31942b983aca867518405d942b8fde4be43ea8c4715f6319412c8ae717c230ac474874f072a52b272bd4a50cb205dc21484250ac502ee72b94a9017547463ea83b30efd395e38287090e16001c3ea80bb0aca47442ba8659075b316c27c817f8abe156c0bf844a81774be472b83ad271e001ca3080baa71f311c1c98c2a8177094c3f787050e121f3c37987d5185605a45e28131188e267495f865907ca0ecc1b6877f069e1a2c61c946707d61b5405d532d885210942ad43ada5f2001c3ea8283075a0e1c1c582392955395e9968e570fde4be43808709000e30aca2f86a918ca4af4991827700ca0b02843d3cb271d395e99682530fde4be414b870b05e20e3c72b80eb1856517c6328169257a4c8c3a7857914c22f1402688e9005a245c0378771210e2022813c16928e24af4483c90726a5395e12987ef204e50cca15874f0af212f472b8be0a95b245c3b6532d84a61fbc97c87d505065004a2f8c65295a4cb462e54ad874a50e2a55c34b068e477401192a4a95315bc62e54a798c212f462c52dda57a4c8c96e935295fb1f1ca218afca94b256432c54a3934a1962a50c99f0cb1527e1a58388a93b0e549a9549b806e022a2a8c75302de1f3c3ea88cd10e21542a4bc34b25154cb653088e9122e15e499652538aea) (ReplayFast.packedGroup 6 0x31341e2920e86b71f3c05d8099043a1bec37f86f306b653cc5b08b5b16ca2dcc5b38a4b080a1fb4128831901aa184c2bb826509be2d4c35883a515072d740b4874f0eda246c48a822510de4dd40e2837916be0d041f1435b8f9e001c05d8099043a1bec8d28265295e4db426f85cb0d622f3c1dc882f08060d6c1f18233021a0afca318734905f1bf437f86fb105e04dc62594a118f20fdc4ac8c1a905f1bf437d8a8318ae308c61a895902d231146cd882f24512a0e12386ff150625648c784ab1835463e3f08247231d306e1238c4b183a31a46168c3b080a244406a861302d2071c6f04bcf8176469412386fd000e1f541d28be324aa1f845e78e4f1336483c1a5838d026e4ce40c08c4c979f306c5e751a5848e0c6c1d2903d0fc229cc2bb8137231f393c17c8c2894e7312c60e831f14e540f6a3e8a7e92b31bec3e7834f29f108769e280bb18a622545b7895918ea29ec2bb821d1c9f04dc12883f70bbe24446d3c885110e20c441d8da698df26649074a838dfa1bec61193710fc20be60b4874f15050736003920e81332bec6328099278a02ec00381cd05f23214a408e2b18a2307c63785a916d931be37f8c6b01aa09441d084051c561bfc63586130f8e31cc09b8c6f185e05a40ca882d10de20141bc81c5038e0d0472a8c3e98df269490787d5074a0d2ca4f93b922fa059c2718c7b032a30f68c7935085f307343e782f9080251a404c81cd05f216a420093c5017626a418e87c9818e18249b181d1039e44d480545a989ba031c30486ed0e6a126c9be810886ff182457e42f9839a02649e285a9210e1f241bf84050fd6094c30693c5017630845b78c3129de05a4a6383e507fa222c9b98c4111020be40e388048f931fac6298b611c5653aa2d4d3c5000e16a41bf87c8984f46a413a803b02110dfe3e7837f074215e48cd8b6b8b962bf63769176935b1bf437d94a1241e2c4c4b947c987421f5405d85790fd64f143e789a9063a2dbc1d282890f9231d4a6383e5234a466c25d85cb0ba23204232934b00fe031408447c9a466494c620816715f916a62bc87eb0f9e1f54629899b16c2483c1a5874909c638ac62585a916260e3c474917d119a4d4462645a996c21f3c62581370bb653141bfc3e529e107369e280bb000e1bcc3ea81cd190a31444d2948119121bec37f87ed074209449078c6b0c260dfc5e98c3f07d6105c44093750e9e1d346178c7b074a0f160c0949e86ff184c628825107421fb46448c1f0f9e1bcc5b683f7082e2214443888110e2245c430837f185e05a43a78379275a4dd41a081c5039230fc63f83e305aa02ac2e4876d09fa1f1a1bfc0d50f9e1bcc3ea83a50696527c1c38167046209dc9d682fd038e0b0c1f18c3e839b02649e280070f9e094c2bc83c5039a0e849e58c5318ae393c12e8161299e16a20e6c3c501324f1405d903d06fe09740b08b6b28ba26b405d825d02c22dac00393c50f921fac30686f3039a265c4cc874f07d631ba0e6d3c5017609740b08b6b28ba001c3e4920f28860fac613938b02d2094c95d8a61187a07344744b6b83a653623e4c5790fd6094c6298c5729ee5254986437fa07a0f142bc93c5000e1f2463385790fd61834379946d080a51ac5ae897302d21d3c9078b6b06820d3c1bc837f16bd2dae4b9920f0de651849dc8b6909fa1544a0a8b6aa8db15e43f5825316c253dc2ee930ca07b0f1404c93c50f9e40f4a67945d18ce1f3ca67816104ba15e43f582530c1a001c37985a928da10a421289991bce0fac4d0888b0e9a4dd4440546d8f9e533c0b080bb000e483c1a5944307ca0fac1b68c15074a0c645e4544384ba510a2d4c7eb0c1a1bcc4cd9495186e483c311834b11ca51842d4545d84ba26a46298c8d18820faca2149ad935a51e2a2cc389070e05f41485443a34a4e2e25d92dca07b0f142bc8099278a02ec00387d50f921bec37e903d17c626b461183a509ba4d4ea4f8229047205e4821c10d021602fc89a503d8af2001c727946b16c5393e2bc87eb04a61f3c3ea899b16c2483c2ee834b0c4651843a488e9189a138c46693508f9351b462943c5a78a02ec00386f3207a0f1484387c917a6319c1298e4f095639a43a78c2907d6309a727c7eb0c1a534ca3f874f189630ec637d37528b12f4e0e983fb28851f262bc87eb04a651743b7d4fd1cd21d3c614946b16b90f169e2903d0fd6094c30680070f9e1bcc5e994cf078a0e3c1d0899b18ae312c61b920f0bb20d2c497917d11ca16a6a6f8c4c878b02ec9e2903d0df61f3c5e994cf05a61bf42bc80070de61f5493d83a505120f142d48c23069645f42cb90212716410a2d4c6ff0af21fac12984ab0bb239a449787c90e9a23a4473891711ea1dbc3d7868b0daa1cd425d93530b3a3e441f5930b187912ae62583eb18750f162bc87eb0c1a53fc1a5917d0b2e393c81090430b52315c6228c7d11160f1425545a98fd61834a3f8c4b187616a46374c1ba926312a5e9d3c5207a1bfc2bc87eb04a6183405d80070f9e1bcc3ea8c1b071e0e8460b899b189631245b0840b241e0354589834b293e23941c381670462218413b880505fa071c1618bd298374f1481e857904a6026405d800724f60e94a8083e529f6306c62b8b73188a48cc63c4c1b8fd653f42ec8e69125e1f2447488e7122e23d43b78c1b0f5d540637e86fb0af2))))) (q (q (q (ReplayFast.packedGroup 6 0xcb451a43ab89ba53a21bbc57515f5026604c83bf105e0d6e35391d083cf0ed43c040bb8696516204ccc65017602640f382632445079e05d8099000e1f541df86fb0dfa20bc1bb877307560d6c1308083106e1ea43948109248e033411c80d901ae079c0dd89a502910eae003809901760efc3b987d50df61bf41bb882f06b6098404187a90e4a1ca40849247019a08e406c80d7075631840f3c7730faa1bec37e8377188e317412c84050c1a2674615920f072a05bc2a8888511d2207c063888b246e079c5b143ab875606e429d853d0292109c24847a9810609843ea899518c2317462384050e9a1fac30686f3133a30ac90783952576154425d888511d2211439a86ed111648dc3d48c668ee71f543b98583265a483a4cac17507564a2c1b181b8931b056c4b9c3b1037d20de0418175075647aa1bbcc61133a15b432c877318b902ee04c93c501760ddc1318837191626ac2d5948309be020c9238239076224760dc8911828e055c9af483786ee02ec1df88370aca4dac44a4837877e1bec04c837704c602ec3e7882f06b64db49b584df010652442c38109248e08cc11c80d901ae0ec40dc8131028e082c0ab92a70bca24441b5935f07c2266c4cf8973132e26644d089a30e9e0fa441b49118dfa1bec00387d516ca4a2c9a594a118460d041a3899b12e6266412592f091a3136431a489594ce311a417c0bb24f50efe9e28c6286ef319462d88d10132225405d800706ee26949dd8c512902098404183b1077e24745b643bf8faa1bec37e94a316ca30bc1ca874f07621fb437f8c6b0c26307c20587cf0de6092c10e8c8910de30fc1f481c7082e221444388810aa24eb44218c7b02ce1e340dc8c7f06c62bf21bbc099112a316c05d8c4706ee0e3c1ca8413105e054c1df899715063a844ca482f84b21fac05d87d5105e195c5b28b5d150626542ed8b1304c2020c473883929c20b04394826f248e08e49af88c5828e06e2417c6fd0df602ec00387d5118a4dc44c68261010605d494581b9241e0d1c0988973201e26621bbc0bb0132225462d8c4704b20ddc0a983bf105e195c48883b11d422a0c3a78e6906fe40f2488c0bb04b20c6c4ca874f1cd226a2417c09902a6225437e86fb0176001c462898d01060ec4a73476fa9ca06fa1dfc15304b61bf437d80bb000e1f540ba83a716ca06e4462808313190dde00380bb188e096420287eb0c1a1f743e787db0de61f545e7876f183624444378c3b06322f241d8882f010626b45ae8b5f0e9e2dac91b919b11d223941f2887110861efc1df917525660dda4d6c08304b21f743e787db0faa176c589919b11ce0f9441c87bf29c245d4160482f98760c7c41789ad14d52f265a989ad179130ee5ad8c15135b176c1f4919a932b304c18c8bc692231bf437d80bb000e23144c683b101064dc43f589ad241e23a489889171221263632c89950632263260dc6fd0df6308c5b985db23360f941f4895918892f3e00387d502ea0e9c5b28389135a483c1a388f112e631bc44483e911152d961d3949695fb140c3a44a8398260c7c53449a98b522f8a468c57318c1225604c93c5017626a46458c8518ea0c7444a8a7b11a22dbc1d8891d82a63a82468c08304c2314c12c85730fd61f5458985db11d2239c48b88390762234461894e112234b6ca4e48d182ea4a2c0dc8347026248a4620409981322bea10ec24b07ee244448e909c8133319404c821d1cde4f1405d8895297a29ea2f3c64f0ca61c3210ec099043a52d41adcc470176299a10ec0990176001c3e787d5043a1bfc1ad85e7071e0e849e58c1713362d84624920f0816035412386130696527c8be874902ce08c462684e31caa4d4461b943311a1179e1ad8099254e179a437c3fd12b112ae1d284aa8bcf087437f80bb000e29cc2bb882f026e179c43787ed118a2bf42e5893f07ca0fa44ac8a6b063e305249fc2471b4e105a437c247182e3124614840b01aa184c0b48195105a21bc4028379038a071c1a08e55186d20bea798a4a8bcf02ec18d83a50faa29cc2bb80070f9e091c09b882f0fda2314a4f834b02ce06040bc87491b36143441885e72949231637e86fb0176001c49f920f063e2652417c7cf0faa266c907949f0696059c0c08749032a31342718c3c878b08a4319435b8132087405d80070f9e1bcc3ea835b071e0e849e58c1713362d846258c570816483c09b85df0fc2527c1188181189a1d3492088c5189e138c2f285c486b71f3c00380bb0132087437d86ff0de61f541ad83c529e62d845ad8b6512e62dcc5b38a4b080a1fb412880d50c26483c2bb826526d6137c35884ab15050f161ad87cf000e02ec04c821d0df61bf437f8247078a2f3c13294af26da137c2e586b1105e0f942018c3b18ae31e461a87ed082e04dc60d4c3b848e30ec09b8c4b183a31a4a508c2d080a244406a8613069e05a444383e3038a089261dc247231e312c6168911183705a492e4bcfa07a29cc2bb8137231d0f1637e86fb013202ec00387d5179e0994a57936d26d6137c2e586b1078a308c255d49f030216621e2c6fd0df61f541e28137189652841fb949f02ce08e49518ffa878b091c37e86fb0f9e1f541e294a10956527c1a594d6878b1f8412387d5078912ae62584ab187653044884bcf8faa02ec1238007207a29cc3f08577026e0f1672793391336) (ReplayFast.packedGroup 6 0x231c1a78d2103be0f8c161884d032e0bf4084822904ee01941c6933302d233520fcc7cf0faa0e3c1cd8cd50696527c118822929d9064e2bc87eb048e04dc58985db106e23a44738221106220e40c9884503f107de0fb81f306f232b2422c065225107de0f98caf03ee2a140f988451c5616a45bb484583ee2a1495381f319561bb404c87cf0af221141d083f32336172c3de48458dda1f3c7158c9b108a0f943df4845800e26c49078837038e21bc64941f783e607dc657452b8452395a0fbc1f7150a07cc04c852b26da39bc2e585e516fa2dd45bc87e104a20fd4a4387891d1d14ae0f988450a5632c2422c1f3195514ae0fb8a8503e602642bc852b11060e841fa87cf2336173c2e5884510fe2dda441c9b116ea21fe12e94788a5707dc0f98099000e14ac1d083f528fe329a295c7cf1362326c5ba920f079a254c64943cd8f160fbc8fe41f7950a07cc04c81f7079a4db49b585650a551f8e3e787d50a06222a295c5cb296a17943f18ca5197633143f683a10a551f8e12387e107f21f8c64d8cb5290e07244438883107623d445881f48fc71f84123813705ca4a0c64e47b58cae137c13286fd0f9e0d3c94383e30466076c0869463226a1abc39a43cd848e026464f8ccb0fda521c44288871102233443f82e5196e001c43b89bb241e1bfc65986130de61ed464a9375079a1d341a09461197d1ed64dd920f069e261c3f185d719850b961d08a4483ef07cc65885790fd6091c0f18099000e0fe42ee862311ce23c441c88f51112231ca438c9d1362483c0fb89870bd6100c3b98c9320564984172936e83ef091c3f585790bba188c4788889290e239c41c83f919361ed409b82eb03ed2a5e2ee92b5152a21ec175883b24c128e651c831506562c1a542c1f315092a561fc92b5226e4dba542c099150a2a1e18a831315252a165428098948b15dc72749ad82d226b24dcc60d20062d024d6c74f275a246c3b6499b8e9e1db24c3c1df133525b62e881c915e1065e3ee87db05aa028406b8243020a059c0328196927f17ac9b048c78bba1fac70788b185d64c42438c42926c228aa422c429084e17044dc47e3a41e4ee4a3084e309fa4d447aa8cbc8f5317748b1930683e31fac0f847a7a84202623b9c6cb05a50de6387835383e60d467f6809883e315e412985db12be04dc589925305ce239c110883903e107ce04c80070e020d440f98353164a2d241958325148a2bbca5a870112da0de21a9c7a703e707cc4d692a706a514ae1f981370baa24fa1e3c01b01c64a920f9c7010132001c1a989ad03e61ea482094b506f107ce1a989ad296a001c380809903e60d4c4d683c7064a0e84a37852b0e0252f41bc8987142e393c51a452b874230446048e4f297a2d621e3c7011a290de613280db09b6508c05f8869296618d21a9c1f306a21c046ae41f383e626b49538099065a0d4468941f381320cb41a881f3135a52f468941f381320cb41948351000e0f1c0f994b50e161f3c3ea8d31172e27bc5fa8d1d1a661fa41fc91dd0c261b5ca2f8cdb073605a41a9878b0f1233d44588d2a86a71d3c20487cf0de61f544218845124621c43d983790bae0d04a158d2a83e702641968d17000e02641a88329065a0f1c0f980db0e0253441a98b9d1a4a04dca5f94dd150d0d4e003809906a20ca419683c703e6036c38094d10dae52fca6e8d0d0aee2e3c09b85df1b223f8c3148fe883e71c143e787d51a622e5c4f78bf51a66348c12391dd07f215dc09b85df0fc624a44958831118e20ec29581f309c608840e281c9032a064c695839b00ca17242e28cdb08d60d4a1e3c0070e02534404c832f065a0d4438587cf0de61f5494c83350ee62a5454e8aa3149a1fa48ee86130dae0fe457e8a9728be2a24204874f07364344201834f0e92518427e8a99153615c41e34afd848e0fe42bb81370bbe1f8c494892b118e20ec29581f309c6071c0e48a91153617949b04a8789b63642541c7e1048e15dc09b82f894cf1e248e1499b8bd646721a8c3510e022ccc1a887a7a89e02621a8c70106a2358c1a88099065a345a1a8c099000e26b43d3899b14ce0a5c5418a870e022bf42bc870b19ca3454500816923ba0d440328ffb07ea0fcc6b287c9173d0d4668a80db0c3a04340848bd9044e031405f8b9f26860d441f98277283a39549524a878e020bc45434afd87360e8466e4a8781d633941cd8a8693371e9c4d680070e02299c57e838f07360e844cd8cdc95fb299c14b84bb0f4e26b4075870105e22a0c543c90719c92a0e5338007135a0e944cd4a678e022986a0b80988f4f001c04c89ad28360cb43d3838f0736334c4cdc0db0faa52aa3d3c099288a0cb419489ad01d60bc43d3899b19a51e9e003809914c21e9ca0d4a61865a279c8ee49ad8e024ba404c49ab8082023a4d4c9a905d20b6c81149a9a03e0b7c83943518cae0d441a79303004d241e1298a6111d2245c2bc87eb02d22a1c4839322934b40bc7b249a18f9e1efc24787c092a70fec4a9492787f2249a4cdc25314c223a448b85790fde409a3e4c4010f91257e9298221106d254e1a78b4a8bdf17bca5b49478f9e1f5466a8cd9199e22c627e888b869e1d221a9c0db021a04241148352906f04dc90f482f873622c240fc95f073627023d4c9f3065a28ca3b9c77313e20cac4a94773865a0cbc4a343bf93ea)) (q (ReplayFast.packedGroup 6 0x220e69b8b9907e233da43fd331264d0d56144835490df08a47d748619646091c5cb4845967a436446f46b18d62357241bc3b103811ed633194be8f4f191c38643c990ee0f223b9c6611a7d1bf63e787d50cae1d2428080268df71944a6d43058fba1f3c3ed83048d630c8465545a9813e027412144ab8fba1f6c180830328990efe02e844a86231b2c16a41f183e20c44530435381b60c72188c1f104431c045ed809883e307c404c92e90176088404193bd0faa001c05d808304c207c411094bf132a0ec40fc82c1052a036497c4305a3ea0a52110c0bb060a001c04c81f104420cb41888a2d06a50c4604180db248e1c2494794bf243612b425d84870faa2b9c1df8353062228d451989cf079b0e54a4243bf8aca4c246b1856d1aa10c1604c81f11fd9088611080bb03e2001c1828c9f13de0d4e04180db251e0ec413094bf0582031405f828506f10c161a980bb0106088418280db248e12ec94783b104c207c404c8007297e2f6416080c5017e0a141bc89f1077e249c4bc4379a27a2314013435384420c1405d80db251e020c923848706231f3c24287bc860b07c43d38ca0858b0d7c1f1422183e202641788fec83f319dc34082c083e302640fc80bb03e2098c3ea8083132a1c0404c82211a2e0c4c65742218f9e1f743ed87d503e2137c05d80830e021bf4131810d01b20a5490d917504721beca48809904420ec40dc815706d6051c4d4935f135e0e544d8422183e2137c05d82630106043411c936b0b1a161c9b680990de6102c18992a7076206e40ab8153028e4d7c2f289c113ea27a44f5897913da1f843a7924083e307c404c81f9a9322a1c04c41f183e202ea0fbc4810a9107ce03d92c882df15b40b7896c83e31f541308083132a1bf438086ff0faa137404182610762491c11c80d923d606e414a815702b6051c90d91e90b26158c214935e8177026405d81f316120c4c59041cd844e4b4205dc0bb06a5064e1a38e5504620e2205dc0bb013207dc1898d1682cf4ca46af40bb82ce38ac54281670b52059c71581670dfa02640fb831306222a140f980070faa064c5ee8b55131e483c9538bdf03e20e3c05d891883272a1426e8167013207dc189819303f207dc54281f30b3a1bb437d809906261f3c39a82bd021221345c78d0d026e4ecc7f182df1f61065e01081648327059c9538a8482cf2a1426e819701322a140fb831302ce064c5c78161018e09749fd8212832f064c04c81f70626059c3028b8e832702640fb83131a32059c04c81f706260c4454281f3000e064c13286fb09be1ac49b5840b235e15943f086ff0f9e1bcc3ea8b9116aa25e4309920f09562dfc1cd874f0eda245442193750f122e140e68b94832702640c983ef05ce0b6c1f281f7062607e40b386fb150a07cc003819704ba137406386b10b3a3d9a0cbc979170a25649074193832e059c37f809903ee0c4c542800709ba064c110825d018e042c08480d708724d14249422197262e5c7118b948327065c04c81f7062607e454281f30f9e1194942819307760b142ce90290806097406381d506d6084a0fcc5790aee348a0c9c59f01320c4c00387cf0326483c0e68cf0832f2a1426e81670df61bf437f809903ee0c4c0f980070faa065c305825d17a6031c358810b021208e406b93450b3a0c142b08d8319e20b1481c9035206e127c685419789ba1bec3e787d50be62e4c4bc8b9728fe483c1c7839b079a2dfc5c2949f039a08a43584167950a059ca5a8a8502ce4dac2b2936d048e1bfc04c81f70626102c0f980070faa065c4fa8be31a3e3494907861301aa04dc2558ce1073605a40ca882d100a07242f28d2c839b0d3c5fb4197813207dc189800703e607e41238a8502ce4db42e587e10442099437d84df0d620c442f28197039a1f8412389ed13d204dc9414197a6d61f543da8cf3032e0bf61cd8a8284434ad40e38a9510f60bac92f419797da12ac66741938852109c4f692df13a9059e003809903e607dc18981f90dfe2a143ea84dd0326059c68e89ef17be483c0cb80d50c2634cc12381e3081608843b98cf508060b1495a81c7203e21ec1d2822502d2336a110c6130fc2091c20586f3130e0d3c695946103921e24a448d2682cf2a14003809903e607dc18981f90dfe059c11089f517c6347c90780d50af21fac12381e308160bf43b98cfb08060b140e3901f074a26b467042fd930e0d3c696946112da05ac69442218af21fac123809906260c4400387cf152e177431188e911ce23d446382fd241e1f3c17e851506f2251c41b83a5044120de5f6898717e50de648b899a82cf15e43f582470dfe02640fb83130816001c3ea838f07360de44fa8d1f19c2483c06a834b293e059c9dc896d09fa34b21bcc09906260e3c3f5800703e607e454287cf152e177431188e711ea231c11082fd8852109c4f685eb0b8108863ea851509ba1bf4907894704420d2c114823902f2410ca2c42218a2a1f54a4f894683f31bec37e83e507da0fe44fa8cfb12b219620c9ca8509ba091c04c81f7062607cc00387d5032634cc4f78bdf1a461f842ef920f026e4a0c695819715064ce466d8d270a0645ca0cbc9ef071e0e6c9a98cda8327091c37d86ff01320c4c00387cf0de61f543f585790326346c4f48d2501aa483c54b85dd19e6188c47488e511ce07e4418886111ea) (q (ReplayFast.packedGroup 6 0x445c2908fee95bb19ac13a4aa181b60412340c681051d2a1e6748b8124663342542cbef180a0e545f34a61a94e318a4f9cbcb17aa0e545e3498f97962b941d08bd4923b15540974911910e47aa465cf111fea0a8c83848c789061f02462c55118a5228628e8f3a8f4f0bcc3d34889a27a485a43cc39f073230a23fcc1170a422faa298c53113811e9e1518ec48df741ec290908e8a6b3bec79685211e7501b6006806c844300fc29a89c0817702ec11080bb14c1189633b86630d5915a62b48d4e86a316742c981770ac50d067fc909305463c62182cc0517fa15cc60040bb817607c43ea94b883f3243c01791b2817702ec46392a7060a07e405d88c7254e0a5c07587cf0212134c1a091d10f7e1ef41fe847d06a20bc406d928f0b2a153448e82b106be4a94048801b23d2026431282eb1de21e9c3fc8f511f163dac7ae802d083a09b437d47f98ee61e9e027804d1ebd1bee08a87f88c4b43cc450901a86a307e408487cf01764a9c46383410f7a17c42e587bf07fa0f948e8868b11960ecc26984dd0976159437d83510ab21bcc04c8b0f118a2e1468a87ef0c4a0c5c13988e7193a2dd41758e3286a3221c90b8911251d0d0608484dd20161f742ce859304c20ec48a4888901b60d020fcc0bb118e4a9c0fc8305810616749f591d083f302fc05d87cf03f2036c18291d117921efa0fccb31017645dc24281f9060a1a9c1a8430581762cc448e88c7254e27cc2ce41f9839a07e406280bf0176231c95387d523a20b0439a898f05120c14130859c8b6b0ecc6e944ad8e8e2a821a0c68113e6067c0ab814704c21f542c984ad0ac610a443c935f09a6179c3d391a1068221ac2da8498895b1a0421284ad10f127ce130876e923b1f3c9d948c78f9e24e2430c861171e311c1f68cf0918b0c4c1968c9716f6331c9198cb88ab32b742ac48b1a10e2be2444d3f129c521e6130810716ca2472430c86107e60fa461c486196c60f9c5c3485d84de009a2dac7dd229216d4543476f8ede06e23e4d08727fa2c0a3dac39b05f112ae2558b4a8ab3231c430455196ee2dbc1f38b8a89570e845424465872a0e8458b4415916223146a5856b1aa50d063ee87db28490796a008afa81771f3c5c480db179e121c241928f03ca0d0401180bb23a21f0415b83fd25490f2640f89f286832f3c5c481e5020601fc03c80db090e4a3c23f848309761bbc37692a70daa1f3c37987d523ba517c3e087c907ca0ff420a83b323a21e0434582b70aca23ac95282c30956008423281830b021564a5d8b91068202641e48d150aa2231c1394551972e348c444920c87932b741968b490fe64afc3138b1d15be23940e383c8882b2f3c5c480db090e4a3c05d41e59712036c5e78487251e11b424184bb0dde1bb495387cf17b2402c4438105048a2e543e083fd03ca008c5ce41e587ca1ed41d987d50f02159434587cf0b8e1b0436a86f323ba0a2c5ce80ad05860dac04c8bdd0faa1e042b2832d03ca160420a87f3257e189c56f8b1d11d223940e38b7910ee4a0220acb831b322efc6768d051b4215440e3878d10f20f3a0f2c32d0daa2d243f992bf0c4e105456f88e511ce21dc42e82ef03ca2c741e7878d168a362258eccd107262c725a4cd8f17062d245df81371f7d2f7668a82731a251056196841515be2e0c31388e710722f4c6c48d03168b48cc5a24bd38392174471c4bcf979e4fac5e94b7d9a262df468a4bd3979e020c5ca4bcf9712036c9238109017e2e544d08bc987fa2e7615892a4972b474405d4b918f9e1f543a44b898dda0d425c2cc9f062e34ba598c3651341059e86c816716612a0e2b0887e903f2a0c1d0881e970733b41c98b4896fb12f46854b799b2e33ac5a283930aa12dde1f983e918812b7e56f839317010a2e1d2828a96d74854a7a91f096cb08a411c810696bf31842bc8afa95bb231c128824b15b92d665ac83eb07ee2e225accd0707d22f025aac59d09f6166a096c12d0a8d27c63e781d713e20f8a5a5cb8307262b8259fc1230e9127ce4f9896e967b3c7c0778f78965f15cc2ec9290965b3dc40778f16850301441404b2582c25332522c7ed14892c4e390871d224d2c1e4f88026860b1f743ed830524960a5257ec7eb0e9a15b49aa4aa1825a1442547c15323e52a263a7839512f128ee5478a3b07420e6c5444a8f9542291c1c98a8e95df1c943da4167830a43640b385771a8d2b9e305940c95af15bc6604abd8af215c465f4a99830a2af254bc5370e911e463908790952b14ac1c64a878f9e1f54a454a8595b20e5456b4a83903e0e544ad4a458fc234ca4f9c9f30726274251ac4dd092927d699a8d1093e31f743ed8125288127be0ed91b889ab099406e84d5021527b63f8841693d70ae4157838a93d31c7489049d58fda105a4c7c425131d273e5cb8cf507e234ca4e0c12302c926c61f58b86935b367c4d889ad169126c62bc85711b3126b62b68b3e935342ec38c90b8932b265439087191e6d265679a871d1e8d263e21386fb130f037425949798fda50424b6c0d900c5256658b83951649251e6779398924f1fb4a0949158cc240b2182c05f0609237e27d855e918f0964126825315b10a26144934a918b15dc2b88d4291632cb459785691669222e2e885db1a89222669185d51a5519fe33f8446910f08a49f347a78c8a1e9a358d2bf0d61) (ReplayFast.packedGroup 6 0x22d42bd84c7030a06340c580eb1cb647dc6ea411f8006382c08f8ec1006a184c307860d087e3b44294842f111a224c44787f71132238445a85e30bc213140f587a30e1e37cc22c8ed90e2e3b7c23d86f11d4a1ad422b44598c22183421e8e950cf615543548d4f0b16350a21fc0031c16047c76086130c1e1844306845f111a223c3fb8899116a131438784591dbe1c5c76c843d1d2a15546a785e51a9910f63098611087a10fc8ca866f009e385435682b71ba91166309860f08ee123c7528df3012e116222fc0031c16047c76080350c26183c308860d237a10c476f86390c6e197c76c8477091e3a946f98457114e226c45a843d098e3a54078867b0aaa4e7c6ea411f806a148421791d7023d0d86307860d10d6117c28a852f0a720d846f9445f808e3b7c309860f10d611d428a852f1d4a3b0435d8457228a047a1b0ced11d8207ac08f88c10bc5047e3078611022e13c2023c6130c1e1834334848d10d637cc24484730a2a3b4475281eb012e178c22c889911b9000e0238edf00063a0c08f8ea508be22cc309860d098e12340798df2808f000c74188f91db2199408f8ea5008e21ac309860f0d76115c45588c308be237430685150a7e14dc7688ec10bc24f7c3d68e4106c239aa47cc0031d06047c752845f116613d6309860d09ab1c84262445f8c26183c44c845708b21aec04b81239dbe12346f9411f80063a0c23884f50246184c30684d508be34f476f8ed100063a0c02386130c2212ec31691431db21c5c08f85871a71047e30991af1382059408f85c522c21f3c3968bb11ad6177c6c044d58976341c3168d0700063a0c23a84f502463b7c02386130c1e184425d91431db21c5c26a8d6f1aee161c7378197192913560918edf00063a0c8a18ed90e2e341c23a860f0c2212ec26a91571b2d13560918edf00063a0c8a18ed90e2e37cc023858711f2375466d844509aa021a66dc60f0976336c6ab4d0789ea048c76f8ed100063a0c307860d0976361c68391431db21c5c39a8da09a0f011c76585171d824ebc8ff4d038452157247cc60f0c1a03c46aa8d5726da2aa227ac0031d0614dc760851502463b7c309860d08ea37cc27a871d01e6132a27ac60f116622fc6ee83631c81048e00184731d05001630986110096016421f8e948007184c30786110c1a01146838df31a163b6432f8d031baa1c8426288b3116a1fdc44c88bf111e10c4001800511f2116474a8ea5084a01640518027024604847608e410e7613d2681cd0b1db20aa46814d0b808a46c49f582971a063752683cd0b1baa00cc02286130c1a03cc2638d07116a0af444792ef1db1341e01986130c1a341a685c033008a184c3068d0301e20a5c683c4c7116a223c8de8add1dbd340e022802f0c26183407a8d0300de013470a84c7116a223c9fc8ed91a0b0ac48d84d038c26183440688b7098d33ee03b91ea99eb1aec22e4cf3805601ba678c25924c533be01d80571b2933b63808142999f01846674ceb88021f12674c6a10d36196266ec7590efd336e37f8633045612da668d12d0529333e343844a8ac31d842b044fb885213ec91f4ccb87aa4c4a660c70122ca33041844cc78c9a191c3574cc58036037c14991648e7f1d0c39f87de99871d743ef87430ac532fe65f80b49983037c16b4cbf90c6205265ec1b725e932ee8f4867b077e01848b24cb98cfa0a4a65bc4d90e6532d615a9210996709241fc80b103e91ebe3c485d30f5d32b60a5815d247d32861ef812f0f3e1e642854bd387ee2f4a64ece531ca2090a64dc6630d511d5e3ab87550cb130fe1da83b102b122963ac85810ef915c60da88a51bdd154e0b585710aa5304636e92c7016d17263ac856080eb14242e4407380ea0004039425f87f64c720f9ce6f182230fca118c691822097c2ff8153042639bc10c93b7080230fca118a8f03e6020419a4c238d8a119a0f9cc2303e60cd264bd3f30d51325633f84670c8e1b14435849a98df473c1094c6987620cd261fc25f0bfe30441198153042519fe24b93e509250546971830d0e1619fa0a2c151028a104491f824303a249aa61ec027247e015c1864c3b8ba6139488a4c23884e108c32a864b0de2126260fc1750371306e21384230caa192c3788490982339bc606c0c7285d2b7e56f90e2981726740134c098c8a19343784c05874e0a4a5fac08900a6016425b405d889a01748a64bf380b202225f6c24907f202c49794be78d861bc25f1c7cf0e5d2f7e30187c497bb0ed493e4bcf8f9e1cc25e4c13124512f0e34e86a30f1d2e9e13185910c69050e3538732827b050c002813c973b19ec35646ab8cc6193436187770d552e5602787190cba0aa47144b5987d62f0a4e7cb59139d2e463f787e51a6d2e266b08d1307ee2e925c2c02d1b7524de2e689368443082c1104a458fd629125c0c75f28bd2de637c92948a0f1d7428345ef8f2e17ba4a9c79912a52dde3b2943896cb1a1ca0c40d18f3635fa049c09301a1289e1718db48ad3289c2b48d5f0ace354a542c0351ce50e665428b6507320e7c6694b6599ce0e4468b4b4b8a564dea312c7250c492d266ae8d570ba22e9a5a2c017003a022a598c03b15b915a651385730ad119de33b86650d59289e6a38d4b0ada350a510ca21144e139450b4b1d80b23e42576cc0d181615c45764b178a36149c28c8fde95bf)))) (q (q (ReplayFast.packedGroup 6 0x3a862e88a2a9c3f109c2148e1e930b26142eb85dd144926164c285cf130525fe4bf85df0bba284a4bfc97f0bb2261274acfa101de3d12747c1770ab93a0e3ac932c9cd742fc864851d214517a62f481d49cd30fc49b7443f884e10a43c9843e9cb71c2c212842701ce12e272bc6ff096107560ea92fe9ca7109421386f30dea12e45034e5184b20fac99a4e399cde121c60d4e2b8af215bc7158a190eb22842719c425085205a40b589c69c5715942b7932d142138a607391509c47096c0a98214938f271c6f38a10839f073c0a5821496b3263c5ac4e1594c60cac5f743318662311a6f9cb610662292a33bc3eb165d135e33b84d697e7180c2a4467780b200ec5f980db0cee378697e8f91061919de20880590076022c5f980db02a209848a48425199e44e49128677074e029c9a545b98fbe16e46da4dd58f6e1f7a6e9c4d308ee45326ddc4d3199d36d639f851089af016426b803b01112fee39887330cf64882341c5550a9119de3418765273d135e26b867716ca367a58ec24d0ba24872349c3eb26dd135e26b8b3117f5135e33b81590cf64b2c9108b1d09ae1a4a6b5c5dd049a46fa33bc677063927b66f089ec8cef137402c8d6b063a2c74399867b273e162433b4d6b863a01642128b1d0e661cc433d92cb273e037469986c51ad609846da4b1d8dfe2c726b5d49b0a56042c6748d6b045a1d0c5fa4db588f6042a6d3c6c10d861f7a6cfc31d066a07c469e4d998c1622e2684c3f314b52f468ee86590d8e454a317c2650c5e123c0854b8b8d821b1c9344b5995ca2f445e58b5317aa2f5c2bc946a9107220c5ac8b8b07ee34225acc3e916b1365e53d8f0b19093656167870524d136262fb854291bf1d6446f4d83a18e3f2429390a6935344bc4d44aeda6762bb26bfcff10a4e447a6bbc2d505a21b3c1ef4d718c820d126b7c0f303d202da6b5c7590abd355e1869165000e53426a2c6c71a89354e13186349aa300d42184d4f8cbe19cc7224d4d85ce02e26a2d38105a602941864d43806a14a49264d3d81b60c3269cc03b010d34ce06e86ff09ae4532698c6c722f1297e12b8a5e9a5f1bb492446e182ea1b82693d1c90279347e04c872e80d32f34537806915f534763b2947a9037206c9fc442188424e0a42ac85510c60ce268dc6a10ead342e14991e500b6454a420c11b1081341e141830c97bb1d6c5ee4cdb8bae4bca25bc6ff088a12da64ac2f327ed2fd630c92c4974f193c32486ae973b036c49fc25d018e4e2227bc4f7127d0d663a28358969f036c7578ac9a6da137c247873093ab097410a49c1928e2d3a47cc40902d220d20b7c7eb02dd1dc614f82a30ee123863cc91de91bb197c9e846818d02479439948d581b623ac8a982430e121b82469c60919d523062d9850a8df71bec7df48bd8d3e1a9432c48bba892090a45cc4931846126a458c7c9116122ce330865f224d227e85490b5093e42ba449c64d0c8e1aa23d1c34907091e6e3e783de8f2f4b2410840b9806207a405c46938cf60af433387310d5919de01d82bd011519be1288255148519a61208615045e186c0858aa48c7301148d8426b84d602543fa45f1913e04fa2f1c6190c3613122f0d2e1121d15f63ed872f0af711fc39944f5a41e1cca278c24d24cd131633d844683bb077426244ef8bee099431744d58f624ab44ea421d872a0872263c23f096d077e0ef879f07bd13160ec802689674abc20b445f896212cc3ea82390ac5116625884b30f9e4b9a22bc1df252510fe2f885c0887b1e5c3cd865886df037425b4361a97e1aa433d84b6832f00540cb411f8cf21d7432c40478082032a021c04310d500f645a88a6800b00740b24003800a396c0018ed9054e10f2001c11f1d060dbc6ea803d000a396c0018e0b0c261844306866526fa0d8428a80471d963b7c0c6857b11a622dc38e84c4887b047c741836f1baa00f40028e5b0006382c309860d008e3b7c38b865d098a22ec47e86990ed619b41b08eca86df184c306843d000a396c0018e0b031222f440880f5054a01ca091c09d01464532002c11f1d06048c00291c682470dbc27a8ed8800b0a5c00282ad1c2900161b78ed9117623f445e88110006382c0028dd5005a047c741804d0ce601bc54680f102450dbe0018e0b000a375401686130c1a0dbc14b82b51c2a03d402684c700de204445e436f800a3754309860d06de227445b843d81ea131a1b7c11f1d0619940028dd50006382c30986110c1a0dbc38784c51172235421e8cb50d5e385433d91951d2910f6308860d0ed21dec765818b0af90dbe21e86ad0cf63a52002c11f1d06000c70586110c1a00f421f88b311721fdc46a800506de3b64332937d057e0d8428a808b1d9606142bd436f887e22cc3fb8005117623f445c88d5021e047c741803d0006382c308860d08ae3a540238edf0e2e19741b78693052e022c0c281b71d9615ec28a939286df18fc3398e15056644e48d6836f1592390222bc6130c224e8221fc11f1d0600f430986110c1a12ec26284c70e1e03ac27a8ed90cca32f415f92f50d5a056433b8b9d03422e9c2b08bf51ae1047e0018e0b006a184c306843f1d96047c32d8431111e22d426284571db2198c38e8ede88af183430980031c1600d421f8ecb023e196c218888f116a135221fc0031c16184c308860d0a4e13bc449888f11aa) (ReplayFast.packedGroup 6 0x24c2ae8fe91292154c2b586f5140e24dc2e689e711920e5491b88e90e262cea2b5c0930ad627e22f6c74d0e9e271a2b5ca2d1fd225242b584bd0f1a183c2038a030aba109421489370b9a188447288430e9e270c6f389fa8ad7154c3c6860f080e280c049855d140e24dc2e688c90e9e210c4dc88e512fa188425d8f1e89531094214874d0e9e15aa1e4c023003249e495380ca82d702ec69e4093940620cc2fc89ff012624ec0b58961097610942148de70fd6157421189c302d20e6c4a1895c82d705ac477809282d71094214893b1bce17e44ff816b012617b421383c908be12a448d80eb0fd617b42ae860d281218844b485d11e3e255a306c8e5115e23a448b87eb0aba25844e189f702d20e6c3a792bd288e4c8c4ae8771005a241c3fe8b7889531fac3068aa511f22524472825712c228044fe9023138627dc45781690e9e1bd406788050952210a1e4c3c913cd23e62ae940914be24f21e4c8f909761094214893b1bce17e44ff83c90852108c2a4813112c2096421284291bce1fac2ae8967178925761298bc4927717e404984230852166c30185408bf305ac04985f913f61094214857f1a0618c248dca23140105ae0b588338126108c214815b17e505ae0b589608edb1fac5a0416b82d620cc48d855d0e9a279c3f683a10ed905ae2ae809302d6108c214893b13ce366c4a1c13117e524ee1d089e68bdb17b470f48f98c06024a477c423084e1bb430184908fcb109c214884326ea1e2480743cd81b6341a049c4230852024c0ad83cd0b1a36221e6c09302b615744ff923d076228144f387e51d96280c195894904c2020c06d8c1f248e270c25d83cc8fcb009400f80230032302c3d9c31313651ea604192168bf71d3c4e44135884a10a43a6874f1465024e04989ff026a25ec211842902c217ec2a4457587f64bea09ac093026a27fa2a9c425084e3a8220cc3a1285104d60f18023003204d406585f7032b136c9b68c1a826b192c32a8423084e04d437885f709b2124a09ac423084e17dc24c40ed884e10a44ae409392c228140ca809301da279a099c3f1244d03b62ae85dd0fca093431188e71072108c213842928d60e8451484570bd6278c5e48548812715742ee87e5049a188c47388f511ca235c20c8789039223bc2a98133026a279c20283f728d61ea43d983a105d624ec2ba809301da15c2464c425085227146f38a08905b109421489428aeb1574126862311e21834212842915e223e40b58f3713a1154e3f285dd0aba093431188e710722f4c4f34195884610a40ca896f12ad06562118429032a25bc4c4419584a628143f2861d0c1a15742118425084e10a40ca882d1062232447494090c4612ec2e5854902c215d44c2845725fe170422c897704621f344be93750ac6128c2a98980832b28142128429032a379c30e855d0b36227a0cac3c904a61f942ae8423085206542a485cb0c4623a448b8964832b15740988161032a05a44ba496f82c218142a4496782d2270a4b2c55d0fca266c4e1465788ae27922bbc425085226bc6f389b68aeb1094214874d0e9e3aba2b7c6f91bb515ae50d8de71395159e44f855d884610a42b2896f0ace3a3c2ae856b0a8225922b5c55d0aca159c7478e830ae915762b284250852159c2ae822912de18c47478e83084625ac51785770a82400a2b3c5670aca25bc2b5929b13fd159e4fd85670ad61594699456b92de15942b7856b143a4d5c4b78565084610a42a0856b13021954328864b0cae259c4b78025084600642148a1102ca04dc7ee8fcd0a2e3f2a2b5c96f0aca3b042b5456f8ade27ea699cd3313f1288e2128427097612f44c389f682331cec08c4a1984b6084411881bc92df25bc7d785651a663fec2b7c56f12c125be7d785651f6228645118e8f12ca15d62ba896e92cb38ac4b24a198ace15b450c4a23942215cc5114fb19f5e159474189fb0ace27e27d7cfaf0bee27fa7d7c9ff13f23ec481485fd140a409c7d75029884610a41b58b16a04f0fdc4f35023880a279a807ca2508ae277a2b5c9610ad627e27fdc9fb0aca3a3c7418ffb12c227fc2bc8a029ff717dc7fd89f8a00738ac509496f8ae625ba7fdc5651d063fec2bb8a029ff7159474789609fd30cdc4f34fb18bfe25ea699c423085234ca7d7c423214e10a428c90c09f1717fc4ab4e8f884a10a47474f79846e1f7a7aac75b070d046608c83bd068a215c8e64d3382b6151a44fc99d1eaa279c212842706560cb41898949140226cc69984dd01b627dc44f893f07e625ea7b5c7e50f513d9e19589e69ecb104c4f34f55884610a41b585471eaa27e27afc6db230a243a7aec7cd0f010a0633a82809eab108c21490df1ea33f9429091129e8f1f343df4f379bce288a79ac4bb097e3c2c4fb4f1f887e008c2118609018e22e258bc565162d3c5e2688f0b884a109c72b4ed182ee3b42750c4d3130d2d3e3808b4e93172614750898a9dbf121c0864ed9817649a2308c423084e031c304849887030e041494587884a10a430686110c2628344b18a090b0e3a3a768c4250852161c2ae4ecb804a007c0118019181525764b4845712b9275e213842913ae115c4fe4a33939a379c50e49439286379c4a64a2d945a28bc3f78a32945b1fa43f58a2c9d8b093ca054ea19d4228c2760c42308521502757c9751bce2602752c3271339)) (q (ReplayFast.packedGroup 6 0x12a220cc521019e024c0128019084a15ac7e841d583aa03b404980cf09aa182a106c1d501da06bc25d8093019e1094213842921d6127c106860b08ae277c4ec8f0b130e15ba106ca03140a1f84212842921d606bc24f8ebf01da12ec06784270946275c4fb897b13f612c43a686f32481075607684bb08b206bc0ea849f041a12842148419222912860678093084e10a44c5897f0cad106625d845901da06bc0ea849f041a157428e911b01261094213842909d2164a106c0cf140610a42518a0513ae30ec4fd41d5884a10a410640ed897603b496c81d4841b43ac28e90ee83ab03b410681d5035e12ec5018423084a109c21484192046289424885d318761b5488a8a1d094213a622f89f6883303b410681af097610942ec90ef093e161c4fb420d8976108c21384930922031c27440ed8bfe11640d784bb0126280c2ae8425084e10a4106911321d6127c07685530b2e153422f88c9141e283420c89628aa700d40988425085243ac24f855d2226078c25d864b0caa108c21381850aa63cec0db86fb0b4e3e6424a809701e602cc40a88b50de21c3c26445a78852083c7b290c08aa7109421490eb009e154c7cc848f2232198407a89308aa7025c0788e9881db11642128429041a43ac75f855d2226078c2f985ff0b9606bc25d8423084e3f7c1058f99092a025c01986d501da06140d68f3b01e2013c74c420d8be617fc22c81af1406148410685ed09ca154a106c5ff0b9612ec2118425084e127c7488fd10416083424a90ad0daa128451589e707ea268a250c4a10b4e2814001855d0fc21ebc495892311da210c09a923713cd116622c85ad0be6108c21490dd08b216b421384bb084a479c2f684e50bfe154e2a98f1713ed154e04989f70976109421384290aa6117c4a685e9143917b625d8093084a109c2148a0b0bfe154c78b845f144a253c2f4c4c3144116b622c81af0976108c21284270852075487091e721ba168450585879e2e306a274ce3912aa306c79a8a3088b306bc25d84e908b2161c211842921c243742d089830bbe21c22c3c0cf084627944ee85d321c111660678423084a109c214845708b2479c4ec44e9884610a486e84bb0126033c2118425084e10a48f384e90c16115c4ec89df0aa63c5c2b7c94509862782274c423084e12ec21291e7019e280c254c4f10947109421384290a9a117c76888c9141e25f417e8962835f108c21390d7084e10a427490f90a3a12a42f98429084e43e428e84a909d217fc21384e9085243e428e84a90a423f4c10690b3041610948738ea30aba43ec25d8423092a1b5407681af1eca4202076c0030976280c0498425084e10a42cb8de708be15bc3f080ed026a28942518a0c81db280c3f080ed12b6272c12987af236a24ba076ca030fc2000c067874f0832258c07684a38946299c3d744198e9e10622b7c55d146225c44e987eb04a61ed2274c4e90126033c0128019084e10a487c851d0a4212a47e9860b0ad7059476884f193f613944eb44e9819e13562cf89d68953109c87e44178fd618821e7c55d084e43dc87e862921f507d60e983ff1c450656067819483e71f343e0419587fa2662099c0bb0e61044e34991b5246d033e04989f9019e0f3c08985ff032a109421481f51bce07cc2f48a030266279c3c583eb103e105c12a82511279105e3f0855d082e135444285d3122e12a484e4113822625ea20cc39b29a90f3e04989f9140604cc4ff89e70f16096433b42c781261574111c593113d07d60f985ae8267033c5024113819e281404981130bbe27e2089c1130496279a089c41909e2161c1e78093140e13a41f88a030fc21e2c0e384070ad626d42b786f30dee04cc43e8113044620d2099c3f114061f843c5892d0f61044e1f881c7107a21f40fa813324a20254018811305ba0b1c414813e8adf1f84a61456b87e21e2c0e384070aba108c21386f90f96211c479883d11da23d40fa86231cd202bc44f8a130daa1264314849489e30f3c0498e5b0aa63c5c4da894b0646285a21fc6130add10661e784e914061f843c583bb080e024c011865505ae267c21f89b51cb6279c50384190656184c440894b1086036c7299265142d10fe7198247038e4ad443d883b275a32cc503855312950f3e06783cf08460fc4214920703c60eec20143cf8f16280c3f083f10f6224ac41d81312452279a067c43f012627e41e784f113fa15ac50184070f1a4a9c2d684d903961754067878d0c1e101c50089fb0fd21bd43a688d9124116b61e785ad0b5e07cc4bd45af812615742cc889e8b5b13c41e7840713fa1e342b584d90396033e3078a03084a10a46f38ed112c228044a489c30fd21bd40678ec48aef133c4fb456b93ee13c426783ce89e30f241e744e99406024c21284290bd90f2621184270bfa0f2424943cf940615ac1e78a2513461fac2ae8423084e1bb47b3894f09ba28d43088491015e260c2e581c707da13c21e7c56b079e27fa273c09313f10f3e04989f90dda234c4bd85cd0dda072c3c68a030aba108c213876d11ca239c43b88d7107216bc2d684e909ce15dc17889e707d248a4716919723360f3c2908097072a435416e82c710ae0d0a2bbc5cd0aba280c3b688e7107224dc3768423084e279c1f48e2d233602bc1ca8a350aee0c7c416456b940215ac4f3832d134515ae4ff8a2d1406) (q (ReplayFast.packedGroup 6 0x1340278452907b180c67c483b93622e3a41cc283170209bc13881790b5e1c4a3a9c75328ed20d637286eb09d120ce37386ef0cdd20b601b92d486b70d6c0a1482984a21fb48b6481f806a10ba402c2bb238d1e4e3c9941e8f1f175c3c747fd8a3606ea3f9c6630de11f962eb8bec8f97097406386050f6b1a4c10947b381561b4416a47b181ce05423d7c25b24060842072c0e5004d1e8e1d392ce8f2f095c597478f83924714a1394288ee32d9425a8cce8edb013c07a91ed12050006000800d027d1d5e16e885527ed1d0e33e867b00c6009a34ccb7f15b22e5c4178b9a8d2f1a6431b8696803300645e8471380324c02383c0191a351be600c88bc887b006421e411f8032047a0eec01903b91bde00c879689eb006427a46f5803230f2349c019259119de00c8bc28cdf00643ab4659803232b20a2c0190289195e00c92968cab0064674465180322222325c019160d0a2e00c828a8c4f006442e4621803227ba308c01910d90a2600c828886f300641bc460f80321c1a306c01925b917ee00c89248bf300649dc45f380324d6a2f6c01926b917a600c935e829300640a445b3803246622d7c01923b916b600c91708b4f006496b45878032490a2bbc019241d15be00c91fa8ad7006449a4567803246ea2aec0190f1d154e00c913e8a37006489e451780324502278c0192269009e00c802689d3006432c44e78e8616cc28944d58f9e1cca25bc2351ef1044e3f38112849b09347b5443b873610ea00fc079003d037606e8dd28953160446f44a58e862302251c0e5096d12863c9948e82e705cc67d41d984b219ba0bcc1790f4501d60ec807488bf1fcc5c844598142332a001c0031d6d115e00c923e887715e4a3844298742249a1aac75f06a9109e3f5895e843f1fac10f442587264dca1bdc0dd22990bee1318632844b1d3c0b4840b0c1e072c112940b10e60bec1bd4423813e042a20cc0190106222220bc67d056e47e21ffc55525c50f3e1ef83db07931b3c42643af855e471a17cc2df08750bbe6b08ba50bae3552163c5290a424232111c51b162e3d420eac0190f321e7467441af8a46145c86e41958baa177c2ed8da281271bfc39940259efe42dc0f58fc28047093412582491539007e142896c803326740ca8025003e008c00c80931816075450092570f66279a049c023004a007c00c8c0b140212ec04981af0aba279ca4282ee8127088c502809314020d6c75881d581260754111c2c7044626445008949003e1944149923113ce0c644d9422381260ea4765822313ce0c944c842ef89b227fa0eac6a7140106be0ea809305f2279c0d789610aba227c2c889ff0fe609647b2899d065a0c4c50089b30d4e036c9328ced24924a3c16184bb0daa02bc31382ef10be23c217cc025003e008c00c894913ce0cac60541d583aa2524163cea5132107560ea899113860e444f341d593ce024c0d7896113220ebc5ee923b068e07541998a0083ab008c32a82d724c906be0d781d5071e279c1ce89910447024c3ad80ed140108363ea877e83eb1f3c3e041d593ce0e4c4e140ed8d4e1dfa067c75b0715024e06780ed035e28043768092835f26740cac32d13cd024e0d78093084a10a426e87310faa0d442b340cf83aa065410680ed019e18240fa8998841b3d9c4a4419592f606bc049855d044606bc0ca820d09c2396c4a0420d832a06bc0118019084a109c214845f154a032c012801f004600644a48c0b01623e5a0cac425085207540bb85630f9a1f542a680ed0dda1cc407686ed0976279c07687bf07ca065450181af0aba083495f832b072a20b2106c32b12a107560d780930aba167444f41af835e4a9c07641af81da009400f8023003225241e484d914020cbc60541358f2a0ffc30087c081db281407684e70ba60b1a076c1af082e0be42ae80ed140604d420c83cf03aa083425287e10c26109421487b11246210c3a785af1bce270a17cc55d01da280c09a8419079e075410684a50fc2184c76882c70f121ec417c892310861d342fd42f9826a15740768a0308320f3c0ea820d094a1f8430987b11246210c1d382f888333b1c76786291d690be676880cf14061d2c3a6928b068e276a106c55d084a43b4877862921d104d650187e1041a075430980cf0aba109c21489df204604d422b8a250f121ec44948923122e1f9484e86f9071e26ec4f3839507420e7c4e6896b13260d1c1418ef6835f08344ff856713ce10642738a0301da1574211842907ee06bc768881f21160be4314836924190be6501881f09ce1f84076855d084610a488690db220a3e2c290825105f217fc4ba4419884a10a46f38419035f116431481ae88b3139c067842909e2445220cc4250852379c0498592882f1e24163c0cf13ad08362128429041a379c30e82c6841b157450180ed09ce28142ec841711d2245c067820d083226fa106c55d140603b42738a050bb2105c4748917083210a421384570aba280c07684e7140a176420b88e711ea1fac4e587890f62279c1fa899683ab07544ff8a050aba280c07684e70bb2105c474891703aa159c50180930aba109421483510b261d2c6f3909d041a270a20cc74f213a08361ca89e683ab15dc2738a03035e128c73785ff183506be27380ed019e10a4278910481db024c4fc84bb019e280c0d7845901da08340ea8419093e) (ReplayFast.packedGroup 6 0x11cc23f8213020e23042f188e515c61c545528e9b1bd2168444445e39182172c11b821f04be10bc29e822f10ee1234109847f08e623649f585e31b8237146d788df1b91230610f825f085e14f443b847f08e623646ff88c11c0123962e58237043e097c217853d045e21dc246821308fe11cc46c85e3042a06247238e491bbe393446fc1eb27a521de10a821f04be10bc29e93eb10ee227e72e889f1c1921de10f825f085e1f442e587bd11b208bc11e853d042a4fac0dc8615046e185c571821310ee10bc10f825f0a7a08bc11e821527d606e459b48d9843e097c217852f1d85235e3de88809193015c15b92110b1e022a460c5a1085e08bc246847f0482185430b861b021634ea43bc42f08ea12042f186150c2e186c74b8eb91d4e168424f8d3b1aea031c2ee93d28f93226445f8d84885f3a1421782970c7221da217d3eb117a097c43b87c90a2a375c460802f1c2e10bc446884905020dc491c48c1808a341245ec2151cb921de9f58e8504be172c2a488471c1a085472e8b4710ee0454721489f8312375a43bc25f0a2a375c0c4881a908f211c01a802f1b65211e6fd802d1b79206e73f813e8f93178c74b4465831a2faa10fc215047a097c117937b042a090411e86150c3208bc11b887710fe327410f889f042a1f5c11e838b057a246210fc465113e09043ed830d045e08543eb823d0716097c30a8619046e070443b887f193a22c438a87c9043e17523e4c2410c2a185c571893f1471119610a823d045e1f240e0889f04821f6c18687d70716206c12f85cb0c2a186411b87810d5221fc3278c9d08ca2144423848102091f2610a87d7057a1e040ac44658c2a186c7558acf16fa119419687c8915f031c428489f8562206c10a87d70f0248422eac241047a08bc11b85d490ef08543eb87809037097c2e586490cca211a38ac5cb0fa23aca2bec67d0d59087e0b08880842b085410f82ad238d087e10f825f0b960da42a544558c3e2aaa216c1eb1a85107699b8466843f085412f85cb0c2a186430b821f0566333402b81b71af6166c5a285490a26193c1d48292843f15f412f85cb0fb61f4430a861b043e14f420e8481091a1cb43de8881018e21da20ec5cb045e08dc10985cb0fa2107210fce851bae15f4276825f0b9604c42a48b47043e390a20ecb431101087e2718edb042a09dc229825f0a2a197c216888d0fee37c49c1802f009e223c3fd841d17660e3c30b861b04da04543fa8091043e3a9c6118abf1dc1087e13b84531766185430b8455093e355410f82a9103515f610a825f0b96186430b877b0e2a0ad433e857d24222e9c33285490a260074602407180e22b0c09d488983d62b6a442c0351a4d200e01a88029103185430b82ef1ab617442e78baa90f703c42f04871861a0c6a38ac6150c321dec2cd457d8c2a18643bd93a6842b097c28a8215052e0aec15c8edb1c2e034c276857d1bae013438a8e851bea197c07793d08e2b085415d84ed0572385c069857d1bae013412f8edb052e145443884870e2a03ac770865d27a23a1238ac21505761f6c15c8871090e1cbc38a48718fb61ccc120822f021a185430d88768afb090430a822f0c3615f4438887b0902452a43dc2410c2a08bc30d810d154a3722438c2410c2a08bc30d88710902043443bcaa51d7121c62e582410c2a08bc11b861b042604142708aa51bd207ac0778a4e9077296c52985cf14a908561b2887106ba08dc2e5822f01a6085427687d1046e0f7c73687d10b961f040f6883b175521c612f85cb06d221c43bd88050a9521c61b4880504be172c30c86170a922e9c28980172361215e7428ee1150a3a9a2eacc9d1b96062470145d38826399a12fc7d10b96097c2ea87bc84bf097c2e988712459174e30a8617032a215c2e685d31781215e30b8615032a2ef42ec8bba8bab097c30a861710ae21dc2ea887b032a176c3768da090f7185c5d145d58b9a174c2ea8bc10dda2efa43bc8570c2a185c43b85d50bb6355243bc85710ee097c30a887b097a2e9243dc6150c2e186c5d785cd175921de43d8ec31d0e383475c852910ed21ee28e8eb910ef11fc742485784be21c491686ed0c2a215c6398d8f065a348a438c25f0c2a185c4388bb5176d21c630a86170bba175c6c348578c2e222c5d0825f84be215c11e86150c3208bc3eb85950b260ed40dc93eb0efd097e438836504bd21ce30c8617022214347104871845e215c11e86150c321f5c0de878110db2114766485786d6097a38ac6150c36138212fc61710ae097c38a885d18f2173c638485d8bb217346414715846e172c42b825f26c6185c38a85d90b9a217c1958d2c8e2b08dc2e5885704be39b49b187150b9e2aec1958d248e2b185c6c683f51a41097e38a82370b9608bc10b86150c2e21c4436825f1cc612042378e5f10ba3982436c6150c32185c63d8c7f09ca31ca12fc85710e221b43e8861507ea0fbc43985a10ba63a9c68091a704bd21ce30a86171a5521c62e5822f046e08547438ec28e2b172c1178237042a3a1c7618857046e172c9b187150c2a351c38a886d0c2a185c30d85d31a7521b630a86190c2e36746d184e51b251c5630d87150b9a173c6b684bf15751c5630b861b10be12fc38a485f9572176456348578b96215a42ec5a10a3a361a42bc7d10f81215600d8088908f152c74485409087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344a217c0d30172019419987ef16424aac66941e78fae1df406980b91d5602343ed824107521754186831d0e563a2a069c3af085602e43ed82410c321f5c30b861b0aca165c217854f08ca3ae476180d30bc619a43c082bf03ce4c945a284eb0a26175432786530c920c34356846717b61c3c395885683cf11942b28597085e153c75c8ec30bc6079c334c3af085604ec76980d3265e02e42b2823d0c2a1864117861723b621fc0de82bf02b22e9c395851302222fac3308ee08bc704ec7698ec3265e3832232cedb0b2e10bc2a783af085613b474e924f112e20ac2f18df5075e10ac2768e9d006a3b6c32f8ec3168e390c08a8465028239740f483651cd9178e0e48eb88b2f02e49d58e9688874fac05c442f8c3218542cb887f0b2e110c05c822f047a15942f181bd057e1f6c120861909d62ffc20b8d0f063210ba2f1c6150c32056c2b44443830a3b6c27683af0cbe2ecc2158e9d249e2fac221888c8bab02e43eb84170ef9174e1fb8cf08b2f15940f3856501721f6c12087d70f021df415f83a9082e3ae404684dd061a0c720f3c7d703cd0ebe09d8ed31d0a122474283af0fb61cc409d8ed31d0a165c24583af0cd1165e74283af1d7113ae30a861907520e9c43f44e58c9e1924356442f861a32a212fcce304f232aa0e4c13b090a3b4a09fc13b08f23b4a083c1c91639034e09d8ed31d3a3a147068519265e3b0a05cc0b91cba375c15280d3020e097c57540d381a604ec769813f0a7602e444f413f820e097c05c87d70f0210bc272813f0ba9139621787d701721e046eb810704be08f43eb8919054a0e24574835f0ba510be05c825f020e375c3eb87810c2a18641528aec827f08f43eb83631bed041e09f82b104821f6c18680b90fae097c2f180ed020e214209fc0d30a2a02e409d8ed31db613b409f93e90a7214b4217413f89da1f5c05c877f052e097c069851502763b4c11e8dd7031200b45938b0309ca39b41af83891c862c6408a8371027e114c411880b1b5513961f983f515c2181c5a8442f9bae3a1476181171b8d097e06980b904bd041e09d8ed3048208bc48540d3817208f430a8619045e10bc06981b90b2e21b2069c42f020e02e409d8ed3047a185430c822f0fae185c99780d306c60dac1c492130382211448c8ebb1c76399c1588e1106e2104c66b8cd509ca3362217c0b902763b4c3e886150c321f5c30b877f0f0210bc997804506c60dac3a4859502a6182c3df86e70df246c2217c7d7017235643c041079cba02e605c8297057613b41568e17020e3b6c32f803517663c346eb4107820e3a12135c8e109d1041e09d8ed3091202e415d82ad04821f6c186813b1da608bc397885108fa043205cc4eb0172041c217836906ca04ec769826b0a723a12275c0b902761b7c76940b98f063b6c276810701720d943e887bf09d6145409d8ed3085e14b432f803502763b4c6eb8ee11d8639b448f8117112e224441589050282121423c8eb91d4e1c5c8c486bb07f21b62275c42b06d204ec76986150c32185c30581e323520d7432488730a16482440140b9820e02e41b4836504d704ec76987d10c2a08bc11b86171b4902e66fa878309da3b6c0838515085e04ec769852d06ca00d46eb891f112e20ac40e8e6d03d20504007811701720bb475e41078f0613b476d836902763b4c1b292590912211c6fa810704d614546eb891f112e20ac40e8e6d03d205040078d4c84d70da43c184ed06ca496409d8ed30912041c20d8df5108e08bc11b82110cd6185c23b8edb0c2a182c9778275111a0d7472a801510e613ac9c0826b1086375a135c7f504d609b470d4107845e08dc108861b02763b4c23b8edb048237d472f8dbd1cea07a424181071cf203c45248a510546127c6bc442f8f061f5c3be823d045e0da40dd86150c3210ba3c1c87102763b4c3ed878324b2121439881588f0708bc1b4887106ba199c120810510ee39c41d3878290ef08f411787d703760ee465a838c8f071f6c120878290e308bc12091ab020a0ea43ed8783a45621c23b6c71905f11cb629c9394843f0a7410f471585521db21d7c13b08fa3b4a10fcdd9123d08565218a410ada291a09dc13b043e13b445e818d1d9a04ec0c286150c32166c10f82150fae1dfa12fc15b240104ee43b821f042a08f430a8619045e1f5c069813b037245fc10f82150c2a18643eb878310fe372a09dc8891d0a04ec12f81e30b961f446fa848d11ad097e09d821f0fb609046fa83af0902123412f872d061a22ba09dc21f09da034c2e5822f046e02bc0f582130276097e38a8eb88277172c11b821f01a608bc057821309da08543e8823d0c2a185c234847f0f7a2b8c0de8b39006207ac12f85151d4e3b8476186bb022e2acc09d882b11591c5630a861b174a220438a8b9e9113087c621821f1db6197c12f85150866225c415842b10ee08542e5823d0fae034c27688891c2e15244608b471b6e0e249174889843e13b40698edb0cbe097c28a8433112e20ac21582150b96185430c87d70efe15242a5859b168e48049d588c1111238d2460c25f0a2a4ea2444c88d10920a847218e9706e20a0243bc21f09da087c10a87d70efe04c4117823d00ca08540dc85e38c2a18642cd842f90fe3b3210fc21504be172c120823d0c2a08bc11b86170c36087c217853d27d606e446c8877091a) (ReplayFast.packedGroup 6 0x3c747fe907911e642224a0cfbd1e3a062c84a493f95220fbc551431586560c5464983ef19490f86186871304564caa135c3e10f3a09aa49ecf2905d63b9a49dc041228d24964928f7e91b323643df49379eb60bac802493581420f3c1684931813e032a497c329125b0c343898233061223fc6a2834d1ca924ae9ff931492530f6c48fc91f065a1542493c20d2581249607980ef1e4523fe33593e087031a141c0484b90961cba30dc61b11fe189a403c80706560c5465283f916e923d64908626900f23d440348d591aa0ba41738f769247197c0fc42dd91be1bc216dc2dd05b60b9c7b14921a70223fe0eb890a91fb06440c48fe2870709dc0e183af0706175427448d59ede0bac83940b9817206247a742dd9ede0b7480f433d90da0cb446a42c79e2241c48318fb70cbe0b1c9e84009a0d23c44838907320ce41940048b9480e723f447f880f10ce01cc19e8b8307262a1a48fc91f062e248248fc91f1731248664983ed16e9235646a83170736324248fc3f907da34dc8f18cf69237075c0884917a3a207c2485c2cd04d709c41354325864a3852483c01d0de923663e6877e87e70fcc46c8b8e87e70fd41f98baa9207036c4818018913b22741fa83f31771240e3809265039a08f469848f98456073a47ac3f51a1123ce07a829b04fd239606d88e4913b34941fc8b92900f29341fc8aa2864f127c19343298faa1dfc0f843278ce2228c44e8807116e38bc1938329099123c602c8ccf1bc10c961928327152523be686832b154d23b66a4832d1a19239e28a859d1b0523966ab89a10619237e337821a902303d431bc2f304ff0134017806f10122044424889704fe18dc48748d987f234623c1c65f1c890bbe177878319620c4c68c48a9809a19cc45448c98e4a23220d9c1a30366044246bcc9916120e8465748d599460c5c69a48c98d3a198c11e84e891831a4c08848bd89ba523461348bb89ba1bac372865509e922be21e8800913f0c34428488995162abc1ca8a92910329b4534839514f921ee0ee85c490ef007428948738d3a20d2422c84514dd21c621e85c08d331f5439844ab871e12ac34c486d928e25644e04857819e0e2c33c86a8908b211462c48478fa6171a422c4bf18c1046e08d88f280a3201c0288b2a90874e5c42694c90c9a1b3c2cb859b26da1aa241ec395164120b63ec8780904702ec20148218062389405b4803a4fa2f7433c86ae8b7f16fc400c6cd08cd16f62de84b68233440c8289039216a046487a47ff82b60db23f7c83d04351f7e04b81eb00624e8a3edc43d0b8d1f5e8b2831a83ab10340ea813a8f93045c0f580310f9220840a045f1806217c40da47d198ca31742b68c608f0717742e78ba28eef076c3a2c1d7004d1cfe20687d30f7a100a36fc22b253d1b66207817502211afe3539248828b10440bb825b028a45240dc80810d251aae0a3815708ad1a5613080db022119a61d38a8e8c370b2c0ed92b722a5017e02f805b02211866017887a84bf1044207825f0385185e7f58fdf0a3a3f3a30ac6ff09a2453425a8c248c1b029c0884289874a0a222f1c10104850006000882c8bab00046d345b9800216e22d9c0011b6916a60008dd48b4f000445d4597800245720d2c00103490d6600083588acf000446a454f8002330a286c001192d0516000814489db00042d444eb80021cfa232c00119a1116e000925a88a7000435541a78002069a221c001259910be00093f2875f00043a2433380024c7a121c0010b65049e0008126848300042d3423d80024b0a11bc001233d08be0008776843700042b341e7800245d20e4c001043504fe000915e823b000408e413b80021f7a088c0010485034e12e860c81733d6c1578ee6805318f422d40018002110c27640018886000409f813b1da611dc2288029075e00d476d92ef1122241432f8ee11bea1ffc38b882680033a9c01483af006a3b6c977888f116a225c415888d0fee2ecc06980b90e420a742298e17142a127c22084c9000203ac0c28cde81a70ebc01a80d308864bbc76d40d38886223c3fd8029075e3b6c5d9865f0d7d01461cd82808053034c02881111d72185430c81c90052166c72e822f03ce37d2117c0b902763b4c3ed86150c36020c15e8ed509c1079e1d78033045e185430c859b0b26145409d8ed30a5a06140f38edb0cbe1fe45f58d271c4207a41af8e6483cf02e430a86190b2600ec11e87d70cce079a117c0b90c2a18642cd81ad0b2600ec11e87d709da37e433382bd03cf23240f34029845e08f40148131037a07246f582370482327405c813b1da61f5c01d833313d622c41758e1c866702e411e87d71d1a079a014c1c91bd608dc120823d045e327405c87d70052199c15e921103cf0e2c1cc411180a2034c05c8d8b1d9901460f383b503ce06141d780b902763b4c3eb8781035a014470687f90cc23ae42418ee080a302e40f387d70f0206b42c7877f0c36186411e86171d862d1c286850b0712044401087370ca6105c2338e0d0c36186405c8e7d075e106c01a8e971d7239747218e171d4e0724136837100a237d41a180971001079e3eb81e70efe0ccc05c823d0fae39748f7933d07150cce15e80b883cf02e43eb83330efa0afc0f34333871e1da41d786150c3216543bd85151db613b45d9865f006a10cc44787fb0d2a1a3c1d4842f0666)) (q (ReplayFast.packedGroup 6 0x2476366813a91ab00241f2945111ca235448e82530dae0cb44fa491f859a13a248ed44b28a1150e24285428fd71fa43f58d5c922b2394a28940f11eb23d467284251a2923d6196874319a5109ea28940f11ca15e406d841100120f94476859d11ea088c2138bd9024e2e7c080910691eb2394a28940f01b6104400483e511da1674111947f024e235408083fd25ed23ce6a283088c971b1c27440fd9a7a1f3c3ea807900fe036c20893ff01fa13c432581270e912396689832d1ab923566b2832d1a31222e06d84110dde508c00c8bf50b35060e0108182910711fc084484f88221b1c18082dc901f0f4c05393808f23104437386ef0f0713ac27447438f22516a384c7b902751c163bc813a87534d344264007807609d40038713061a007490c42efa4220ea4915407395622aac99a8aa88013002403982e9917a0c92139c2a90f0501cea0b80098e0a2fc41778073134a002415d88d50e0a09cc35381f105624fac13791650e2608ac05280e302f20de430a40738e0a2fc41748705001209cc35381f105760ac49f5826f05e2459449d87130456196436f817900e6073c30a848b1fea41a478888f320c50ba61748705001209cc35381f105760bbc15893eb04de2fc4178916512761c4c1158239151e05e40e780730c2a250a382c27300121a9c0f882ef1cf5186e11582390d5606e22bdc55d0f7d09ce139942e86b31c142d7895305ad09ce1398fec84ff0d641b6427381d60bbc00482bb05624fac345826f04e20a5c17892fd1a7a23ac06d87d50de61f3c0f887090e0a16bc05d87810aca15ec1e391791f222354084888b251e508c25d855904e624f449b87431c5e213c4078b85009a09fc679861b1e9e12ac9ca4743a1560bac7be461ba14a0bac7bd427385d2273c13988828af7036c30d890b069e08c43a4801f0aaa111a177c00905620bbc2bd87250d3a2fc4137912b22ca1c4c05289208af750bc177c2ef00120ac49f5827102121cac18a83559a7a3fb218ac0bb29a10bbe00482ef0e860ac4392869d11ea2fc2177c00927d624543958807039a1c9435382b111ca0c5415d826f017e21cc23d848f018e1bb41aa84eb075e4db42e1836d0af6189c0a382ee8af707342e180d9248e0bbe2bd82ee922b002415888e51fd9201e116823f0219178e37880bb05b90c5600482b10bc61d0c392869d11ea21cc376880712a60c5247ac26f27fe44ac49087128e870024158826f04e22144496893b29a218240fa45e38bc6031c37683f28bc7121c00482b111ca4c5c9f5826f10de07342f1801b003a03643a1810d04d6097448f45e380124fac0e682b111ca4c5c05f80c70bc5239e29c849691af2e641f68cf6918f41d4867876b218d0c4e12d821081630c4c5bd400980122fc40048fed09ba02c2177c2ef20dd15ee46b83130af5222e80593c9128a37b2341c6830b350cf619e8b0e816300240584315862a24fc18983e71501178e313891f069a24a2058cfed06b607c43994009801202c448b872e8173112c224864d0aaa02e2004c009122e0b1e69e942e81730b5c1a6812e80e701cc49d40098162245c39780b100120abc4d282ff01724f24a1740b98162002416389a505fe0a1c142861b1ed2178ca1782af127a0ab446a827704e20424947942308fa1f1405c90d105d63e147c087190ed3064459940b9a72a14bc29e887121a20bac7c180b915c5178ea1780b100120abc1638297021236ec075893d21a20bac7bd89151ef90b6e5929394858f02c490580098162245c397800880e712140e74009922e0f84a17826f050a0a5c138891701620ab4157828705064fbc31382db05fe186c0638f6905fe4fbc20882f1011e01cc240800880e7023c0758f690012136c08084d3090a178c1bc8127199e21c486882c70a9221b43b488ed1cd61c6434b8b4900e63c92436c86d065a15ea163c2c720ca013c788400981d645344d49247199e34545998ce50726002216dc91705b60f86934942e85b70bfc14382850c36303443040b1922e09bc05892fd061a0c243898d3d046608ac11c80a501c6351447a834d07be1f34344844905b60ae404383298d5624740de42db81624bf448b830d01c60c2405288f5046635141378713069a0f7c3e6868908920ca43998e5509b211fc241879f0472251c1f082c106d20ecc1d8812f16aa13ec0b383f311ce430c6a3888b174102c6194894704de09c415682af05060a1446380b1246a08ac06f837905b61854491c6e50841185651d832b0af74f5459040b186520ab413889170d8e10842bd80b089570d8c54b44218cde1dfa058c271050e0bfc00c8737050a23d405380210c363da419488c7055a0a0c4a389170822252c399835909d60db425d86c7055a0abc30a848309b2333c058816102a616740b390c6816309bc14b8f89084206142558889065602c45c744aba0e23c4483180ef1245108613381650b4e14542a68421147602c42554421a0e2419c8378f1120ca41ac2d0842092970084173835906da21840b081531cde16740b38f9c918f0abc4a38be48653245c137892d055a0ca44638949a4d24ba2463c287128e23fca1782710aba0abc4638108928f09bc48b894911ca0c343898947127525269f7826f050e0a1447a862724d2454c06589478456123c0e74945829617a21f0c91707c2052c38949438916) (ReplayFast.packedGroup 6 0x1bf408484db11d901d603993eb00e902c63b2828880eb23bc2b2880f018a02fc28b807300120d543bd85850d4a160443587e3090a134c39f807511fa208c8bb81c5015e01cc00483e505620dac5f485e7161e02c418b943b049a07dc8f047e391de0d542c080c500e61a9443585850012201c0e688fd10461f3c05f82b106be02ec1f194c925fa16bc3f18ae691fb1a943ba869f0436165c201879d8f321e7437c435583e2203c03982b106a923be47788f58eb200241b2878091df203c47684db10d23fb2476c1f1101e00241f2940f11ca51447f68d3d050609dc47a45618cf615820e4c40d027605160e48144917720d42808bf49117053c013480f89ba01cc35381f1056234f400487e506be4fac0e68731018e4c5c43986ed08061fbe3cc83e28fcb1bf45f247e186be0dac313875596aa04ba37ed3eb00e503b628d891a80e71fbc03987e101da203a196c6fd0b2903b63f087e50572249c076875511750c5e54f832d062e327a16fd02105be4252444c0bf0c4d1e7e3cf8bf690db0d7c1f181db03ae189a42fc6ef0dce1d8a0c1c01b0305143e275850e88c311848a6407380e62fc23f2c07317e21f845f280c70fc9213e116823f0209203e0f88e9e8fdf01cc5ed47e5801201cc3f084dd0e6a04240e693170dda1354162840288330dac05f84188fc301cc7f640b18fc202c45cc47e1865a0c5c5ba421d8e9e0872174cf7305d6425203ac10101f20442039c07505d2499403983248dc71b8c37487b90f2f1d8c09d479380b60a4a05cc01b01711e2607f88e3006e116a174c07300ea0ba43c4873487a7098406d841107a624a408880c500fa221a3c8c701082219bc09d42e9801201cc56e801527020ff417488fe8f130c9426e941680eb505c039c07500e649221f0c5290c2d01ce03a86ed00120d7c03a8073246a0f84895805b01be08e411984030cb2189c097807300ea44ac143870108221d4e275883487c301d41f092488c370ec430d43e180ea01cc8958287246a016c06f8233001219ac1af83e10c4d140636181458f3213a2039c0751a5e01ca05cc013120d021e5fa876109d101ce0048145055e01d4380803b0e2600848b28239045600745f4923125fa1e4415c836b06be04bc04381bd017201cc92444ff9526222495f8aaa85ff00241f288ef05fe0cac6898d191a2e34443c4879685ff222417f407380121b546a28cb707f6140441a86890aae1ccc2c984bb09fe00241f28073174a2e3c5d19431175501ce00483e5004601cc1958d191a2e34443f087e4810f051415780750e0200ec389801d2462021a0a2c0751a5e01d40a292488b9b33843a98d2885ff2aac2e68a92828b01d43808009196e1e4417f866b06d60d9436f82c1050e00640df880f0f221c04208925708fe120c27581452859140628385010b251e463808411258219ac363866f02760f5466082ad01d90bfe03a92490cd600241b580750e0210441b282c1050e0bfc00c87930fde11fc24184d909d615242ce87908fdf495c03a479380ea1c0474f4791844623ba2e6d19b10be17342e78aba84a7094c51e47838bb246fa37dc4eb0a9101d603a891712910f8694383e30f3a13a20c6c8fd1df2063479f4201a3b23b8c0c68eea83ef185c29a81890df501d61f0841100120dac1af827104de245c1b2807507fa10047b481f7055e2fa4389830d1a7a0f1c4958021045608e4665812f010e06f49a392d3040107de0fb942e840304ec27582008c1714847cc42cf824e143a0fbc00906ca0b0417f891704de0dac0fb928f27de10620fbc00906ca0b0403a891707c20b3c0fb45098c061262167c271050e10443f742c7858e0bac4a042c7a3b23b920fbc07504e200241b282c1050e157417f828504ee20e448b841107ca04ec0fb84eb09d20b3c313812704ca38143c2891483ef4e5403a827100120d9416082870aba245c20881f702760bfc142835f06d60b1c08282651c0a23b2163d3ef0c4e12140e6886f025d08062ab87930a1507de03a827100120d9416082870aba0f843de4075922e01d415782c680eb00241b2891705820a1c14282ff03ee01d4a17414585fe0a141b2835f06d605140bb8403025e0b2c313407584e20d7c1b580752016041444393c904ca100c16682cb09d2189c09785010a12182a03ac27106be0dac9f7820f0402189c2018485059a21bc43484e9025e140403a41f7a85e00241b282c105fe0a141438271122e0d7c1b5841103ee402c44393c908060b34165842789d2189c275812e83ef00241b282c105fe0a14143883904e2245c137835f06d60f8420893ef0c4e10640fb87850402109c3c181270a0214bc080920509211e0e2a4812f0a0b12044374427801208041b2878505fe0d7c1b59395084e244c2ca44278822145c088812f02021554282849126324602100c3d3040107de17f800906be0dac20884270f060994434812703ed1e0e3c1854916aa152a213c00906d64e549de842684030804201442790da109a03ac459041e11e4305840300ea247a3c1c4110902031c0e6886f080604bc166878287c3245c1f0942f125e09bc3358917125a002447f87b9050e0ff469887910f76213c1b2836b2542220c445854911db088c476492f80760abc15c892e8ec71d8c3af84e89253104416583d30a36044210aca990429248621e81dd0b8d))) (q (q (ReplayFast.packedGroup 6 0x42226fc40f04ca4dac26f8b770eca45f42bf8de70cfa495425687470d4610f42bb813a908f47a496592888fdb31944178c2a873b13741ce4777869615da39fc10301f6044232ac73f071a137432a473f8d4e22f232ac20d0e65021e043813a887f09dc0e18057039a017a1c6c38d10f200241d88bcc82671374099438d871a0aec45e440b8caa2bfa1d5c84715f10e361d584dd0719071e2058169038e1fb43a7878b087d0e3639a838d02120e3c00488bd0766208c063848f26da1322370c8230991195657c8b0528d62b52264cb6318ce3184a358c46871b0ae445e429195f630ac9558c6084371b84130805f0d2a0a42061c40f0dca20d43b183af071902f605e80c3004d015634d86a10eb6103c004872b0e4a175402a810910de123423d848f018e4db410d86550e7e0ebc27584c9071a0e3c3bd87710a8222a43bb40558eb6103c2ea87250e561a6c35093250caa19441d7938100aa4994148949b152922a62b2930b0fc504ce376813290f30a5c45e468180121f8217fc68124ca1c048c98b8b24ae44ec32882fe873b002404c873287230e741c88af486ef316c1bb8c6090d30fc461b485d98b631842b98c6490af2dc41fb8c8e901f203c63b4847960a0fac57b484396d20fdc63e47ed8fda1f9c647483d98ce0fdc5b14823801215949b587e0901f31545818b711c9e323a3f2c1d70be51f8e57d94a918c10e8e43c8c55072230ca045c40d01150e7e1cf8c55073a2c0a1cfc39f07462be22f1c6930bc51f865af8c648f932f2c5728393178d1e7e62392bf18c11dde6338afb188e2d8c7278c5a8ec34cfc42e8c788eab237c910473f8cc61cac918867d120503b601b949b01da009a2e1cc07180217745ab408b81161ddc0d941dd83ba170a37ec235108d1bce28f87c8815b08c405685528daf1a4c2d346578ec21a22328c66f03a9185608e81270a8d0f8e201834707c5179e15188a88bc71ddc20145cd91ce21aa2c2c579278d14b603181dc888f47a422380130b0221aa286c51b004e04740de45078d9e0b4a264c40f09d21d8c1d79458807b127c6f7803d099113ee9b2877e83031d940c0838b06ba3472277c447089219149e144658b064d9a22cc35f06ca0e22213c4e70a8d106613080fd242d0f4666282d2864b0c9459a883d16290c969ea83930742339a126c3b104de0de20c6c5e9279105e61fe9380801300240c6407382fe08e48a6401f8ec64a2a004c00906d6007c19280730d3a093420881790e4a198c00482b111e62fa48b2912b059a0b2c1e8823901c6109a1dfc6ed08050d562cd83c507090cf611c915b06190216053808485ff0b5c660867d198905e60bc801f06490b1e2979394838b104418683090b2e037c665417982f2063600f92e882f301cc9f5824d253a01cc15d81c502f2093403986a703e21b7c158830c82f301cc3538179049a0024158916517d208e406f80e30fc105e60048073049a05e41b582fe82f301cc15d817900120b1c1b5818c864f160c37d876685ff06fc15a9165045608e46f142c7803e2c841958a3e82f3002400f80730d4e07c412693ef1ae60bc434e836505620104023916525fa2fa4389912b06be0fec200820f0472186c1df817908b23da409792750eaa0b1c240939509f621fc30a8ff920fe41f41939082858f007c0f893ef0012011c6b98d6902ce0bfa0c6c18d058d098e13188d0865b1b4c2744317802647a2175c22d047606e2126cbf1003f093400f9416849b09343f242e9814e0b5a16fc6df25190ade5868abd19910a2614d9012849b007c8d5807284371a6c0ea821b080508062f49246838b0dac004418d84020bac0c64075818a02fc328401f803e203c03a81c5251d055e33e846481fb055c1bc4075803e00241b280410831007e039880f003e198c03a82b705120c5469e407580ea01cc00f8663101e0024427828917161bc43dc842f0bc6143203ac073003e198c40780090512104406d8b8b0de21ee4217801900ea0adc07e4075803e00240398663101e0a245c586f108221ee421785e3101e007c03980090cc61aa460484870f72201c286401f80e64fac126801f00ea01cc004810909a6136c14480db27921a941b282b11a7a23ac3ea87cf0b5e208c16583d10f021d242ca852f09fa14b495c424d80e64fac0f8801f00ea203c03980090212221c26d859b10fe0d9433382b105d2215c69e833c803f01cc9f5824d0aca02fc06380c500ea203c039868b00120f941b2866705620d7c1b582df0eea3d5418b80db1a7a51d437987cf0b5e02ec3a484e3003e12ec24284db08de49b42ac945111ca235495f8d1528ce2f8436b88e9119a173200fc0db02a221bc434801f06590c5e06383170902040407c848509a6136c421873f0b2a23f42a4882313e2179c3cf8512862f201c0e688fd0f9e532c41142df849a01d416ac59b296a1662126c24d00e600241b282b1051234f4162c7d50f010a264078fec849b07c403a880f00e600241b28667056234f405f80c500e6224c35482d50cf2195c19e82df10fe10540fbc4db09dd01d603993eb00ea031c407825d020a071606d8fec80eb01cc9f5800900e6203c0fb81c500ea213c47e88230f9e0424269900b110e1d64352869f0562093447582cb0b5e0f4428387490aaa25b4313424d8f9e002438686cb058907de47a81c580ea) (ReplayFast.packedGroup 6 0x4f5c536452da71e2bea13fcb6307e230e20e2c1e5038a033c11c91650d4e247a0e2c1e5038a1a9c208891e838b079402a852d0e521a9c10d827f038a0c6a13fc1e50a5a1ca4353821b0eea075413f452d83ca14b439286a700aa241c3ba81d5127323cc18d452d83ca01543539193063509fe8d88639002e09fa166c5810df64c120f2c2cd0012079224dcf3105c90b36296849b0e560b3448bc903105f0154172c00914dd0b3624d80090e4a015453782cd2256306418f8c46859b198c98b8d3125fa0b3442282e523551a0677e82c100aa240c0048a5c8937126c296c2c11dfa0e6227bc231046614b224dc681093612ec27b874d87ca1616004879e89ef24e400484f7093612ec340870f0b0a166c5bb82e48cab28dc53e8a79105e29a22c2c0091e3242547b9906d01de19541cb846b212113de24d893900aa1c3c10d859d0b36331c03485151e263c747728bcd00660c6c30b8e7309a2330406f891709ee119a24dc9390d160154481800914fa28dc53c849b0b9616143a6874f14ea2ddc5344939a3561a042c390970b362ddc00484bb05c9195e32b8834926f461421840ad870e0e143b182390d8a02b2497c9190dca222a496ca6d14fa0e8451b492b875e0db2166c2cd0f2e1d8c1ec8386925324e420149278cc2287c8de46818aca086c16086a70d010f9e1f38b2907de2c6a48fc0550635158626c94648abf1584274811f0abd0d060ad8340922f3fdc14d8f1491971c043894803a422200a1a0c66526fd017602e84c48437244c48b8785122e015410d88cb0c4a1cac31a822b0682454c18d491d808a2b7248bc21b122e246e04c8cb6922f086c02a88cb0cc61cac9088635122b08ac30b48cb9196244e0048f0887470e8c4f948cb84361c3626c858781321cc22bbd205047a3da225cc44d02a241521cfc67b0971086e10d839980122f3210dc21b0e1a1e121a0c6c70b0d086e2bb839f037e472c3868363008a2b7413a86450682086c1cc928b26ca0cd21ccc39f037e056c00483a310ba425a1a0c70d073e06fc8e5834106c6054c0ad836b1dee21741cc88cb07e63954430470d873e18e40df468d827610bc386439f873e244c3c2439f80122f3448a8907122600241cf868d2125245648980090f0a1f82489c9071226199c356867d11cd244e19a8907920e002402a80691e81241e00487e30fc21d643c04903a3a62cb21a0c341120e240c780490785420a7c79e490385560a7c80a43f58cfa342a1f3c3f507ce2c7a445c763070d1fb6332857c87af08cc18741e187ae0782006c7ed112e00349e6416382c6222a400c5d715811d1606d8c2487bb0f741ef82cb0e8916de24d84950b6e200242bc65310ad23f60f68f5691eb180c24d48ef87ee109a25fc4bf11de2b342608d7c91df12f42618ab68adf04942b748ed98960fdc5b348e780aa0c7404c8d3c91af1f643be44bf95a236a425f8d80825300d49264125824a04a22a8c55111ae231230bc7d706690f8690683e10c2d1a365e68c650d1a318a472c05711d522f645e90e28d931b2448e48d5813249a418e46cd8d921b3438248d1813216a2096c12102592336207875b0ba922f67f78529224517262e487e28f2f103c3cb48a9a16e3e4c0f48fd48f933e6c0f48fe087230e443e443978f5a07bc6084391872230a41cb8af8800f001c18e4879a8463182414c7cd0ef91bd601d8099168a4c9441486f50639217e3ea87cf0e92183a28ec51d22250c6618c8bfc90af1924378483d907a311a42acbb114ae12fc5df430b8b5e0c3202bd37900ae4ddc06d830a908f134c1bd484390be20e605d870890530154046481f8d4e249a3ccc3a510710c5602a83148f1b14a440f46e98012347a34ac009270d0cfe004833e8677002419d433980120ce22bbc5770dd113263cc84c88cd3104434a44a982ea19a20bdc17b095108963c682248bc300bc2f045678822159a204c1d719410b9e1738d6e82df10240b746c184b631ba229c6c108a5026600480989047215c62a481b908631321abc35707bd203e1cf898e8fdb00d440d4319994e0c646864765802a21522a9c55307110f8628f83e121b91d5e79282a92191195632a91912129157e275855e8e8f1594541412982520442374c1c3053636e22e1c5c3180233c45f746e1836a4b1c8c34655a0ee3dcc84a907f0cc200cc36d92c70369161e38387808aef0a640e144df96ae301c1fb8bee85f3013433982f889bb051c0de44c9869e0f72213c24b084d12ce1798756884f1f9c259425f84be30021cec4eb10e10cb62bb832c871b13144b64279995e09e467342ff884e152a17ec5170aaa018a07ecc65188e0e54615405589ba0e3445e80550106098492380d701b203f436f42d5a48e21bc21f80d7083104ce37485870aba2fd202ac13310f2002416a8b4f24622e7402a82fd05062d6217ec00905aa2d3c02a8b9d11621b8202ac4dd05aa48c4380919319da1ccc02a82fe85cb2bec3f68c6085ab0e340048655073a137441184c926d6099473794b505aa45a442384df1162203c1728af918ae2d8462582fd18510b9600484c9296a1954411838d1cde0e749b582d509ba09948b4884709be22c4407868b0e8e0b9441480650212026456442e5986a2d741728c2c8e8f2c1457a821d15a9132632a800903ca1954411839d0012132426e80c727d6)) (q (ReplayFast.packedGroup 6 0x1f946cf41f783ee1ef45d583ef170d07de13f8c66815307dc054419b870a0e24342925481530b7c04180a9037209840cd840f02ea1b64334873f236e035c59888f5092a16dc3d983e283370b7c0548057037210d420680fb07a6120c0cd882d034e152a0cdc435081a0f4c24182df01520f9402b81b908da14240cd854a8a13015425d8261037a1cfc09880090dfa041a206c05704c22d2a1e9c2df010601f405481b904c20154206873f063a159c28d83d301561424201443585be020c05480550346251a206c40d08690b7e02b815b05bd07de2c681f68153402c03e808315ba015c805823104c2056c0de81b90b064fec26980a900fa01dc2f140a98c0602a202bc9490342015c33485bb810606ae02a831c80af25240d581b9036e151c09585f3014e020c02a83a7000f015c003450588220c7220ec1db10a9041e5b18c6518c2317c3f581068153152424c812b015216ec20e44358fa624a20dcc1b9010601f421a827483c3103c36c812503c106e64a6826111da14140dc494d84c223b444381b9838214f40dc48ed82b623b20f0c0a703c1132626484e8929701548d1831c91db0ec402a88ed036e252c2408353248d252e47681b712930ec402a8353251923b613088ed24fe501408249478cd20c72476c083238d215647387e581064ddc8fc80570cd219341744253a68223b20edc1db0fc907660ec8252849f07644a3824f1539038611c812f01c103960728aca8eaf21543ab494783b2094c591494595362a742e78aa28f1f1e3c63f416f82de292a4a1cf951fb207a485d403380663b8a2f2c5e505520a747814941a2d629e22d5c0090b55095e373808684a7095c1294625804e1894065492f94fe29b453c811314d524560048a728f2748d43c9830882df29a453b8a7914ea05bc53e490b9e4607a4774486597962f1c5a98bd7043a2f52355c6ab07151d563ea91528da33ce40778f9688672194219421f8cbe087a365c13b0d1210f22bcc9390af11aae1c1801e8ca308ac11c86ab03791896349812e85f30a6c17c45bf8d42194210fc02f043d0b6636882d886071b2c18143d9874a0f62223c0a90b7d0e6e312875481db103407642258736089217ec01305f90be638c82f886b319ec223431186b20c42135c90b04d5087e339821e84e700bc13941958ec206545b648fd869e0f72476cc8918fe175c5b6489d896a1302391cc570e4632320ffc1ff07f2231a213cc7916ce31c4625889d0bae109a44ec89d11d913066cb947314f2130463548559dea0aa449788fd1f09130e0fa94d083ff215448a84c303fd24fe49d81ef03da3d320ffc85503fe245249ec30d11e608cc8f848a9840a21420afcc0910ae00620a6c15f029a009a012c025115124ee7db906f03d63dba49cc0f501e63bb23eecb6116de0cdc525464f813223cc42845358d8e2dac95843038606309228fc4570b5e454a28ec51d1e890a2e3b1828a847f08fc3ee914c873b193c37e839c804b14d401244619fb6441428f910c860f15ac18382330fdd112600b9434856f009c0708460842b0adc10a832313590ad615a857c82a3054407180e7089124de2b59287114117967a1829b202d15b63bd893689ef179427b85c4875b0ed41d642b7856e24e42b68b1092730adc55e8ad6926f0aec0ac453583da07bc7a94289851214d2497c1eb03de3f1a450c457060d1d5e3ab8ef50552228236bc15d0dad15e67c980ef1e6515b62b68579161524963908aac831b402c0c68dec8017002c2f04301850e0c0446f4005822200123d3cfad1f823f1c77987a71f4d247e2949158923308cc1158210897b4afc686418d829a057c0c64121861215ac18387d50f9e115c0908b3e840b115c8a940e58bba2b4a070c0e101c907fe25e8a50822308140ff81108a47148c865455d8aba1f02450cfe70a3307a47cf41af835e146228ec8a11e5906be0d7851d21bd148e8638523214d146688d90e10a3244521ebc4c907b616bc1eb40058026001248bc7cd0faa021a48ac85514aa13045d748958f9a1f543ec808687b30e9c37a42d981560f6416c483d926e1b6a3dec3ed07f233fa0fec1fd24051dde00b8021277e09d2305c60b1f191c3600d93808b87137c2e143e1890a0f8204fcc51190e0e546174045813e1c34022814711961a02386c09f0dbe4594340c0550c1919de49280f301ea3b9a306c00911290fce60b839518250e2e3b1927c868f30b463b839518950836052860c83cb005c75440cf8192030428d40c3833e13b4975409f819e027c061820d196d030e04f82c103ca030c06786eb09b224644978777068d0d2e8bd8f728187030c04f80cf09b21a02061c09f0582030a172c3f31079030e92c81e4813f027c0f2838b0d3a1a9c33186e5106a0c941a5888a813f07943958055013e240c172409f87161a740f28835019e39bc35386630e4a1cac3458055008e123c4d5809f0c6618b41228229045a159400480c3075e1fbc1e2cc2b10c231945448c46871707943868677019e079433187250e560d1e48c840f0dda1b9449787970ec60ebc1a387a1071617941e2470d8cc61c9402a86e50ca224e233bc1e50e56245c0f2872b019e015424789150c6516e633b87bc83cb1c3406741c58aae16e2067c1c5058200240f280550c2e08e406783911dfa2f32394c729146d241ea1f909e8e53) (q (ReplayFast.packedGroup 6 0x311c2128afa81a71ec422740bd800e01546158c6518c22bec3a18c62811731fc2eb8c8880eb0ab4041808b0cd60e941d9836506ba0c54243807501a6123469e81cd079e02bc02a847b06f6123c2a5856501aa145402a812b296a02f207cccdb18bd03562508c090fb502f605f8247001202f45c685510fd2044460b8c29186e312462780d5044902f600480bd219e1c846458c851c1e320205ed0b92142400410f8f2280eb020c045836506ba0ab43358315090e031c2468d3d039a0f3c98b848f00aa03ac0048075025602fc45e81370f4e154408887211f52305a045c083055a0a5c1b283a507660d7404581cd10de040407c8147021a27542218533025e02f2086c12b013200240e683cf126a01540758475017e0dec5ef848b02aa26a46c881ed021905561238c2118a630c46458c41191a071c636414781a614540e683cf126a0154004812b017e2f7c0aa88c50222051a0aac00900aa03ac4d4815505fe30846188c8b04f6109207cc08306ca0d7404581cd020224d407c4101855a036c69e94750f9e24ca07cc08b06ba0d9404182ad018e07341ed88eb00aa03ac0048075025602fc0ad81371b222312045c3b30106010415681710902040407c84850a961524093808a82e3020c1b2835d272a0ab40b88173018e0b920b9c4850f8905c607580750132056c69e884d01420b4449a865328760f820add00721a23cac81882f9219d04364ca815b021a40ea0adc72113d105564d487a703c20cfc01a88b3086502fe004815b16c1022e07c8007017e009c17e940280eb015403a4083800e042426d808306ca063400484bb20160ab41c7805507660d743f080991a7a04b4045414790d2315a095c009000e0154a29411180120c845ad83e9182903ee35d869481af21dc2274083a016020c1b28dec811700243588c46810704249ca84bb071e001c1d9836506ba020c26d81670b3a022a041d00b0212395426d808281170b946c180d68107042425d800910c2066a03ac0090132312c63a8d3d06423072003c007018e0984045805500ea020c1a9810a811701d413080fb000e17b436c808a80eb01d40aa40778bd2044203ac0c7000f015403a8077000e051c041815902e620b2003c07500ee235c0a380830256098403a80770c6a3b2400383050386103c208825f04f215cc18c407d82e2137203bc2610256051c03b81a501b601f403a81730a1a05d40d282610256051c03b80db00fa01d40b9850d01061e8c06d88e502163654165917882eb108c0d34173828e06841d381a501b619a40ed817502e506962dd814682eb1f94a3a4173828e020c130812b238206aa0a3c12b021205cc01f8147040105ce095807504c221bc0dd412b8256104402a817301060c720b9c12b0822015418e8261025608ec03a8836825704ac04184d7025603ec041807504c205cc0bb9149261610720b9c007272a04ac07d8175010601f403a800704c209d432482cf034a0984041807d02e614340d380a70161069603a8223000e06760048c5a825705d403a8261038204ac0ce419f8f0a04b446385231a9506760ba8075122105d61d8817503421cfc0d083a70839066e6308c4710ba4afa0bac4db129203e403a800704c2066c0ce811d007e13b41d68175074e121424387c500122174092419b80ea06944a4417586ce1ff2086d10b22120be480640d9869a102206bc4bd1a8d01d602a80750106244a058c05511a901d61308155016201d408680d701b20ed436f803f06f101d602a891302ea055405885890082066c0aa8041001205d41308055058209dc0e18075033e13b41bc828528a9066e1588075033e098405f84d3071a0de20bac3b50163015448980b100aa199c354867b02aa0ac40ba819f028e25b4444417582aa0ec403a415ba3162dba058c3b10582098416a84db07620b0413b81c302aa001c130859302ee13b4058843f083102c613081550762010416082770386001c2c9817709da1dbc2b28485090e0dac05887c5001204920aac94904c2041406c80d7110e1062076c0ed0bb617645b941259856311c6328b63043a319a07bc47b13424532030c061004d03b664485df16d902a69a4876118fd015e44a8562800f015c03b800702aa01f43e5405785be031c003c1b904c2015c003840f02ea13b4054807700fa020c07b80ff004e03b4092877702b606dc30a415b87121d540cd40a982b6001c130914e800f015c05480f7010601f403b8261000e0284076851b0fca4fd2003c0a900aa020c00343499166438c32e90e485ff078417f93d111ba198486642ff9dfe3c9c7838f290ce61db20f0c1e1214909fe8aa84c883c3428c7908fff05f24092054c15b00ae02a40d2c261025606ea096c86123e20b92095c0bf018a146a083c009020d02a602b815b00ea09841d8894b076201540ad858f0b06015c02082750c8a19243b3850500ae010413a864901f2160c0dc81a5090a15240958513013216f2045c083245e239a02bc08b0472015c06c80d702921ea406d81aa8117022c02b8261015205d49bd40a9a51a020c03e8057011605cc05481b904c2015413a815b06da151c32481bd025a4e6c0bb82ff0ade0c720d1c53527c1022e02a928d0106068c0d6807d0152015c130808b081e17ec1b6834903c20264102831c811701542c7928d010601f403b808b0346) (ReplayFast.packedGroup 6 0x318a111c2b902e1087e36a87ad0f8a311201bc03714ca1d94471845a843b239c18d42098f160fc46b540338862243c01941f58d3e1a942bd41cf8576023a0c6d179031904d609a860119d504d62008134831b02141094135826a49e43008487043104d693c813508da04d493c846f026a49e473b862b0c02100410b87c3099e111a0bac09727c504d693c8601026a082424387c4826b18040ba8135080207d20bad2790c0211fc6754135a4f2136c73781351cee18ac30084990dce05d4200821682eb08cc174815fa2a6214201cc0390379054600386110de9040610c817516c5038e38b883c813f4bf465d407d81324b044284075801229bc1988bcc803b0ab41774005800a026447940058cd6001401d8049003a0d941af83fd008a23fc183401d800a09bc024803b003a011419a401d8cd60d7401183d6800b19ac2088add126e0b2c00e87d50f9e16bc10e8303069e0ff43e087491caa01d41ee81df0c0608c41b68e81000a01ec17e91ca803b19ac49b8add08221c4c18681d7020208e472a88ff003a0dac09787530e2619ac49b810103ae0c3411c8add003a0dac0978e5511fe1b1c1ea83fb06ca0f94145822b0d3a0b043998cb709c619ac3c881d71caa120c236844924da01f42b2800916c6027c9a080fd0221027e6448c51013e1e3a00ec66b126e1b1c38981d71caa23fc18682390456007403a83dd04d623243e682c10d1205441948448808f19ac92c804101c6063469886c701421e541fe81b702d6011c247831102bd06de142828711fa13a2071c04124b219ac10e93ef01c6015423d8047090e123c96c8ced02be0abc1438283106a254c69891530c3606da0afc8f30e260c341fd88f881c719ac10e93ef00824964378848717ce30240af885727c21b145c584b5091e0334119822b08ae038c2b580470fb6073c43682af05060f9430d821f039710140048223191a29ec5808c6d188230c464087e704aa05a4309839303964f62111c009080a0cdc51b8a7114d229dc3948a6b02d2094430981cb13d9087e6238a93065e345210ec70129a1063676c848f013201049f79153040a011c1158401039d05ce2e582b300ca0e3c00383a5031a18142fb860300121f84003855900aa002404c840b1a7a05cc22f862311d220c49998169182630a41908c30831b08742ff826524ee0e94003818c843b0e940328009000e01546328c6315f6318421d8c2a8403001c37a41e18d921a320edc6bd0591073622987f28383026416e41bb800e0af437a41b984ce169a046c08d0435022637a80070111069633188df1935065604c81c0824b1a9c2b484150aca098a047c2b1057a0112011c6c700ea2b7400a9381011e19ac1b49259238e2cc41ae8add002a005c2088055024a495c02a870103be1b541c784110d1616fc3578bfb174e32d419e842f26b24c64186893d0f0e0ee4066822b123206ec2b28023032a1444004842705122192011cd9908ca008c0b7c0091089008e00481b902de008c33b8b8910362bf4411408f80ea0cd403a8add002a4e041ae866b27c239545989259201501d604782b905760da420880750349071e3048218834b0aec0d2408f85720aec1b4866b08220104698835d00ea04ec04794ad12a613d447f41b7801209dc3068c611856319457d84b5108a516a0d2c1b7038e50bc1d983b100121f8409d838f09aa1bb46308c4714de319ca358f3116c616742cd860527da06942bc41c7923650ba0dbc3b123ed04ee09284110c190496092872b066a04943958663056a0ecc4498aef19361fcc33c813b0f2a193a092c10d23ee0ec459840e980a603a2086c48706d20494086942f0e4e06dc0e385b508fe120c37286eb0df613a4143860c838f06dc092856509760e3c3a6848306d20864a1786ed036e12ec1c781b90eae170a0dcc00903b506de0db942e832b162c2c683b8821b04941b481c70e4e06541d883b308fe06dc2da859b0906043437d865681c308cc070419586ca07840e38727024a15941b4847f06ba120c10c86ed0dca13440dc83a7076a0734004831b10ca23cc2f28c5b03be06520e6cadd002619ac2c186fb09de13a434481cd063506e656e801706ba19ac1c786d504021de43828787043a002418d861711e608cc0ef88e10a2206e210ec2cd114a13bc3654201877206042cd41e1836e071e0928369066a0ec40e384e1090611b423f810d1c5221420e3c1250c520d94335835d0986071c49e8850838f19ac60488ff04fe193a092c1c7024a0da41da84bb071e11fc26c84830dda152c36082e50012066a0e3cc69024b0d940f081c70e4e0d740928add0026002418d8069039a1df43f08f40824b0da40e381e1074a0ecc00487e109061bb410c812483c306dc0e341db9be62d4a0e6c7cd07020c34479823307bd071e1b481c706ca11fc241854b043200241bb81750fb9071e1b28483066a19ac1568631098608ac44f418d801206320e0c205063506e621380690a3906de3938cb6835718243e241a58b9e317a0d0c53b0a7a12620b8c36902e101de12e82170296057403b418da96204920bac175119e1f220bacfc51f0207ac861417380123144a1e8c8482e30aec03a415b8efa20a441987be82ab123424587c4828f1ee412b411198c2466c623410d87661a0c2da410180420d349c040bd801202f206acc651856))))) (q (q (q (ReplayFast.packedGroup 6 0x3400f9061208a38fc9f5823720be002404c88510cba1c64339947527fe1e6418489a7191a314c6208c3104721894161818d0f4a0f2c1ba839509c61ad443e873d0c85057e04a800d003e41841b5820b209241743e287ad00121c8a0aac00d027b01b4822801f20c20104085d1b120be032e1538f04812b0034020805b819602649f78850801b007c036805b1f6a0db404a800d02164fac374410ba0c23c3c01680370902161a01bcf0f2096073c12f905e801b010406580a3169a0794532806d208a46a48e391b10c8a196c324904b20be00dc787821b008a06241558293001a1fe48be905d20b2139c9e740379c7e00da04ac06d00b60db47da870f003e418410783fb20ba025482784751ed2412c80e80350a521af40048dbe812b01b402d836d041e41747da870f003e042c8258481012a3c3c086d3eb0e690256387805b1f6a01b41b6820f20ba010453280950216412c24090570182007c822835b0d32002407a85531101042e00f9061006a14a40048e72812b1144107905d0182010400f806d208a38fc8e391b12096124482f87891e1e0624155800c80b701040368e3f00b607ec101814b02c20304013824100be4e54022405b803e41841b5904925da40741718b6325d60244020893107b607940ca801f20c20dac82482e300b6122c0aa905d0f5a087c1f48c5680b7007c830904905c61af4387904b039e198436d890110a6076c1f883e91096315a00fc06d1c7e007c7b69259012a41241b6805b091a1bb417281fb0406052c06086270482017c022405b80b6007c7b680df808e214202dc06d012a412400f8f6d24b2411406f82b120be00242098c530e42016a06fc66b062a01b404a8ff31a7a068c80e80ada09236b48224095803e3db492c80951e1e0abc7f98047262e407417980091831025600f8f6d012a1234825409591b601b48228189003e3db4247905d24b20a5c006405b890e415a006c529005a00343c6401f801202b402d801f00da411404a9049082629b407780df1e1d025600f8099015a016c04a806d208a0dac46d80df1e1e029c36f815e81bf0abc0028850815b016c04a901d0cd601b4822831524d202b446d80df055e36c47f940df9e1e02d60c4812a815b025400f866b062a49a402d901d015e01b48228e3f1c8238f4824836d082604ac6298c1705e60bd417b8ff305620abc82f8f0f2016221c38f8187031e0f6c03b8c3716c60f041e183f103de463462b905d0e9616a202dc01f00da4114598891d1e1e3ed40c48335000e0a94572401f812a02bc335806d00b6007c01d8b31055e02b200fc09900b6015404a866b00da411471f8f0f01de29b4209904906d6236c37180a7003e12a490186c307c5029e077939080b7029c02a80950cd601b402d831b0d4e248a02dc09900da41141849153245e491411580df00b63c3c149824d01de1ca2053c055012a40740369045074622040778f0f055e3fcc1798005014b0fcc2d540958cd601b482286c700120254137810b0122008405380a5021a04f402a870f052e01b48228e3f016a3c3c9f582af20be222c21088b10b5606cc0d8c76b20b502d60369045005603bc05a88151016218c19f84132092236c0c48b8500d628dc7f9804f003e4e94826413d8e1e0a5c17888cb055e3c3c01580ef197e0ce2086c0090cd64f8408688db08021eec5b181eb20b9043608580a70cd64f8472a92b100da4114004809501560084137836d027a180c304810d000e059209ec06d06da412433593e1208a002404a86c7015e38fc82e84c303e607bc5b1815322660a2c45882dd0d3e1dfa086c4830bfa227482b410b801202bc33586b3270204349f094ad1caa0ff45b18227046641240f7905d090611dc2fe905702162272086c6b300da411400480950d8e19ac02a8005055e0a0c1588f0f084203bc44040958d8e19ac56e891d002a0db435993811996021472a86f10f220e8c00f880e80db01b41b29049012a417c15d92591eda04341708add203a008e00a8022821b0d9482483691f6a01b404a905f057649647b681e91c7e043402a81cd038e2d8a086c06d012a417c15d92591eda29bc1288f0f01d603c409d9056812b0d94824806d04a23c3c71f868b027a49647b681b12096197c56e801500464074170809504c21864075810d20ad09868258f6d04a21784787402380461aca0d8c06d0d1604f492c8f6d04a23c3c15480ef1106298a09ec06d04a238fc11182ad021a001404c873310a101b60d88f0f20c20da41b28fb5209209847b68267209604f4036905a827b3ed48248f6d03d241849ca853920ba08643e28dfc80db07a4176802d031604f4292905d08fa415c0788e13103220548b7880b00da04e209ec18b03d20bb409e8825102e03bc05b426786d23ed41b2904904c23db40f4906105da06c478786611f6a4f8c487800f012e225c216904f103a4174709846b20ad098e0c5852711090986130905f057646aa130c1b11e1e0da47da802d20c21a2c154865d0e320984825848120ae1cd407a85e71fe60ab47824261a0c206c478783691f6a00b412fc7190cba0024139863d1079095e6a88fb483630ae437a81b1000e00ec8308e3f19de116c7f9823304ae417c14e87190fae300a12bc2b90dea001c67787d7187d094615c8b30848f002443a423ba09e1ecc80e422580aa) (ReplayFast.packedGroup 6 0xdac1b1836900be1ffc975809d169a079401f89311356032442c93ef0a3e18b4a3081b880bf4e5402f407d897e2ad40ff84c080bf0dac1b4800125d6027401f89310192065c0d3836300be011c306405f926226ac0f28099040a214410d81cf0e6a12140cf400183f60d8c1b580d9079e03241b4820302a60304000820b019e33ac0b0813100be4e54004807d0b56214448a804526ae073c2918065021a4eec3e38a4526ca039c25d8199070e4f2a000c0010435033e02380ce80bf00fc0fd814b0406032402f40cf86d2033c01f92590296080c0fd80c901d20b0402fc05f01a5033e1b581fb06c60f3c92c80c10562007432740c186c60dac06086390562450c092814b040607ec064803f0cb2033c12188a0824b073c42840c186d200fc0a580c1004e03240fd820300be03a406c82c10439042e0be838481d307ec0a582030192030412040e787ce0eaa06cc203019207ec0a5836306d600fc06780d38182009a067c05f078e1e6c38940cda2463d14017c02f04bd032e1628f5d0f0a1b4c33787490df103260578dcd06d20dac72c93970386002406483711b9e0bcc71840c99c6e370c70c40c3920e41d2056cd67269e358a039c25b00e6054c1da80c30379024e04c8733066901ce12d8153019601cc06480e7000e2142039c0c900e61bfc056809281930fec0a982390b1e16240e9825b0422032406680d908ad033612d815303a60844060800701d21b7c1db831a81970ccc061c0cf264101ce0a9825b00e6121499040ad8eea0752039c25b0ae901b60c1820c8097001c18d4039845608e401c401d8096007434e80730e561c94036848d10e6123c23d84eb0c5a150402e8e57019501b6025801d01860afc353872b00aa126c0568561076221fa025c04b003a01cc39587250cc621cc372847709d61d74066404b803a01cc39587250cc621cc37284eb0eba02d403684730095030e00e872b018618b4068c489039d030e061801d0d3a1a9c039872b0e4a198c0e793eb272a12344c688730dca11cc27580d100ba245c03640d180aa02d443f8f311476425a066c06d0ab5032e02a81250012211488340c3803a1c9402a80c310e61d7c972860c81870e9400e40b5922e156a056c5691aa6105200ed3eb0436198c00e8055000a0c6a053c66303ce10bc38386ae80ef32e438683f480e71044340406d8cf60174039855e809706bc2a0819c806f0ac42be403185661bd200fc1a9000e030a006c031001a471c825400d809600347b680371e1e007c830806d208a03bc03b40a181e224347498cf2809700dc787803100da012c027804d209a3fcc89c8b650d0e45f40694077854a1dca01bc03727d6417a01bc01f20c200dc018806d0196411201bc00927d600ec0188275006e007c830905f0cba01b41b6870f007600c40068f6d208a19b48258257111a223c44888490ff624148c388270db6413c80e863d01561ecc17886f50a3601dc7f9922f26ca116203bc2a104fa501c348403780ee199c01b4077807600c413a4037a0be0dac8248031003e01b482286f509f6104c15381ad03622fe2018c00d1eda007c830806d208a01dc018904906da0bb401b93eb055e207c9b2905f08260e1c62a88b10ed606b482d4037801a3db400f90610062412417680771e1e00ac01b80a108fa41743e287ad03de0b6c5b940a1803e418403b800d1eda3c3c015803700624124176806d06da1c3c82b80f1072e417429f9394806301dc00f8587001a3db446d803100ee1c3c14b801f20c2028482581cf006e417c1578d4f1fe5028623e88db06d601dc02a800d1eda007c036904520ba07ac40f800916c64edc0508f0f055e0e142349395210e413c28a87de8143002403291f3014d01de00f800d00da411471f809901424fac1588f0f1fe603340038887201634f405a836d015a01dc095901d03221ecc6bb905b0342065a05acf0f00da411405a88da819b00347b680a127d63c3c077802b05623fcc04c8009003e41840369045019a0dac46d8b85014e202440686df10a6205c1868c95036a08ea066c009208a41242098a6c814300347b6806d208a007c830905f0e3200240508a7b01de3c3c15780f320ae02640668ef71862214462992fd061a0e5427086510b22322a066c0991a7202e442840a1803e418438c865d0132002414b800d1eda01b482280eb000e2c0405088db0062062478782af1fe634f4259901d0f661b8482740a180120344822400d803e41840369045001a015400380a1019a0ac4157905f1e1e002438c8b010312236c068d0490826314a066c00d00aa04f2050c0a111b6003402a806d208a026469e812b03123c3c9f580ff20be091c82b40a19fe600340038055003e418403690451c7e41240508271001202642098af91a7a314c0568719203a417c1e4884d03761934787813f0322416a050c055008201b40859044812b19847af400d8082007c830806d208a38fc006809502aa057c7da836d14ca081c42880a105620abc02f905f1e1e002404c871903124fbc1268b008143003442880a101320c22050c15f1f6a01b482281871e1e062404a836d040e10041fd820f07ca0554138800d00824e14050818d062203441e393f525fa1c4c004824d019a4c3c0e58af8830f3fcc134809500da057c1b6820f20ba081c20083fb008229941f28155052e)) (q (ReplayFast.packedGroup 6 0x1cd2000c0d1003a1a9c33187250e5601540008013002a006c01086ed10e60adc8f481cf228612349f28473073a016c004884516c6007c022405b803600540e887b5276e49cc116854f0b35004e03980010d4e1a7433187250e56007402a86e50dda21cc02d859d0b2605dc08f805f00262d34251886b09263664457807680b7073c2398055003a10dc8a186e500021a9c39580630b36016c28b805f094605ba031c01d22861a74392872b0b06146c9f583b100ba017c36f82b100c501ce0348161039e123410c807324e64fac1d881fc80e71a74034800102c2073c239807300aa05bc02dc72b0012016a039c7250e56007472b914d00ba15542228233045605349ce854880bf017c24681ce80bf01a402f869d0cc613a4392872b029a01cc27c80570896073c21b847326d21ed2039c05f029a1a7433184e900021a9c392801d0b36096c93987b5046a10dc37d405f803a017c03e80730a5e073a039c69d0cc613a400086a70e4a0074039859b0292021c3ec875f0e820c9c3768437004e178c09740878d3a198c39281c908060ec438493eb05d501ce34e86630e4a01ca03ec05f0d3a198c00086a70e4a00742c98073823e07241df405f8d3a198c27480010d4e1c9400e805f087a01cc2c9811f00ef140c25b85c480e7198c34e843d09d213f443d8437039d017e02f869d00021a9c331805509d21c94395801d00e6450c297843708e600245b18025108a08fc8a683af01c101ce27488b900e6166c27c81630a9101ce0a485830df61134263405f8d3a198c000801d0d4e1c942c9811f03921bb402f4069a72a073a02fc001003a1594331872b0daa01540048b63015224bc2bc8cbd0872023a000c69d0cc61c9439580550c66089c1158069000215dc05640018e564b643198229045608b4353801d05f600042cc869d0e4a01548a6805f169a21cc225854e80bf1cac39286330456453433182270d3a1f6c114822d0d4e007417d80010b3204cc02f86630d8614043d0854f062e19fa034c72b0c6608b400086a70d3a0bec96c8725003a166409986631176100a02fc6e5010d0006376806910e6017c353869d07ca1cac022801d0c6608b496c82fb0aca198c392868b00aa100c0e4874b000201dc004807280ef4fac49c407394fa28dc2148a6c80d31cac00e8633045a1c9443980732286073a02fc6a70e5618cc0348077003a089c12292d90e4a1a2c439875f047a017a03bc69d00ee00742bf872b0c6608b4115822725b2198c39286c509d246741d786ed08061fbc3d9918109724c6203bc0690e5618cc11686630e4a015403b86e510e61d8c03e8001891a000437d407d8e560bec00e86a70926450c9f580091162016c15d91d280ef1cac31987cd044e171c12292d905f600742b286a70cc61a2c37683e50e9601543728763147647544bc8a4d1546175c54d4073857624aa034c6630d3a1cac319822d0baa13a432986630e5618cc114828b003a1c9434e81c9048a4b64353868b00bf159400483c480b71c940a180550912123415d804500b6017c32a93eb1162240a02fd2d911622d8c7b881eb1f71016e00e84890d3a1c940a1866300b6166c31982290dca0a2a02dd17d07062dda022c055003a016c3bd8663196a40340228009179a0aec02dc0090cc61c9402a805b00d201cc34d88cd0d56017a039c06900b6421400486631006203a034c05b1d5a1c9400e8055028601a403983af10e501ce5bb8ef706a901a6141860c80b701a434e87250286016c842805500e648ac0024073801222047568663014a0c7c6148073201a0dc4179905320760ebc3254073882e0a545a6857880d342140048725003a01541d1831b0eea075403b405f8dea01a4799405ba10a002402d805f0722017c02d908500121c9402a83a3063601cc03bc07711e5017e756805f0baa016c84280090cc61c940a1869d09d222c4275815308c20d1c15e85ad151d017e02d9085001200743ba80fc80b7198c02d86e50ec5016e84280091d5a198c2ea805b0cfa1a6c34e838b101d016e75685d525b2198c392801d09d21aac1d7838922fa08c411485950b364aa43538adc808b0a6414d9085197a3cca014c8990fee013c24f8029088100fe2ee8800803f4d04045400180024bac0518b4d007e0324022801f0a6207940b2853b03ba24c41b1836b014626ac1ed886100b642cc86085a12195016e0048c5e808b000402f803f008a158402d404586d200041b5836300be1ffc03e80b5007e26ac0f280450f0a0b140e788a8808b0004975809d13560114056d2350c19011606f805f016a01141b4800106d60d8c3ff807d04e24bac051809d007e24c44d583db17be124405684e0808b121402240ad892212ec06080ad03ee231c6b340ad83ee231c67e8d5f015a08245d440c1a97e0e7c354404586d200041b5836300be1ffc03e8271016a00fc49889ab07b64bac0988221091e17ac301804480fb460c10d4045814602744d591a90196030404c807d061e2144086804480fb0ac439a807d03ee041a060c85f024502d601f836b06c60004975809d0146017c1b487ff091a471c336848b0a6e12044d580cb202203043168b4d0192048416080cf06c247a405a40cf8cda1a7434c8bcf09560cb205acaa5112602d400482150231030624691c709020ac439a885100021204336848b238e) (q (ReplayFast.packedGroup 6 0x3824005801524b2011c1118850802b002c00d8efb00123d640778015010629ba00ac0331225002e00d8efb1f7e0a941cc8099002a3d64005801b001200cc70482b100523ecc36388ff034a19e438488d11f92071c7f581ef16c500a67d58efb1eb203bc7df82a5001e18dc7e740158016006c77d8fbf054a003c7e792590562011c7d59317090e3ecc4088fda80173fbc00d8efb1f7e0a94004800f1f9e00547ac80ef0cbe002a00ac00f1f9e006c77d8fef0cbe3efc15293f9112e223c43387fb090e3f6c39080f5067e1a5c1d081f8801f003c14b91c6801f003c23f8ff108d23f4c35d841f007a12047ac809727d63bec015847d1fd6382c70380431fa2013c00a91c700523efc158863b1f5600240778571036a129c4098815109222643fa880b050233d4559806b06e20dcc2d2818f1081010e01e93eb1df6003c2408f59005611a47e9847f1fe21994019867b0d5a1aa415d82b11f7e3eac026800901de15c40da849d102a0d644058fe5032201aa014c00f08fe3fc42348fd30d76107c01e84811eb2025c9f58efb005611f47f58e0b1c0e013c00a8fbf238e0ac47d582690cea002407786e1036a1c6c3888813109222643fa883f050233d4559816d0ea20dc42d185a502350056402803c801f003c7f2805f1fb600f49f58efb238e0aec0148fbf1fe2064400a4029a7d63bec15d871d0095003e7ed803d27d63bec33280331c1201bc7df80510eea016c0148fd10cf60d64356800f08ea12bc2398f590b2e3fc407882b10f3a3eac97e871d276201ca007c00f007a00cc3328fdb00a21dd40148fd10cf6382402485cd0baa0702007cfdb00a23f4c03b8fab007a19943ba80291fa20d6425a849d0cf6123424580431fe23fac28a852f0b021aec7ef805d0b424ed43078703115a22ac39b885b118613cc007884d1f6600246e84077807a19943ba80291fa200cc33d82b10d5900a60378fbf00b600f49f58efb0cca00cc02780771fa600a424f8f59091a122c0218ff11fd614bc7ef93b5114e226c338807c80b700f49f58efb0cca00cc14b829f00b501de01e93eb1df611d47ac80f108e63fc402780331c1233cc05088091f661fdc424807700fb3eac15887ec80ef4f6c1408e2f093a0dc4178800d05b20782028cfdb00de3efc02f803d27d63bec332803302b21aa4a5f8893052e19ec33e8fd11f56013c03b8ff100a211d47ac80f119e602844048fb30fee212405593db232a0a04717849d0a9a0dc417884670b36003416c8049058e13da028cfd11fb63f4c2588671093e228c0288d4080ef00f49f58efb00661994354867b1fa2013c0ac8297091a11cc7ac80291fa501be01e80330ad9017e7ed803d27d600cc02f80070cca01249ca931b0b1e2a940ac836105761b7a02fc03d27d600cc61f81be80b715f47d5403d807a006c77d4029812e00ac07880291fad012e7f2806500663efc0df8768807b00f47ac805b01ea012a02dcfef007a3d642468ff10e32002411280331559012e2408fda807b3fbc05780ef007a3fc423f806500663f6c0848924807b1c6432e80ef005602bc004806500661b847e9846902122ab2019c70f00363bec0258ff10012016c7ac802b01de00cc7f787350cba00bc7e784690dc23f4a019c04b1fe2002402d8f5900363bec077803d1f9e1984019800b801634fa019c03d039e006c77d8fcf05360a947d58fbf0cfa0d947e4805b1eb2012c7f8866100363bec077802b00121c3c019883d0bc2223444b88910c82003c087881d10ce241405b86dd07e20fdc1a2833b001a0bc41be828e807b006c77d805b1eb203bc015800900963fc401e867b272a01bc34c805f1fd611c4299872d1fa615c424e817f0989017e0378fdb007a006c77d805b1eb2012c7f885cb092e017c4868fb3238e1ecc158809e80bf006c77d804b1fe200f402d8f5901de1c3c004839700be3f2403785cb092e3f6c9ca8515102622fc03b807d0c3e3f941638fdf1bba236a03ec06f1fb6016c00d8efb1eb203bc3878815116a133203bc04b1fe21c3c004881d12121b7440a88b500363bec02d8f5901de167c2e784cb093a333c8c08fab00e712cc7d9406f807a006c77d805b1eb203bc015800900963fc402a870f08fa11a426884d91fd63f4c65d8397012e1aec0da805f1026205440e889910c6242422e833f0dba173c4a0403d80363bec7e8804f00b63d64077802b0012012c7f8870f007a3f6c23e8feb072e11a402f8de51fa5018e74981b4807b006c77d8fd1009e016c7ac80ef005600240258ff10e1e00f47e984711fd60e5c02f806f101a22dc40b8905099a384c2ee86dc80bf0a948ac405b80363bec02f84811fb603d402a939509163fac02d82c71fca158422a405b8096017c2408bcf1fd6006c77d8fdb01ea016c7e9800900aa3f7c2e085a114ed017e0258ff100b63f4c35d800900363bec38780951f9d016e025805b08de1cd202dc0410cce11d40e782748097002400d8efb00aa012ca1b8fda8097012c2438f588097006c77d80ef105d01162cb822f0435006e01d809900361bd4025801f8172022200dc01b055e026400493eb003e318c39782af00430014306401f801229bc9f58fef0e320c8c7f880051831006e15780990012015469e9454802b3f6c03282b11f56002404c80f5146e042469e931715e60bcc7d94013839e) (ReplayFast.packedGroup 6 0x3cac08a807c80df00cc0298021002201bc017911080df00cc029836500be008403781ed00ed01be019805306ca008403b805f06ba003408a803300a64fe4446810f071e008400a8035069201bc03983450e72020c47783f9188d020e010835d001a017c08a803300a64fe4446810f06ca01cc1a2873b22321cdc0f1800918ce30e40968bdf287501ce1f683e9188d01be9fc8891120a2234087808280d700d41a4806b00e635444468891021e2414037807703d200347d2811501071c5c03ec07d124e1b7432083ed068901f61fc83f11ae2038a037c06f1e5501ce485802f128501ae04190ce8067004400a805100be0d941b493950a2a01ac0398eef00661cb4238808300fa42e2041c1e91f4501f602f836506ba411c7c290b1218a0454078818b001217c2039c01500be0d94245912303da433a035c01100ce017c1b2806b091642f40f6910c80d742f40f48f9680cf008400880150e6a091a029c011002a0144010805f0692014c03381ed21c2436c87190e51e5a3e3423c802d21ae01ac80482ad0ee21c54869406b8e2e078c2f38673054603ac54689ab11ee23ec8198853120a289a033c365214d014e02f836503d2429a008c36500be0084028801500d601f40088349214e438487190e51e5a1214235802d1f1a435c1768072802301f4035801500a2008402f836506ba0034136811500a6019c041805f0042014400a807d06ba0034136811506ca01ac0298067019a017c0108051002a01f41ae800d04da04541b2806b00a6019c01a834908d600447d18ef127f2098c446889702523e743fb882b0a2a182c3148139030a16542a6855527063e3a008c021002a0d24028836500223cac79782ed02e9004602f835d001a04541368021002a0d24008802f21fd004601a841b012e004444b890e802320ac40e801080cf00d420d9127224a3d2c9fc848508d6225c7d291011056207404b80118272004403380b280a7014c868912503d212147d24053801a0454136803508360d24041805308d602147c48f2b2166354404b888d112e004444c804d009e37bc80390ad093a333a042c1e91f4600bc778405380a6432a041c485019901f603e83650042172c3e2801500d60d2402f835d0106003408a8d4321ca1eb40048c668107008400a834900be0d941ae8369071e00348538115123e04a203ec365004201ac00a805100be07b486790a700f33cac03bc02f21a101ae02f8365090211f4035807703da07ac7c4407780be014c1b290ca80e71c6407786e080d74e541b28481164a010a019c03303da07ac7c240338a32432200ac2bb00ee0aec3338015066a1394019802480a707b40f48fa080a30ae401d83d9245e02240298050804309440358079055a01cc01040798cd601ac613807480df07a4778406b827601ac09d82b9090e01ba03bc05500e901ce403822280df213c111406b801e02c202fc369001501761a2873b222d016e3f087590fc5015e30385f50959007600e878480a3239c30b40478192090a01ec24f0c3a0762007c055001d00de0a986d68053071428740258c1a0154a2b40238e66000439840198e6604ec397400f801e0064363874509b618ba007c0230cd64f840078019037600dc3c2938d000e1b1c012887f112a20e2012c17903761e1405d80ab0f721b1c042938d000e051c3cb8847030600a439f83252105003e01180070dea00f401b866b27c2006401181bb0f0a001c00787b70c06059c01280bb01b900960dd8785000e1b1c0149083062a1e5c192400f8cd64f842618023001e4c5c0238d30801f008c33593e1007a01fc03c84c303e6003c01486c70e8a49bc01b801903761e14003852b004a0b4c43088f10e8e42d2012c66b007a1b1c01193e100fe01e426181f3001e00a49fd874524de47c40238363004a02fa023c79500fe1b1c0db8d3c801f1b1c3a280f7108e0adc9fd87b3001e3da201ec023090619ac9f086c7090e00dc9c68019007a0144169403d840201e403f81f302063e1c0dd87850e8a001c3ca86211caa064c470856f06c60c9401e80be806f19ac9f0802303760064003803702b61bd41598047098635143ca87c0808f120c0b94037806e0ff495840238cd6015c023938d02e2008c56e4047a8ae1b1c00c821b0e8a011c114828b04ba089c02b93e1062a4e34003816b06020a1c32588e11a623da408488470906333c43081f30e8e0c9483640578d8e4e3400383e50cd64f8418a870910860ff40a3866f1a62042425d887f064a1612023cedf020900de00386f5056605aa00cc01928ae036ca314019808e23fc01b945701b6001c04c830d00ae221c37784d30032244a02bc487008f00dc084804728ad00de47f9457000e1b1c01b80070dea036c04c830d00620a0c13b81bb0efe02f201bc6ef006d014600386f5055e05aa00cc4110d8e0a1c1808ccf003216742cd84f900ad003e3ca84110e16003c38483570031012e2aa80d6808700245b1403d927e24ec7ba81e91f7500de44a866f0b3500ce06d830a80571b1c33180010e4a4e341cd80a70cfa1e544798506805301540048a6080372d8c0768c790bba31ca007d2fd0d0e4c62005c00b1fe2003c7e7803300363bec01580291f5500ae00d8efb0536003c7e7800b1fe2006c77d804d0cc200cc69f80eb285d00a60178fef002b199c01b400b8066)))) (q (q (ReplayFast.packedGroup 6 0x4400380991a7a00c400e81bb079a003c004801b0449004600380991a7a00c400e81bb00ca002c93483cd001212ec0818225002213c40bd87e30a5a311c3f88290802300442c087848017007404c8d3d050a49a406d83cd00160ecc00b825d02ba00dc023869300ce337200dc52d1e35005e04c801d079a036c9348d3d050a002c003819700460994004801b000e0ddc17280168047014c02384f10209002e0ce801d013234f414280db079a003c0118c0f00122d8c09b800a804700740038055001206ec03f803118c6311c296909b00163c6c09b810301fe2d8c3da86f70b960f946788878803f002404c801d079a30aa00cc1f500f10036001800d0eb61e02006c01900021c0402a800d011a105c00f803906190066380924900aa006200ec07500aa244a00cc01900390036350869b008a1e4c02786cf0019003e0079268802f14b4088400d87a20b5a000c00105621a8c0e78049272a14dc1b185f9029e1c4c01240018d4e008c0e78003002e1a8c34e80550d4e07c423e800100d2151402f846927d610dc24084bb0076002400682b102020d7c014865511620d2a014c18102164c3c4908512802f1a9c01d80090fc200369f581cf068225cc000c1cf00021344028400180020af4396800d090211a48a182bb05623d140058009005a3a547d09099203243f40318b84801b1cb400086a7221a0154004803b108900068a1800b00d200a400b85cb057a1a8c000869d052e145429785b9001a21c4015848109b20aec158800901de2cf47cc8f61031200d40f18252806b013408b802d00e1003623a8469001900a63538057005100ae35380228053005c15e8ef100520b1c79d4029a286002c3798f2f01e611a479c4017802e172c8a185650d461a9c000869d0d160aec15885b9005200ec2e5805500c21a645e7802b018600244408e4b125900ae2e5805507ca0d7c3a4838709d200ac01f805500b2172c4a2883b00ae00d401e8a89001229a2030c5cb097612042348871007e20ec10c93b707ca0d7c1c284fe80b3172c0728acb14b2173c562843d278100a602a80010b9616e455840178b961a8c353869d0a5e21ac00b81f1005201ac03087db0aae16f202bc481004500fe01f8ac70ba22b32028c00122cd00ee26c80228057118c43840218c1201dc0158851004200ec1bf8eb0807700042dc403584b6084c9db8233006a480a015c609004201dc2008ceb04e20014143855c804300ac03d8401026a0204037815304b60144189821900421ebc99581d10c0e015c01d8b31004e3d1c46c805906a101be03e816100561bd410d8081026a234c037859c810301ec2008639038d00ae03e814b02ba234c0408077066a00ac0ca408191a601dc09d809280fb01ec20081c680f7100492c81aa80ef031c200825d0c1201da03cc3b311b101de4de821702a24f22039c5650b921f82009c0131089010e02a80431556344c1958c608087015402185dd18ce2ac41958d1880df20cc3bf406783762a840334035810201ec01a402383e2008a036cb63049609245364011802201b201bc011006d00a6008802880d7004428740678022055a030c0110b65017e00884ea80bb0044093405380220472028c153143101160088044809f1f340a2404b8fc61e7a01ac01104b62302019c5dd0ba500be00887590b0222943c081bb02e10086001836c802b4b8c0bd806080270154530401188220092006c0f50da1000e00a805100420d9400880330006004c7968f491e723cac7a593950e2e14545ef800d1de2122c39a8f4500121eb4646400d804201447a583651e56017c1ae800d022a0bb407988208027017c1ae800d022a000c0198011002a01440108365005a004c88790db217a44449ca851502822094482802f1f2e0bb43688820805f11d407d90f68027017c016835d001a04540018033002a00841b2806721c6433c89393950a2a05044128817120a002458982e70dba3e8c3d6848b2245000e00a802100a20d940018079219d000e02f835d001a045401a8033002a0084459842b002201446a88897105604e40c2881d111a043c3fb88530252148429385151a8609b420d836506d2004c00191111e963b748928d7f223200bc879804f051a4e0c6f887f52202153424e80910b6216643668466805f15541ff84a50b32165480d87bf076646bc15184de800700440198015004222cc215805f06ba003408a81290a4e354444688530fee043c44b881d0026002402f835d001a045401a8d511122241444787fb111a043c0948527000601441c7804b005e3ce2025c71701c61b7431e86410d6e1ae43d5868f068a0d0c3a7909d080e4f72009c5150066004400a805100420da48938f49221e22f488e8adf00263e8c1768e128027005476b8021224e017c1ae800d022a0044028836508f243fc029903f009605c4009942e80a70b8c1de809b03b5012e87f910f001a0ea48d484b50c8a191c32491790776077c1a2850b009618fc2a68e2721e100ce008801500a2008402f836506ba0da40f180330692014c035806f001a433c8938ed7022a35440f6888d1122448c429810f120a11e487f8a27207e26ac0b891a90c8e19248bc82e5025a0eec0ef8bdf03ae144402e406f86ba0d9402f802100a20054008803300a60d240378f391e9635444488905111a043c01a8717001a) (ReplayFast.packedGroup 4 0x5697b80128023009467687990012002a006c0250f32002425d800d001703f4005400d804a002435f800d0daa311c6308c67008630e42b281128017002c5b1400f84aa096453c4007800e0092005cc6718c200cc6234007803a02641e68d3d04ee001c00880bc800f007404c800f079a34f400f800b00220054004802116c6001c02a8afb0a5a318c6238c6102d21fc4929819d002e00bc02583e5003100560038055001201940dd803115f614b46318c4718c2426c3f892ab0aca016c3be4011a54e002e005801d013234f413b83cd017a4ef400580090022026400e83cd210e34f4142827724d2036c007800700aa06ec03f803118c6311c63380d5017a3c6c1f283eb05ca099407f8c390dee0b2c011401180120042005c009001600460038afa8017002ca5a80110016007404c8d3d050a49a406d801523462a8402380410f96120400a80db0132004400e8aa127de34f414292690016468c020802700ba011c00d8542802b0054005801104ba005c114801d013234f41e680288037002c0088017003a02641e680070012159400d4029800e00242698ccf00510056005801104ba005c114801d013234f41e6800702124fbc0048041002a00a6039801b8a5a0b943cf4017813234f400484bb02124fbc25d805514c20dbc06280148023)) (q (ReplayFast.packedGroup 2 0x3e2006c0010e6a4b0425d800a800b0034000802512a61ba441a82870009003601287990e0200240068011188e31846338c39001e1e2c1f580150daa23cc7288783050e317c62d85ef106900566308c4700022f8c96080fd19e21e7c0cd85cf0fa24fb462f4011804a002425d8014801b0094004800d0022) (q (ReplayFast.packedGroup 1 0xc00080250e023ac40128701000232dc00480250e0200043cc8005001a1b546338c470fce2d8c172806d14de1bac3728421001612ec00980f324e2) (ReplayFast.packedGroup 0 0x3942f003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32826 : (runProg 6 (evenMask 217) (s32826,get4 s32826 0) p32826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h58 h82 h86 h88 h90 h96 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,Z7346,(R u1 Z3 1)⟩,⟨Z705,(R (R Z4580 u36 36) u100 100),Z705,Z705⟩,⟨(R u90 Z1545 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2390,Z6144,Z2390,Z2390⟩⟩,⟨⟨Z181,Z3614,(R (R Z7666 u58 58) u122 122),Z181⟩,⟨Z941,Z4801,Z941,Z941⟩,⟨(R u102 Z1963 102),(R Z5409 u86 86),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2633 113),(R (R Z6566 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z394,Z3810,(R (R Z7817 u58 58) u122 122),Z394⟩,⟨Z1168,(R Z4949 u86 86),Z1168,Z1168⟩,⟨Z2119,Z5689,Z2119,Z2119⟩,⟨(R u127 Z2841 127),Z6774,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1376,Z5124,Z1376,Z1376⟩,⟨Z2271,Z5836,Z2271,Z2271⟩,⟨(R (R Z3120 u122 122) u128 128),Z6987,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,Z7429,(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4684,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5324 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,Z6312,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7690,(R u65 Z226 65)⟩,⟨Z979,(R Z4857 u96 96),Z979,Z979⟩,⟨Z1980,(R Z5461 u96 96),Z1980,Z1980⟩,⟨Z2684,Z6624,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7849,(R u65 Z440 65)⟩,⟨(R u24 Z1191 24),(R (R (R Z5002 u36 36) u96 96) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2145,(R Z5733 u96 96),Z2145,Z2145⟩,⟨(R u24 Z2878 24),Z6829,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z599,(R Z4292 u86 86),Z599,Z599⟩,⟨Z1413,(R (R Z5150 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2300,Z5863,Z2300,Z2300⟩,⟨Z3175,(R (R Z7033 u58 58) u122 122),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3462,(R (R Z7488 u58 58) u122 122),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z755 79),Z4745,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5360 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2518 49),(R (R Z6447 u58 58) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3701,(R (R Z7722 u58 58) u122 122),(R u102 Z282 102)⟩,⟨(R Z1021 u88 88),Z4894,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2040,Z5497,Z2040,Z2040⟩,⟨(R u113 Z2727 113),(R (R Z6671 u58 58) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3992,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨(R Z2183 u122 122),(R (R Z5766 u36 36) u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u113 Z2953 113),(R (R Z6877 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z616,(R Z4428 u96 96),Z616,Z616⟩,⟨Z1455,Z5189,Z1455,Z1455⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨(R (R Z3226 u122 122) u128 128),Z7118,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R (R Z7632 u58 58) u122 122),(R u65 Z130 65)⟩,⟨(R u79 Z789 79),(R Z4773 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2547 49),Z6504,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3746,(R (R Z7765 u58 58) u122 122),(R u79 Z341 79)⟩,⟨Z1084,Z4919,Z1084,Z1084⟩,⟨(R Z2081 u100 100),(R Z5607 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z6712 u58 58) u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4084 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1320 90),(R (R Z5077 u86 86) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2240,(R (R Z5785 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R (R Z6931 u58 58) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4504,Z669,Z669⟩,⟨Z1497,Z5219,Z1497,Z1497⟩,⟨(R Z2369 u38 38),Z6062,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),Z7163,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R (R Z7361 u58 58) u122 122),(R u1 Z7 1)⟩,⟨Z714,Z4628,Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5295,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2394 102),(R (R Z6166 u58 58) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3619,Z7671,(R Z190 u100 100)⟩,⟨Z951,(R Z4827 u96 96),Z951,Z951⟩,⟨(R u102 Z1967 102),(R Z5414 u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2645,Z6574,Z2645,Z2645⟩⟩,⟨⟨(R Z402 u88 88),Z3817,Z7827,(R Z402 u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z4956 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2128,Z5706,Z2128,Z2128⟩,⟨(R u127 Z2850 127),Z6786,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z579,Z4184,Z579,Z579⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨Z2278,Z5844,Z2278,Z2278⟩,⟨(R u63 Z3127 63),(R (R Z6991 u58 58) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7439,Z35⟩,⟨(R u79 Z743 79),Z4704,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5341 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2491,Z6322,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z7700,(R u65 Z238 65)⟩,⟨(R u24 Z989 24),(R (R Z4863 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2001,(R (R Z5467 u36 36) u100 100),Z2001,Z2001⟩,⟨(R Z2694 u100 100),Z6632,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1195 24),(R Z5011 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2154,(R Z5742 u96 96),Z2154,Z2154⟩,⟨Z2891,Z6837,Z2891,Z2891⟩⟩,⟨⟨Z604,(R Z4304 u86 86),Z604,Z604⟩,⟨(R u90 Z1424 90),(R (R Z5155 u36 36) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2313,Z5870,Z2313,Z2313⟩,⟨Z3187,Z7061,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3498,(R (R Z7587 u58 58) u122 122),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z760 15),Z4751,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),(R (R Z5365 u86 86) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2527 113),Z6464,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,Z7727,(R u102 Z291 102)⟩,⟨Z1048,Z4898,Z1048,Z1048⟩,⟨(R (R Z2053 u36 36) u38 38),Z5504,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z6686 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z489,(R (R Z4012 u36 36) u100 100),Z489,Z489⟩,⟨(R u90 Z1264 90),Z5051,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2187 u122 122),(R (R Z5771 u36 36) u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2961 u122 122),(R (R Z6882 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4448,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,(R Z5196 u86 86),Z1468,Z1468⟩,⟨Z2347,Z6004,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R (R Z7127 u58 58) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z7636,Z158⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4786 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1951 102),(R Z5390 u86 86),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2573 113),(R (R Z6530 u58 58) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z349,Z3760,(R (R Z7781 u58 58) u122 122),Z349⟩,⟨(R u24 Z1091 24),(R Z4926 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2090,Z5635,Z2090,Z2090⟩,⟨Z2790,Z6724,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z518 15),Z4104,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5082 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2245,Z5818,Z2245,Z2245⟩,⟨Z3071,Z6944,Z3071,Z3071⟩⟩,⟨⟨Z688,(R Z4528 u96 96),Z688,Z688⟩,⟨Z1503,Z5244,Z1503,Z1503⟩,⟨Z2378,Z6076,Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z7168,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R Z7382 u58 58) u122 122),(R u1 Z18 1)⟩,⟨Z718,Z4652,Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5311,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6276,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z194,Z3635,Z7678,Z194⟩,⟨(R Z966 u81 81),(R Z4838 u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1971 102),(R Z5432 u96 96),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2669,(R (R Z6597 u58 58) u122 122),Z2669,Z2669⟩⟩,⟨⟨Z406,Z3841,(R (R Z7832 u58 58) u122 122),Z406⟩,⟨(R u24 Z1183 24),Z4964,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2134,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2134,Z2134⟩,⟨(R u24 Z2863 24),Z6818,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z585,(R (R Z4216 u36 36) u100 100),Z585,Z585⟩,⟨Z1399,(R Z5140 u96 96),Z1399,Z1399⟩,⟨Z2287,Z5848,Z2287,Z2287⟩,⟨(R u127 Z3152 127),Z7017,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,(R (R Z7443 u58 58) u122 122),(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4720,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5349 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2503 u128 128),(R (R Z6346 u58 58) u122 122),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z261,Z3684,Z7709,Z261⟩,⟨(R u82 Z1000 82),(R (R Z4867 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2024,(R (R Z5472 u36 36) u100 100),Z2024,Z2024⟩,⟨(R Z2698 u100 100),Z6642,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u24 Z1199 24),(R (R Z5017 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2166,(R Z5748 u96 96),Z2166,Z2166⟩,⟨(R (R Z2909 u88 88) u128 128),Z6864,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z608,(R Z4328 u96 96),Z608,Z608⟩,⟨(R u90 Z1434 90),Z5169,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2326,Z5958,Z2326,Z2326⟩,⟨(R Z3200 u58 58),Z7077,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z7613,(R u1 Z104 1)⟩,⟨(R u15 Z764 15),Z4760,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R (R Z5369 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2532 113),Z6474,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3724,(R (R Z7732 u58 58) u122 122),(R u15 Z315 15)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4902,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 Z2059 102),Z5595,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2745 113),(R (R Z6699 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,⟨(R u90 Z1271 90),Z5056,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2212,(R (R Z5776 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z6891,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4464,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R Z5204 u86 86),Z1478,Z1478⟩,⟨Z2352,Z6022,Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R (R Z7144 u58 58) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3575,Z7640,(R Z165 u36 36)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4791 u86 86),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u102 Z1955 102),(R Z5398 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2597 49),Z6536,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z366,Z3764,(R (R Z7795 u58 58) u122 122),Z366⟩,⟨Z1129,Z4935,Z1129,Z1129⟩,⟨Z2105,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2105,Z2105⟩,⟨(R Z2801 u86 86),(R (R Z6730 u58 58) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z539 79),Z4120,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1343,(R Z5086 u86 86),Z1343,Z1343⟩,⟨Z2252,Z5824,Z2252,Z2252⟩,⟨Z3096,Z6975,Z3096,Z3096⟩⟩,⟨⟨Z693,(R Z4544 u96 96),Z693,Z693⟩,⟨Z1510,(R Z5261 u96 96),Z1510,Z1510⟩,⟨(R u102 Z2382 102),(R (R Z6098 u58 58) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3273 63),(R (R Z7172 u58 58) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R (R Z7394 u58 58) u122 122),(R u65 Z23 65)⟩,⟨Z722,Z4668,Z722,Z722⟩,⟨Z1659,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6298,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3642,(R (R Z7684 u58 58) u122 122),(R u1 Z212 1)⟩,⟨(R u24 Z975 24),(R Z4853 u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1975 102),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2673 u36 36),Z6602,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R (R Z7842 u58 58) u122 122),(R u1 Z426 1)⟩,⟨(R u24 Z1187 24),Z4989,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2138,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2138,Z2138⟩,⟨(R u24 Z2872 24),Z6824,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z591,(R Z4268 u86 86),Z591,Z591⟩,⟨Z1403,(R Z5145 u96 96),Z1403,Z1403⟩,⟨(R Z2292 u100 100),Z5857,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u127 Z3163 127),(R (R Z7026 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7469,(R u65 Z63 65)⟩,⟨(R u79 Z751 79),Z4736,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5353 u36 36) u86 86) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2510 49),Z6428,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3692,Z7715,(R Z272 u38 38)⟩,⟨(R u82 Z1010 82),Z4884,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2029,Z5491,Z2029,Z2029⟩,⟨(R u49 Z2705 49),(R (R Z6652 u58 58) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3886,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u24 Z1205 24),Z5032,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2173,(R (R Z5762 u36 36) u100 100),Z2173,Z2173⟩,⟨(R u49 Z2930 49),(R (R Z6868 u58 58) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z612,Z4352,Z612,Z612⟩,⟨(R Z1445 u96 96),Z5177,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2338,Z5982,Z2338,Z2338⟩,⟨Z3212,Z7111,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R (R Z7622 u58 58) u122 122),(R u65 Z118 65)⟩,⟨(R u15 Z768 15),Z4766,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6490 u58 58) u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3735,Z7752,(R u79 Z331 79)⟩,⟨(R Z1075 u81 81),(R Z4910 u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2070 102),(R Z5603 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2774 u38 38),(R (R Z6707 u58 58) u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z500,(R Z4060 u86 86),Z500,Z500⟩,⟨(R Z1287 u81 81),Z5070,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2219,(R (R Z5781 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R (R Z6900 u58 58) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5211 u96 96),Z1491,Z1491⟩,⟨Z2360,Z6030,Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z7156,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z173,Z3593,Z7650,Z173⟩,⟨Z922,(R Z4795 u86 86),Z922,Z922⟩,⟨(R u102 Z1959 102),(R Z5402 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2622 113),Z6544,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z383,Z3794,(R (R Z7807 u58 58) u122 122),Z383⟩,⟨(R u24 Z1135 24),(R (R Z4941 u86 86) u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2112,(R Z5661 u96 96),Z2112,Z2112⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4148 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,Z5097,Z1364,Z1364⟩,⟨Z2261,Z5831,Z2261,Z2261⟩,⟨Z3107,(R (R Z6981 u58 58) u122 122),Z3107,Z3107⟩⟩,⟨⟨Z697,(R (R Z4564 u36 36) u100 100),Z697,Z697⟩,⟨Z1520,(R Z5266 u96 96),Z1520,Z1520⟩,⟨Z2386,Z6124,Z2386,Z2386⟩,⟨Z3319,Z7338,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z7350,(R u1 Z4 1)⟩,⟨Z708,(R (R Z4584 u36 36) u100 100),Z708,Z708⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5274 u36 36) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u102 Z2391 102),Z6152,(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨Z184,Z3615,Z7668,Z184⟩,⟨Z948,(R Z4802 u96 96),Z948,Z948⟩,⟨(R u102 Z1964 102),(R Z5411 u86 86),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2634 113),(R (R Z6567 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z397,Z3811,Z7818,Z397⟩,⟨Z1171,(R Z4950 u86 86),Z1171,Z1171⟩,⟨Z2121,Z5699,Z2121,Z2121⟩,⟨(R u127 Z2846 127),Z6775,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z562,Z4172,Z562,Z562⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨Z2272,Z5839,Z2272,Z2272⟩,⟨(R Z3122 u128 128),Z6988,(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z7432,(R u65 Z30 65)⟩,⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5325 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2477,Z6314,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7694,(R u65 Z227 65)⟩,⟨Z980,(R Z4858 u96 96),Z980,Z980⟩,⟨Z1983,(R Z5462 u96 96),Z1983,Z1983⟩,⟨Z2686,(R (R Z6625 u58 58) u122 122),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7850 u58 58) u122 122),(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),(R Z5008 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2147,(R Z5734 u96 96),Z2147,Z2147⟩,⟨Z2880,Z6832,Z2880,Z2880⟩⟩,⟨⟨Z600,(R Z4296 u86 86),Z600,Z600⟩,⟨Z1414,(R (R Z5152 u36 36) u100 100),Z1414,Z1414⟩,⟨Z2303,Z5865,Z2303,Z2303⟩,⟨Z3177,(R (R Z7035 u58 58) u122 122),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z7573,(R u65 Z68 65)⟩,⟨(R u79 Z757 79),Z4747,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5361 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2524 49),(R (R Z6448 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,Z3703,Z7723,Z284⟩,⟨Z1023,Z4895,Z1023,Z1023⟩,⟨Z2050,Z5499,Z2050,Z2050⟩,⟨(R u113 Z2731 113),(R (R Z6672 u58 58) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4000,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1259 u26 26),Z5047,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2184,(R (R Z5768 u36 36) u100 100),Z2184,Z2184⟩,⟨(R u113 Z2955 113),Z6878,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z617,(R (R Z4432 u36 36) u100 100),Z617,Z617⟩,⟨Z1456,Z5191,Z1456,Z1456⟩,⟨Z2343,Z5998,Z2343,Z2343⟩,⟨(R Z3227 u128 128),Z7121,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3546,Z7633,Z139⟩,⟨(R u79 Z791 79),(R (R Z4774 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2568 113),Z6508,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R (R Z7767 u58 58) u122 122),(R u79 Z343 79)⟩,⟨Z1085,Z4920,Z1085,Z1085⟩,⟨Z2083,(R (R Z5613 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2781,Z6713,Z2781,Z2781⟩⟩,⟨⟨(R u90 Z505 90),Z4092,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2241,(R (R Z5786 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6934,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4508,Z671,Z671⟩,⟨Z1499,Z5221,Z1499,Z1499⟩,⟨(R Z2370 u38 38),Z6066,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3266 63),Z7165,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R Z7376 u58 58) u122 122),(R u1 Z8 1)⟩,⟨Z715,Z4632,Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5299,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2397,(R (R Z6167 u58 58) u122 122),Z2397,Z2397⟩⟩,⟨⟨(R Z191 u100 100),Z3620,(R (R Z7672 u58 58) u122 122),(R Z191 u100 100)⟩,⟨Z952,(R (R Z4828 u36 36) u100 100),Z952,Z952⟩,⟨(R u102 Z1968 102),(R Z5415 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2647,Z6576,Z2647,Z2647⟩⟩,⟨⟨(R Z403 u88 88),Z3823,Z7828,(R Z403 u88 88)⟩,⟨(R Z1179 u88 88),Z4960,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2130,Z2130⟩,⟨(R u127 Z2852 127),Z6791,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z580,Z4188,Z580,Z580⟩,⟨Z1392,Z5135,Z1392,Z1392⟩,⟨Z2280,Z5845,Z2280,Z2280⟩,⟨(R u63 Z3128 63),Z6992,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z7440,(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1712,Z1712⟩,⟨Z2498,Z6336,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z239 65),Z3666,Z7703,(R u65 Z239 65)⟩,⟨Z990,(R (R Z4864 u36 36) u100 100),Z990,Z990⟩,⟨Z2002,(R (R Z5469 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2695,Z6636,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1196 24),(R (R Z5013 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2159 u58 58),(R Z5743 u96 96),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2897,(R (R Z6838 u58 58) u122 122),Z2897,Z2897⟩⟩,⟨⟨Z605,(R Z4308 u86 86),Z605,Z605⟩,⟨Z1428,(R (R Z5156 u36 36) u100 100),Z1428,Z1428⟩,⟨Z2315,Z5872,Z2315,Z2315⟩,⟨Z3192,(R (R Z7067 u58 58) u122 122),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R (R Z7596 u58 58) u122 122),Z88⟩,⟨(R u15 Z761 15),(R Z4752 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),(R (R Z5366 u86 86) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2528 113),Z6466,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3718,(R (R Z7729 u58 58) u122 122),(R Z294 u86 86)⟩,⟨Z1063,Z4899,Z1063,Z1063⟩,⟨(R Z2054 u38 38),Z5505,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6687 u58 58) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4024,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1265 90),Z5052,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2188 u122 122),(R (R Z5772 u36 36) u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3018,(R (R Z6883 u58 58) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4452,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,(R (R Z5197 u86 86) u96 96),Z1469,Z1469⟩,⟨Z2348,Z6012,Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7131,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z162,Z3557,Z7637,Z162⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4787 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1952 102),(R Z5393 u86 86),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6531 u58 58) u122 122),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z353,Z3761,(R (R Z7786 u58 58) u122 122),Z353⟩,⟨(R u24 Z1092 24),(R (R Z4927 u36 36) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2095,Z5644,Z2095,Z2095⟩,⟨(R u102 Z2791 102),Z6726,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z519 15),Z4108,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5083 u86 86),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2246,Z5820,Z2246,Z2246⟩,⟨Z3091,Z6961,Z3091,Z3091⟩⟩,⟨⟨Z689,(R Z4532 u96 96),Z689,Z689⟩,⟨Z1504,Z5245,Z1504,Z1504⟩,⟨(R u102 Z2379 102),Z6084,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3270 63),(R (R Z7169 u58 58) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R (R Z7387 u58 58) u122 122),(R u65 Z19 65)⟩,⟨Z719,Z4660,Z719,Z719⟩,⟨(R u24 Z1617 24),(R Z5314 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6290 u58 58) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,Z7679,(R u1 Z195 1)⟩,⟨(R Z967 u81 81),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1972 102),(R Z5443 u96 96),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2670 u36 36),(R (R Z6598 u58 58) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R (R Z7836 u58 58) u122 122),(R u1 Z408 1)⟩,⟨(R u24 Z1184 24),(R Z4980 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2135,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2135,Z2135⟩,⟨(R u24 Z2866 24),Z6819,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z587,Z4240,Z587,Z587⟩,⟨Z1400,(R Z5141 u96 96),Z1400,Z1400⟩,⟨(R Z2289 u100 100),Z5849,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3153 127),Z7018,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R (R Z7452 u58 58) u122 122),(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4724,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),(R Z5350 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2504 u128 128),(R (R Z6348 u58 58) u122 122),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z269 u38 38),Z3689,(R (R Z7711 u58 58) u122 122),(R Z269 u38 38)⟩,⟨Z1004,Z4880,Z1004,Z1004⟩,⟨Z2025,Z5484,Z2025,Z2025⟩,⟨(R Z2699 u100 100),Z6646,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,⟨(R u24 Z1200 24),(R (R Z5018 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2167,(R Z5749 u96 96),Z2167,Z2167⟩,⟨(R (R Z2910 u88 88) u128 128),Z6865,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4332 u36 36) u100 100),Z609,Z609⟩,⟨(R u90 Z1435 90),Z5170,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2327,Z5960,Z2327,Z2327⟩,⟨Z3201,(R (R Z7081 u58 58) u122 122),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,Z7614,(R u65 Z115 65)⟩,⟨(R u15 Z765 15),Z4763,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R (R Z5370 u86 86) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2534 113),Z6476,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3727,(R (R Z7740 u58 58) u122 122),(R u15 Z318 15)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4903,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u102 Z2060 102),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2750,(R (R Z6700 u58 58) u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u90 Z497 90),Z4040,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1274,(R Z5057 u86 86),Z1274,Z1274⟩,⟨Z2214,(R (R Z5777 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u63 Z3037 63),Z6894,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R Z5205 u86 86),Z1481,Z1481⟩,⟨Z2354,(R (R Z6026 u58 58) u122 122),Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R (R Z7151 u58 58) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3578,Z7641,(R Z166 u36 36)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4792 u86 86),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u102 Z1956 102),(R Z5399 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2598 49),Z6538,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3765,(R (R Z7796 u58 58) u122 122),(R u24 Z369 24)⟩,⟨(R u24 Z1130 24),(R Z4937 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2108,(R Z5656 u96 96),Z2108,Z2108⟩,⟨Z2806,Z6737,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z543 79),(R Z4128 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1349,(R Z5087 u86 86),Z1349,Z1349⟩,⟨Z2254,Z5826,Z2254,Z2254⟩,⟨(R Z3097 u58 58),Z6977,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z694,(R Z4548 u96 96),Z694,Z694⟩,⟨Z1514,(R Z5263 u96 96),Z1514,Z1514⟩,⟨(R u102 Z2383 102),(R (R Z6099 u58 58) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3274 63),(R (R Z7331 u58 58) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R (R Z7397 u58 58) u122 122),(R u65 Z24 65)⟩,⟨Z723,Z4676,Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5319 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6300,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3644,Z7685,(R u1 Z213 1)⟩,⟨(R u24 Z976 24),(R Z4854 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1976 102),(R Z5457 u96 96),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2678,Z6604,Z2678,Z2678⟩⟩,⟨⟨Z429,Z3863,(R (R Z7845 u58 58) u122 122),Z429⟩,⟨(R u24 Z1188 24),(R Z4991 u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2140,(R Z5725 u96 96),Z2140,Z2140⟩,⟨(R u24 Z2874 24),Z6826,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z593,(R (R Z4272 u86 86) u96 96),Z593,Z593⟩,⟨Z1404,(R Z5146 u96 96),Z1404,Z1404⟩,⟨(R Z2293 u100 100),Z5858,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3164 127),Z7027,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3456,Z7470,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z752 79),Z4738,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R Z5356 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2513 49),Z6432,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3694,Z7716,(R Z273 u38 38)⟩,⟨(R u82 Z1011 82),Z4888,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2030,Z5493,Z2030,Z2030⟩,⟨(R u49 Z2706 49),Z6656,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z481,Z3966,Z481,Z481⟩,⟨(R u24 Z1206 24),Z5034,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2175,(R (R Z5763 u36 36) u100 100),Z2175,Z2175⟩,⟨(R u49 Z2932 49),(R (R Z6873 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z613,Z4356,Z613,Z613⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨Z3223,Z7114,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R (R Z7626 u58 58) u122 122),(R u65 Z126 65)⟩,⟨(R u79 Z785 79),Z4767,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2541,(R (R Z6491 u58 58) u122 122),Z2541,Z2541⟩⟩,⟨⟨(R u79 Z334 79),Z3739,(R (R Z7753 u58 58) u122 122),(R u79 Z334 79)⟩,⟨(R u24 Z1078 24),Z4916,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2071 102),(R Z5604 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2776 u38 38),(R (R Z6708 u58 58) u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u90 Z501 90),Z4072,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1315 90),(R Z5073 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2236,(R (R Z5782 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6921,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R (R Z5212 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2361,Z6042,Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R (R Z7157 u58 58) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z175,Z3595,(R (R Z7651 u58 58) u122 122),Z175⟩,⟨Z934,(R Z4796 u86 86),Z934,Z934⟩,⟨(R u102 Z1960 102),(R Z5404 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2623 113),Z6556,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z386,Z3795,(R (R Z7811 u58 58) u122 122),Z386⟩,⟨(R u24 Z1136 24),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2113,(R Z5662 u96 96),Z2113,Z2113⟩,⟨(R u127 Z2834 127),(R (R Z6747 u58 58) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4152 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,Z5099,Z1366,Z1366⟩,⟨(R Z2264 u36 36),Z5833,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3117,Z6982,Z3117,Z3117⟩⟩,⟨⟨Z702,(R (R Z4568 u36 36) u100 100),Z702,Z702⟩,⟨(R u90 Z1532 90),(R Z5267 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2387,Z6132,Z2387,Z2387⟩,⟨Z3320,Z7340,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z7351,(R u1 Z5 1)⟩,⟨Z710,(R (R Z4588 u36 36) u100 100),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5275 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2392 102),Z6158,(R u102 Z2392 102),(R u102 Z2392 102)⟩⟩,⟨⟨Z188,Z3616,Z7669,Z188⟩,⟨Z949,(R (R Z4803 u36 36) u100 100),Z949,Z949⟩,⟨(R u102 Z1965 102),(R Z5412 u86 86),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2635 113),(R (R Z6568 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3813,(R (R Z7822 u58 58) u122 122),(R Z400 u88 88)⟩,⟨Z1174,(R Z4951 u86 86),Z1174,Z1174⟩,⟨Z2122,Z5702,Z2122,Z2122⟩,⟨(R u127 Z2847 127),(R (R Z6778 u58 58) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z565,Z4176,Z565,Z565⟩,⟨Z1388,(R Z5127 u96 96),Z1388,Z1388⟩,⟨Z2274,Z5840,Z2274,Z2274⟩,⟨(R (R Z3123 u122 122) u128 128),Z6989,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7434,(R u65 Z32 65)⟩,⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,Z6318,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z7695,(R u65 Z232 65)⟩,⟨(R u24 Z987 24),(R (R Z4860 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1989,(R Z5463 u96 96),Z1989,Z1989⟩,⟨Z2688,(R (R Z6627 u58 58) u122 122),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7851 u58 58) u122 122),(R u65 Z446 65)⟩,⟨(R u24 Z1193 24),(R Z5009 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2149,(R Z5737 u96 96),Z2149,Z2149⟩,⟨Z2886,Z6835,Z2886,Z2886⟩⟩,⟨⟨Z601,(R Z4300 u86 86),Z601,Z601⟩,⟨(R u90 Z1422 90),(R (R Z5153 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2304,Z5867,Z2304,Z2304⟩,⟨Z3185,(R (R Z7036 u58 58) u122 122),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3465,(R (R Z7577 u58 58) u122 122),(R u82 (R u65 Z69 65) 82)⟩,⟨Z758,Z4748,Z758,Z758⟩,⟨Z1809,(R Z5362 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2525 113),Z6458,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3708,Z7724,(R u102 Z286 102)⟩,⟨Z1025,Z4896,Z1025,Z1025⟩,⟨(R (R Z2051 u36 36) u38 38),Z5502,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z6684,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,⟨(R Z1260 u26 26),Z5048,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2185 u122 122),(R (R Z5769 u36 36) u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u113 Z2956 113),(R (R Z6880 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,Z4440,Z618,Z618⟩,⟨Z1465,(R Z5193 u86 86),Z1465,Z1465⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨(R (R Z3229 u122 122) u128 128),Z7123,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z7634,Z141⟩,⟨(R u79 Z793 79),Z4781,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2570 113),Z6512,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R (R Z7768 u58 58) u122 122),(R u79 Z344 79)⟩,⟨Z1086,(R Z4921 u86 86),Z1086,Z1086⟩,⟨Z2084,(R (R Z5614 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u102 Z2782 102),Z6719,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5080 u86 86),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2242,(R (R Z5787 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6935,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,Z4512,Z676,Z676⟩,⟨Z1500,(R Z5236 u96 96),Z1500,Z1500⟩,⟨(R u102 Z2376 102),Z6070,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3267 63),(R (R Z7166 u58 58) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7379,(R u1 Z9 1)⟩,⟨Z716,Z4636,Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5308,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6168 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z192 u100 100),Z3632,Z7674,(R Z192 u100 100)⟩,⟨(R Z964 u81 81),Z4835,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1969 102),(R Z5416 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2665,Z6590,Z2665,Z2665⟩⟩,⟨⟨(R Z404 u88 88),Z3829,(R (R Z7829 u58 58) u122 122),(R Z404 u88 88)⟩,⟨(R Z1180 u88 88),Z4962,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2131,Z2131⟩,⟨Z2855,Z6811,Z2855,Z2855⟩⟩,⟨⟨Z581,(R Z4192 u86 86),Z581,Z581⟩,⟨Z1393,Z5136,Z1393,Z1393⟩,⟨Z2281,Z5846,Z2281,Z2281⟩,⟨(R u63 Z3140 63),(R (R Z7000 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z7441,(R u1 Z37 1)⟩,⟨(R u79 Z745 79),Z4712,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5345 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2501 u128 128),Z6338,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z244,Z3670,(R (R Z7704 u58 58) u122 122),Z244⟩,⟨(R u82 Z998 82),(R (R Z4865 u36 36) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2009,(R (R Z5470 u36 36) u100 100),Z2009,Z2009⟩,⟨(R Z2696 u100 100),Z6638,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1197 24),(R (R Z5014 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2163,(R Z5746 u96 96),Z2163,Z2163⟩,⟨(R Z2906 u128 128),(R (R Z6847 u58 58) u122 122),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z606,(R Z4312 u86 86),Z606,Z606⟩,⟨Z1429,Z5167,Z1429,Z1429⟩,⟨Z2318,Z5954,Z2318,Z2318⟩,⟨Z3197,Z7071,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R (R Z7604 u58 58) u122 122),(R u1 Z91 1)⟩,⟨(R u15 Z762 15),(R Z4757 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R (R Z5367 u86 86) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2530 113),Z6468,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z300,Z3719,Z7730,Z300⟩,⟨Z1064,Z4900,Z1064,Z1064⟩,⟨(R (R Z2056 u36 36) u38 38),Z5507,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z6688 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z492,Z4028,Z492,Z492⟩,⟨(R u90 Z1267 90),Z5053,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2189,(R (R Z5774 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z643,Z4456,Z643,Z643⟩,⟨Z1470,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1470,Z1470⟩,⟨Z2349,Z6014,Z2349,Z2349⟩,⟨(R u127 Z3253 127),Z7133,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3559,Z7638,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4788 u86 86) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1953 102),(R Z5394 u86 86),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6532 u58 58) u122 122),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3762,(R (R Z7790 u58 58) u122 122),(R u24 Z356 24)⟩,⟨Z1096,Z4933,Z1096,Z1096⟩,⟨Z2096,Z5647,Z2096,Z2096⟩,⟨(R u102 Z2793 102),Z6727,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z524 15),Z4112,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5084 u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2248,Z5822,Z2248,Z2248⟩,⟨(R Z3094 u58 58),(R (R Z6970 u58 58) u122 122),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z690,(R Z4536 u96 96),Z690,Z690⟩,⟨Z1508,(R Z5247 u96 96),Z1508,Z1508⟩,⟨Z2380,Z6090,Z2380,Z2380⟩,⟨(R u63 Z3271 63),Z7170,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,Z7389,(R u65 Z20 65)⟩,⟨Z720,Z4661,Z720,Z720⟩,⟨(R u24 Z1624 24),(R Z5315 u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6291 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,Z7680,(R u1 Z200 1)⟩,⟨(R Z969 u81 81),(R Z4851 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1973 102),Z5450,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2671 u36 36),(R (R Z6599 u58 58) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R (R Z7839 u58 58) u122 122),(R u1 Z414 1)⟩,⟨(R u24 Z1185 24),(R (R Z4981 u36 36) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2136,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2136,Z2136⟩,⟨Z2870,Z6821,Z2870,Z2870⟩⟩,⟨⟨Z588,(R Z4256 u86 86),Z588,Z588⟩,⟨Z1401,(R Z5143 u96 96),Z1401,Z1401⟩,⟨(R Z2290 u100 100),Z5851,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u127 Z3154 127),Z7020,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3443,Z7456,(R u1 Z44 1)⟩,⟨(R u79 Z749 79),Z4728,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1755 102),(R Z5351 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2505 u128 128),Z6404,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z270 u38 38),Z3690,Z7713,(R Z270 u38 38)⟩,⟨Z1005,Z4881,Z1005,Z1005⟩,⟨Z2027,Z5489,Z2027,Z2027⟩,⟨Z2700,(R (R Z6649 u58 58) u122 122),Z2700,Z2700⟩⟩,⟨⟨Z470,Z3883,Z470,Z470⟩,⟨(R u24 Z1201 24),(R (R Z5019 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2169,(R Z5750 u96 96),Z2169,Z2169⟩,⟨(R (R Z2911 u88 88) u128 128),Z6866,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z610,Z4344,Z610,Z610⟩,⟨(R u90 Z1436 90),Z5173,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2328,Z5970,Z2328,Z2328⟩,⟨(R Z3203 u58 58),(R (R Z7106 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,Z7616,(R u65 Z116 65)⟩,⟨(R u15 Z766 15),Z4764,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R (R Z5371 u86 86) u96 96),Z1886,Z1886⟩,⟨(R u113 Z2535 113),Z6482,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3729,Z7746,(R u15 Z320 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4905 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2065,(R Z5601 u96 96),Z2065,Z2065⟩,⟨Z2753,Z6702,Z2753,Z2753⟩⟩,⟨⟨Z498,Z4048,Z498,Z498⟩,⟨Z1277,(R Z5062 u96 96),Z1277,Z1277⟩,⟨Z2217,(R (R Z5779 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3045 127),Z6896,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4472 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,(R Z5206 u86 86),Z1482,Z1482⟩,⟨Z2355,(R (R Z6027 u58 58) u122 122),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7154,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3579,(R (R Z7642 u58 58) u122 122),(R Z167 u36 36)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4793 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1957 102),(R Z5400 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2610 49),Z6540,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3767,Z7798,(R u24 Z372 24)⟩,⟨(R u24 Z1132 24),(R Z4939 u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2109,(R Z5659 u96 96),Z2109,Z2109⟩,⟨(R u63 Z2814 63),Z6744,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4140,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1350,(R Z5091 u96 96),Z1350,Z1350⟩,⟨Z2255,Z5828,Z2255,Z2255⟩,⟨Z3105,Z6978,Z3105,Z3105⟩⟩,⟨⟨Z695,(R Z4552 u96 96),Z695,Z695⟩,⟨Z1515,(R Z5264 u96 96),Z1515,Z1515⟩,⟨Z2384,(R (R Z6100 u58 58) u122 122),Z2384,Z2384⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R (R Z7422 u58 58) u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z4680,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5320 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2454,Z6308,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z221 65),Z3645,(R (R Z7686 u58 58) u122 122),(R u65 Z221 65)⟩,⟨(R u24 Z977 24),(R Z4855 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1977,(R Z5459 u96 96),Z1977,Z1977⟩,⟨Z2680,Z6618,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R (R Z7847 u58 58) u122 122),(R u65 Z434 65)⟩,⟨(R u24 Z1189 24),Z4999,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2141,(R Z5728 u96 96),Z2141,Z2141⟩,⟨(R u24 Z2875 24),Z6827,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z594,(R (R (R Z4276 u36 36) u86 86) u100 100),Z594,Z594⟩,⟨Z1411,(R Z5147 u96 96),Z1411,Z1411⟩,⟨(R Z2294 u100 100),Z5859,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u127 Z3165 127),(R (R Z7030 u58 58) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z7472,(R u65 Z65 65)⟩,⟨(R u79 Z753 79),(R Z4740 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R Z5357 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2514 49),(R (R Z6445 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z275,Z3696,(R (R Z7717 u58 58) u122 122),Z275⟩,⟨(R u82 Z1012 82),Z4890,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2038,Z5494,Z2038,Z2038⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3976,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u24 Z1207 24),Z5043,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2177,(R (R Z5764 u36 36) u100 100),Z2177,Z2177⟩,⟨(R Z2935 u58 58),Z6875,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨Z614,Z4360,Z614,Z614⟩,⟨Z1452,Z5186,Z1452,Z1452⟩,⟨Z2340,Z5992,Z2340,Z2340⟩,⟨(R (R Z3224 u122 122) u128 128),Z7116,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R (R Z7629 u58 58) u122 122),(R u65 Z127 65)⟩,⟨(R u79 Z786 79),(R Z4768 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2542 49),(R (R Z6492 u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3742,(R (R Z7758 u58 58) u122 122),(R u79 Z335 79)⟩,⟨(R u24 Z1079 24),Z4917,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2072 102),(R Z5605 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2777 u38 38),(R (R Z6710 u58 58) u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u90 Z502 90),Z4076,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5075 u86 86),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2237,(R (R Z5783 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6922,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5215,Z1495,Z1495⟩,⟨Z2364,Z6054,Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z7159,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z178,Z3596,Z7655,Z178⟩,⟨Z939,(R Z4797 u86 86),Z939,Z939⟩,⟨(R u102 Z1961 102),(R Z5407 u86 86),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2624 113),Z6558,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z390,Z3799,(R (R Z7814 u58 58) u122 122),Z390⟩,⟨Z1155,(R Z4945 u86 86),Z1155,Z1155⟩,⟨Z2115,(R (R Z5670 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u127 Z2837 127),Z6767,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨(R Z2267 u36 36),Z5834,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6983,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z703,(R (R Z4572 u36 36) u100 100),Z703,Z703⟩,⟨(R u90 Z1533 90),(R (R Z5270 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2388 102),Z6134,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3321,Z7341,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R (R Z7352 u58 58) u122 122),(R u1 Z6 1)⟩,⟨Z711,Z4624,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5276 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2393,(R (R Z6165 u58 58) u122 122),Z2393,Z2393⟩⟩,⟨⟨(R Z189 u100 100),Z3618,Z7670,(R Z189 u100 100)⟩,⟨Z950,Z4810,Z950,Z950⟩,⟨(R u102 Z1966 102),(R Z5413 u86 86),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2636 113),Z6570,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z401,Z3816,(R (R Z7826 u58 58) u122 122),Z401⟩,⟨(R Z1176 u88 88),(R Z4955 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,Z5704,Z2125,Z2125⟩,⟨(R u127 Z2849 127),Z6782,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z573,Z4180,Z573,Z573⟩,⟨Z1389,(R (R Z5128 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2275,Z5843,Z2275,Z2275⟩,⟨Z3124,Z6990,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3417,Z7437,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2479,Z6320,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R (R Z7696 u58 58) u122 122),(R u65 Z237 65)⟩,⟨(R u24 Z988 24),(R (R Z4861 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1990,(R (R Z5466 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2691,(R (R Z6628 u58 58) u122 122),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R Z7852 u58 58) u122 122),(R u65 Z447 65)⟩,⟨(R u24 Z1194 24),(R Z5010 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2151,(R Z5739 u96 96),Z2151,Z2151⟩,⟨Z2888,Z6836,Z2888,Z2888⟩⟩,⟨⟨Z602,(R Z4303 u86 86),Z602,Z602⟩,⟨(R u90 Z1423 90),(R (R Z5154 u36 36) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2312,Z5869,Z2312,Z2312⟩,⟨Z3186,Z7057,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z7585,(R u65 Z70 65)⟩,⟨(R u15 Z759 15),Z4749,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2526 113),Z6460,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3710,(R (R Z7726 u58 58) u122 122),(R u102 Z288 102)⟩,⟨Z1046,Z4897,Z1046,Z1046⟩,⟨(R (R Z2052 u36 36) u38 38),Z5503,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z6685 u58 58) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4008 u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1262 90),Z5050,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2186 u122 122),(R (R Z5770 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u113 Z2958 113),Z6881,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4444,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1466,(R Z5195 u86 86),Z1466,Z1466⟩,⟨Z2345,Z6002,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7125,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z146,Z3551,Z7635,Z146⟩,⟨(R Z810 u96 96),(R Z4784 u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1923,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1923,Z1923⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6516,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R (R Z7775 u58 58) u122 122),(R u79 Z346 79)⟩,⟨(R u24 Z1090 24),Z4924,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2089,(R (R Z5615 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u102 Z2787 102),Z6720,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,⟨(R u90 Z1326 90),(R Z5081 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2243,(R (R Z5788 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3068,Z6941,Z3068,Z3068⟩⟩,⟨⟨Z681,(R (R (R Z4516 u36 36) u96 96) u100 100),Z681,Z681⟩,⟨Z1502,(R (R Z5237 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2377,Z6074,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z7167,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z7381,(R u1 Z12 1)⟩,⟨Z717,Z4648,Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5310,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6256,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z193 u100 100),Z3633,(R (R Z7677 u58 58) u122 122),(R Z193 u100 100)⟩,⟨(R Z965 u81 81),Z4836,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1970 102),(R Z5417 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2668 u36 36),Z6594,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z405 u88 88),Z3830,(R (R Z7831 u58 58) u122 122),(R Z405 u88 88)⟩,⟨Z1181,Z4963,Z1181,Z1181⟩,⟨Z2133,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2133,Z2133⟩,⟨Z2859,(R (R Z6817 u58 58) u122 122),Z2859,Z2859⟩⟩,⟨⟨Z582,(R Z4212 u96 96),Z582,Z582⟩,⟨Z1394,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1394,Z1394⟩,⟨Z2284,Z5847,Z2284,Z2284⟩,⟨(R u127 Z3151 127),(R (R Z7008 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7442,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4716,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5348 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2502,Z6342,Z2502,Z2502⟩⟩,⟨⟨Z247,Z3680,Z7707,Z247⟩,⟨(R u82 Z999 82),(R (R Z4866 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2015,(R (R Z5471 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2697 u100 100),Z6640,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R u24 Z1198 24),(R (R Z5015 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2164,(R Z5747 u96 96),Z2164,Z2164⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6862 u58 58) u122 122),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z607,Z4320,Z607,Z607⟩,⟨Z1430,Z5168,Z1430,Z1430⟩,⟨Z2319,Z5956,Z2319,Z2319⟩,⟨(R Z3198 u58 58),Z7075,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R (R Z7611 u58 58) u122 122),(R u1 Z92 1)⟩,⟨(R u15 Z763 15),(R (R Z4758 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R (R Z5368 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2531 113),Z6473,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,(R (R Z7731 u58 58) u122 122),(R u15 Z309 15)⟩,⟨Z1065,Z4901,Z1065,Z1065⟩,⟨(R u102 Z2058 102),(R Z5587 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2744 113),(R (R Z6697 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4032,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1268 90),Z5054,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2191,(R (R Z5775 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6890,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4460,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R Z5201 u86 86),Z1471,Z1471⟩,⟨Z2351,Z6018,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R Z7136 u58 58) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3572,Z7639,(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u102 Z1954 102),(R Z5397 u86 86),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2594,Z6534,Z2594,Z2594⟩⟩,⟨⟨(R u24 Z365 24),Z3763,(R (R Z7793 u58 58) u122 122),(R u24 Z365 24)⟩,⟨(R Z1101 u18 18),Z4934,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2104,Z5650,Z2104,Z2104⟩,⟨(R u102 Z2796 102),Z6728,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z531 15),Z4116,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1341,(R Z5085 u86 86),Z1341,Z1341⟩,⟨Z2249,Z5823,Z2249,Z2249⟩,⟨(R Z3095 u58 58),Z6971,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z691,(R Z4540 u96 96),Z691,Z691⟩,⟨Z1509,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1509,Z1509⟩,⟨Z2381,Z6094,Z2381,Z2381⟩,⟨(R u63 Z3272 63),(R (R Z7171 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7392,(R u65 Z21 65)⟩,⟨Z721,Z4664,Z721,Z721⟩,⟨Z1629,(R (R Z5316 u86 86) u96 96),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6292 u58 58) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R (R Z7681 u58 58) u122 122),(R u1 Z201 1)⟩,⟨Z970,(R Z4852 u96 96),Z970,Z970⟩,⟨(R u102 Z1974 102),Z5451,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2672 u36 36),(R (R Z6600 u58 58) u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R (R Z7841 u58 58) u122 122),(R u1 Z415 1)⟩,⟨(R u24 Z1186 24),Z4988,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2137,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2137,Z2137⟩,⟨Z2871,Z6822,Z2871,Z2871⟩⟩,⟨⟨Z590,(R Z4264 u86 86),Z590,Z590⟩,⟨Z1402,(R Z5144 u96 96),Z1402,Z1402⟩,⟨Z2291,Z5854,Z2291,Z2291⟩,⟨(R u127 Z3162 127),(R (R Z7021 u58 58) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z7463,(R u65 Z62 65)⟩,⟨(R u79 Z750 79),(R Z4735 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1756 102),(R (R Z5352 u86 86) u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2509 49),Z6406,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3691,Z7714,(R Z271 u38 38)⟩,⟨Z1006,Z4882,Z1006,Z1006⟩,⟨Z2028,Z5490,Z2028,Z2028⟩,⟨(R u49 Z2701 49),(R (R Z6651 u58 58) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,⟨(R u24 Z1202 24),(R (R Z5020 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2171,(R Z5751 u96 96),Z2171,Z2171⟩,⟨Z2912,Z6867,Z2912,Z2912⟩⟩,⟨⟨Z611,Z4348,Z611,Z611⟩,⟨Z1440,Z5174,Z1440,Z1440⟩,⟨Z2329,Z5980,Z2329,Z2329⟩,⟨Z3211,Z7107,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R (R Z7617 u58 58) u122 122),(R u65 Z117 65)⟩,⟨(R u15 Z767 15),Z4765,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R (R Z5372 u86 86) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2537 113),Z6486,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R (R Z7747 u58 58) u122 122),(R u79 Z328 79)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4908,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2066,(R Z5602 u96 96),Z2066,Z2066⟩,⟨Z2768,(R (R Z6706 u58 58) u122 122),Z2768,Z2768⟩⟩,⟨⟨(R u90 Z499 90),Z4052,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1280,(R (R Z5063 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2218,(R (R Z5780 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3049 127),Z6898,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4476 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z5207 u86 86),Z1490,Z1490⟩,⟨Z2358,(R (R Z6028 u58 58) u122 122),Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z7155,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z172,Z3589,Z7647,Z172⟩,⟨Z917,(R Z4794 u86 86),Z917,Z917⟩,⟨(R u102 Z1958 102),(R Z5401 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2621 113),Z6542,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z380,Z3793,(R (R Z7802 u58 58) u122 122),Z380⟩,⟨(R u24 Z1133 24),(R Z4940 u86 86),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2110,(R Z5660 u96 96),Z2110,Z2110⟩,⟨(R u63 Z2820 63),Z6745,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4144,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1363,(R (R Z5092 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2258,Z5829,Z2258,Z2258⟩,⟨Z3106,Z6980,Z3106,Z3106⟩⟩,⟨⟨Z696,(R (R Z4560 u36 36) u100 100),Z696,Z696⟩,⟨Z1516,(R Z5265 u96 96),Z1516,Z1516⟩,⟨(R u102 Z2385 102),Z6112,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3318,Z7335,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,Z7423,(R u65 Z27 65)⟩,⟨(R u15 Z727 15),Z4681,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5323 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2465,Z6310,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z225 65),Z3647,(R (R Z7687 u58 58) u122 122),(R u65 Z225 65)⟩,⟨Z978,(R Z4856 u96 96),Z978,Z978⟩,⟨Z1978,(R Z5460 u96 96),Z1978,Z1978⟩,⟨Z2682,Z6622,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R (R Z7848 u58 58) u122 122),(R u65 Z437 65)⟩,⟨(R u24 Z1190 24),Z5001,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2143,(R Z5731 u96 96),Z2143,Z2143⟩,⟨(R u24 Z2877 24),(R (R Z6828 u58 58) u122 122),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z595,(R Z4288 u86 86),Z595,Z595⟩,⟨Z1412,(R (R Z5149 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7031,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z7487 u58 58) u122 122),(R u65 Z66 65)⟩,⟨(R u79 Z754 79),(R (R Z4741 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z5359 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2515 49),(R (R Z6446 u58 58) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3697,Z7720,(R u102 Z277 102)⟩,⟨Z1016,Z4892,Z1016,Z1016⟩,⟨Z2039,Z5495,Z2039,Z2039⟩,⟨(R u49 Z2719 49),(R (R Z6669 u58 58) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3988 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u24 Z1208 24),Z5044,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2180,(R (R Z5765 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u113 Z2952 113),Z6876,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z615,Z4424,Z615,Z615⟩,⟨Z1454,Z5187,Z1454,Z1454⟩,⟨Z2341,Z5994,Z2341,Z2341⟩,⟨(R (R Z3225 u122 122) u128 128),(R (R Z7117 u58 58) u122 122),(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3534,(R (R Z7631 u58 58) u122 122),(R u65 Z128 65)⟩,⟨(R u79 Z788 79),Z4769,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2544 49),Z6496,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3745,(R (R Z7762 u58 58) u122 122),(R u79 Z340 79)⟩,⟨(R u24 Z1080 24),Z4918,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2076,(R Z5606 u96 96),Z2076,Z2076⟩,⟨(R Z2778 u38 38),(R (R Z6711 u58 58) u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z503,(R Z4080 u96 96),Z503,Z503⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5076 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2238,(R (R Z5784 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6923,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4500,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z5218,Z1496,Z1496⟩,⟨Z2367,Z6056,Z2367,Z2367⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7162 u58 58) u122 122),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨Z179,Z3613,Z7662,Z179⟩,⟨Z940,(R Z4798 u86 86),Z940,Z940⟩,⟨(R u102 Z1962 102),(R Z5408 u86 86),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2632 113),Z6562,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z392,Z3800,(R (R Z7816 u58 58) u122 122),Z392⟩,⟨Z1167,(R Z4948 u86 86),Z1167,Z1167⟩,⟨Z2116,(R (R Z5671 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u127 Z2840 127),Z6768,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,(R Z5116 u96 96),Z1375,Z1375⟩,⟨Z2269,Z5835,Z2269,Z2269⟩,⟨(R (R Z3119 u122 122) u128 128),Z6985,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z704,(R (R Z4576 u36 36) u100 100),Z704,Z704⟩,⟨Z1536,(R (R Z5271 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u102 Z2389 102),Z6140,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3322,Z7343,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32826 ok32826)
