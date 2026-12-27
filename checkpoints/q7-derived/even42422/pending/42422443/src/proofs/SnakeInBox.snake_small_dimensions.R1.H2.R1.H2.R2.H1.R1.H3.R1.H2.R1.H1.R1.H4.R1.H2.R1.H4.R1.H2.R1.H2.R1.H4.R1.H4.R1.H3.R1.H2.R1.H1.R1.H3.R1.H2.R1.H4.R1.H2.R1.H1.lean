import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s38349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 7305793433487435923464) (lf 57349)) (node (lf 14698111115) (lf 100059182333987) (lf 9002947964452679057476) (lf 14698111115)) (node (lf 1026937276495052932) (lf 13825065000) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 1098953083654496264) (lf 876645) (lf 876645))) (node (node (lf 79791760605869320014209030) (lf 17249018081) (lf 9003056020057410568204) (lf 79791760605869320014209030)) (node (lf 1319057) (lf 9150404794865009737744) (lf 1319057) (lf 1319057)) (node (lf 8781650092566125265038) (lf 7896134299634698403884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 108807456308923179341512744) (lf 1044957720237375526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892968591) (lf 3326251) (lf 990883183661023270) (lf 13892968591)) (node (lf 15906218125) (lf 8043600154838469885976) (lf 15906218125) (lf 15906218125)) (node (lf 16443416787) (lf 8265123229802647207990) (lf 16443416787) (lf 16443416787)) (node (lf 16040943791) (lf 1098979471933562936) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 1044936275599491120) (lf 7822122132367603810436)) (node (lf 1107986125593821334) (lf 10469572636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 138553498501216) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664461525) (lf 1099005860212703327) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 873778601320824964) (lf 16980599029) (lf 9002947931467330224136) (lf 873778601320824964)) (node (lf 121506572230797) (lf 5756068777307456864272) (lf 9003074066341757288518) (lf 121506572230797)) (node (lf 1035945575395639430) (lf 1080981565829988392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 1004417075508805644) (lf 1990851) (lf 1990851))) (node (node (lf 5033287691) (lf 3178761) (lf 909808493555744788) (lf 5033287691)) (node (lf 88859811120682653817520134) (lf 131951059927056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353743) (lf 9298167914032467279916) (lf 132506252353743) (lf 132506252353743)) (node (lf 7315742763) (lf 1062942977796333610) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907429036952849055752) (lf 3522871) (lf 8707745999584586399782) (lf 82209907429036952849055752)) (node (lf 26941189365801) (lf 117657945423896) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 13825065032) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991998988336) (lf 1098986069003329604) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429659287) (lf 3195235) (lf 936859778536783920) (lf 14429659287)) (node (lf 136351858475160) (lf 8265096193911231774748) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725987057693) (lf 9298140914424935563348) (lf 68725987057693) (lf 68725987057693)) (node (lf 16577880279) (lf 6272559592575707807752) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 1056879) (lf 747674507178983436) (lf 13221666949)) (node (lf 778273) (lf 783705503087001616) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 7822203208151649861676) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3277077) (lf 7748515297854340235284) (lf 24740957921293)) (node (lf 57728185999369) (lf 85772107743256) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 1008901980485648430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727060930661) (lf 122609640030256) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570207763) (lf 3227975) (lf 882798990016774186) (lf 5570207763)) (node (lf 3959840787) (lf 774704900767809564) (lf 3959840787) (lf 3959840787)) (node (lf 16711868629) (lf 1135023662652096584) (lf 16711868629) (lf 16711868629)) (node (lf 1990771) (lf 945866978798223434) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345598984) (lf 3408241) (lf 1099005860212703280) (lf 10330428900450345598984)) (node (lf 1532061) (lf 95662343831592) (lf 1532061) (lf 1532061)) (node (lf 139103322218653) (lf 122608834625599) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259417144) (lf 7748380183268449107976) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 11208417415) (lf 2023663) (lf 1098955282677366796) (lf 11208417415)) (node (lf 1826967) (lf 8855211853688846254096) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 11543314476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781959) (lf 1062930883168428052) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 3408159) (lf 9002956945263654748180) (lf 774704907479523460)) (node (lf 1053944578930204810) (lf 774702703623634968) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 1135039063399415980) (lf 1004423675128807474) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 15944596496403) (lf 3178833) (lf 9003001993354556440618) (lf 15944596496403)) (node (lf 169332575764500) (lf 7822194192156302082076) (lf 169332575764500) (lf 169332575764500)) (node (lf 51133398278219) (lf 119860995244116) (lf 51133398278219) (lf 51133398278219)) (node (lf 9224480056519836713138) (lf 990907373118521426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416458905) (lf 3187075) (lf 8707746009480191049784) (lf 12416458905)) (node (lf 581699) (lf 102259413696552) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 882780300131205128) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360888) (lf 891787497708060680) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 90119) (lf 68727732084829) (lf 8560172030501967134728) (lf 90119)) (node (lf 15944730714125) (lf 1008900880973791267) (lf 9002956971651933814852) (lf 15944730714125)) (node (lf 47834057990151) (lf 16107044904) (lf 47834057990151) (lf 47834057990151)) (node (lf 843843) (lf 747674510333100044) (lf 843843) (lf 843843))) (node (node (lf 684626317392527492) (lf 2105569) (lf 7231871355800711905300) (lf 684626317392527492)) (node (lf 352291) (lf 927820693310603280) (lf 352291) (lf 352291)) (node (lf 62127843434569) (lf 7896161321232462676012) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905372803303) (lf 1099000915765919782) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 26939175854093) (lf 3506479) (lf 7674647266661679644710) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 102264782405656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 9298276005921082507318) (lf 121510330785941) (lf 121510330785941)) (node (lf 8855513644349823500462) (lf 909834883244310596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848893111279748) (lf 3277149) (lf 909834881834975280) (lf 954848893111279748)) (node (lf 8120639543) (lf 1134992876326420508) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 8043735292514105196622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1117027414004498644) (lf 5460866824533992112136) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630585349) (lf 141304224719069) (lf 8560280116893024223240) (lf 4630585349)) (node (lf 121506840682645) (lf 684626313029550096) (lf 9003056064037875679324) (lf 121506840682645)) (node (lf 40136939708425) (lf 1080983764853276712) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1004423672578670604) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3293449) (lf 1044916484390125588) (lf 9597722763)) (node (lf 126455515504774) (lf 8855364976076177129488) (lf 126455515504774) (lf 126455515504774)) (node (lf 131956429430990) (lf 819750794525327406) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040960235) (lf 97860763140144) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3506491) (lf 9002902911963730853926) (lf 88520417976457)) (node (lf 62125695688745) (lf 136349643374616) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834326425623) (lf 15033172040) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107217) (lf 1004417079401119814) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 3178857) (lf 990906273405468720) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 819749693805658152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726983196) (lf 8265123247394833252438) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543577607) (lf 1007711) (lf 8560036924712169029644) (lf 1543577607)) (node (lf 188431) (lf 9664004112) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 9297942734051098345516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944167) (lf 891794096455729172) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 3408153) (lf 9002893894868871446548) (lf 9887652997285959254020)) (node (lf 10920940896786848227336) (lf 774702701744554008) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 102158438020456222074355730) (lf 116559910174766) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13429734148749317144620) (lf 127550328922160) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5570453523) (lf 3457353) (lf 1062942977795948586) (lf 5570453523)) (node (lf 102266796662930) (lf 85766739132444) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711868569) (lf 1117015860944044104) (lf 16711868569) (lf 16711868569)) (node (lf 7986896947) (lf 1044946171204460618) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893333) (lf 3506545) (lf 8707746006181656166450) (lf 10268893333)) (node (lf 1417373) (lf 1080959575597105192) (lf 1417373) (lf 1417373)) (node (lf 9298167940976811344028) (lf 127558314950719) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712130793) (lf 765686706665242632) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13745036271623) (lf 2105473) (lf 7674674273965792755724) (lf 13745036271623)) (node (lf 2214830097) (lf 6862972500923845558288) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967755) (lf 1008900880974020652) (lf 131405666967755) (lf 131405666967755)) (node (lf 1908841) (lf 1004396186532397094) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3522847) (lf 9003056024455457079316) (lf 5301739535)) (node (lf 59926403964941) (lf 8264916047727113371672) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 12214403126) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211051) (lf 1098976173398679602) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 3293521) (lf 882803388063301680) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 9297933718055750565916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 138552693194836) (lf 51133398212635) (lf 51133398212635)) (node (lf 7852679253) (lf 1062964968028889170) (lf 7852679253) (lf 7852679253))) (node (node (lf 3959660571) (lf 3416479) (lf 9002947957855609290808) (lf 3959660571)) (node (lf 1630403) (lf 963872580610506792) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600452128) (lf 909801897895477256) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8389615675) (lf 990866690986606600) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889492573) (lf 7674737322161552801800) (lf 77978150488493595035746308)) (node (lf 10477894764999764770828) (lf 14227767331) (lf 9003056050843736145988) (lf 10477894764999764770828)) (node (lf 98531217821732469624815622) (lf 1008919572671741992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 1004400582834143244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83572548509830) (lf 3219847) (lf 9002758786880050085908) (lf 83572548509830)) (node (lf 1867948) (lf 1080943082922901520) (lf 1867948) (lf 1867948)) (node (lf 62127843434513) (lf 9150539918246993887276) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957033582820) (lf 1004410480452206634) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44531361882121) (lf 3162419) (lf 7231952430489609371686) (lf 44531361882121)) (node (lf 131403384971431) (lf 927825091357114392) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804037) (lf 1080966172667084858) (lf 14832804037) (lf 14832804037)) (node (lf 62129722695761) (lf 945863680263340100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691175955) (lf 3375457) (lf 1044942872669356080) (lf 3691175955)) (node (lf 3825541145) (lf 119857237147676) (lf 3825541145) (lf 3825541145)) (node (lf 53332555817045) (lf 8265123242996786741326) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147507) (lf 6789032397843495747592) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 9463472261) (lf 17249050845) (lf 9003056017858387312648) (lf 9463472261)) (node (lf 10537312397) (lf 9150269686876188377104) (lf 10537312397) (lf 10537312397)) (node (lf 57729796874309) (lf 1135030259721961512) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1062972117002059788) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3293453) (lf 9002812830075578630164) (lf 11476787339)) (node (lf 26940786663433) (lf 9298113855443775946768) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670224) (lf 837765193034842158) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943819) (lf 122608700391472) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3178821) (lf 9002956955159259398182) (lf 720655664502898824)) (node (lf 62125695672337) (lf 8043735262827291246616) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134471) (lf 954876376337989704) (lf 14430134471) (lf 14430134471)) (node (lf 141303419347153) (lf 1004423676470984774) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13745439023113) (lf 3178861) (lf 990907372917112880) (lf 13745439023113)) (node (lf 16845856947) (lf 927836086473162792) (lf 16845856947) (lf 16845856947)) (node (lf 123709890978005) (lf 9150666047623862812768) (lf 123709890978005) (lf 123709890978005)) (node (lf 66528440393785) (lf 8559955857719852957704) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4764917767) (lf 115457138689183988937637950) (lf 8707628891700623392780) (lf 4764917767)) (node (lf 1319067) (lf 1080943082922639376) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 8264961094718503436332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798631) (lf 936830092729516052) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3522841) (lf 9002920916466635718676) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 10200875032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 136351119769646) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104396091627) (lf 129757338239024) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3260747) (lf 9002839863767970807850) (lf 14161191059)) (node (lf 1089973376620322962) (lf 963856087935942684) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711950489) (lf 116562057658446) (lf 16711950489) (lf 16711950489)) (node (lf 16846332147) (lf 1098989367538212938) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954912905) (lf 3252619) (lf 8707800049377184710706) (lf 88520954912905)) (node (lf 138550948757660) (lf 100060390408232) (lf 138550948757660) (lf 138550948757660)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 17249018101) (lf 7305676339897124077576) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13745036271621) (lf 8658034801) (lf 8560172032700990390284) (lf 13745036271621)) (node (lf 6509830161) (lf 7822203192758487072784) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967695) (lf 113261241024556) (lf 131405666967695) (lf 131405666967695)) (node (lf 66527500754985) (lf 882796792805621798) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731956875) (lf 3309863) (lf 8560054953404329705510) (lf 9731956875)) (node (lf 11611234445) (lf 6715398552731947221016) (lf 11611234445) (lf 11611234445)) (node (lf 51132995510293) (lf 1080963973643829302) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449960527) (lf 891813887665029176) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657363) (lf 3227987) (lf 1062947375842476080) (lf 86321931657363)) (node (lf 101717107957911) (lf 9297942725255005323292) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 136353804124246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566549) (lf 1044956066809110620) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107389979) (lf 3383707) (lf 9003074058645175894072) (lf 6107389979)) (node (lf 11953940565910847266882) (lf 1135009369000722472) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15101305041) (lf 945830694914506760) (lf 15101305041) (lf 15101305041)) (node (lf 8255135803) (lf 7231925392399170682888) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 1597573) (lf 14020102025499227553884) (lf 8560199052099731406856) (lf 1597573)) (node (lf 86322065875085) (lf 15033983072) (lf 8707854103567829532742) (lf 86322065875085)) (node (lf 127007486173319) (lf 1080980466318344232) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163))) (node (node (lf 1812045835) (lf 3293443) (lf 801722100888240148) (lf 1812045835)) (node (lf 1368103) (lf 116557896908816) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 8265123224305089069100) (lf 62128917192721) (lf 62128917192721)) (node (lf 1925227) (lf 1004418177033715754) (lf 1925227) (lf 1925227))) (node (node (lf 82209907356971112272592904) (lf 3522869) (lf 8707691956389057855526) (lf 82209907356971112272592904)) (node (lf 130853629149350) (lf 1116976278525247512) (lf 130853629149350) (lf 130853629149350)) (node (lf 14295802005) (lf 131953878499386) (lf 14295802005) (lf 14295802005)) (node (lf 62129454063665) (lf 1044942872669577284) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 3490145) (lf 945864778902454320) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 138548935098396) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294557) (lf 9150548947436481200212) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712130803) (lf 8559919828922833928200) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10000375941) (lf 16980484317) (lf 8559955859918876213260) (lf 10000375941)) (node (lf 8117288054694580748428) (lf 702640711539064848) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12101532530700077023240) (lf 6715398563727063498796) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908965) (lf 1004393986301149204) (lf 1908965) (lf 1908965))) (node (node (lf 13624500363) (lf 3440913) (lf 8707691946493453205524) (lf 13624500363)) (node (lf 57727112241161) (lf 702645107438092312) (lf 57727112241161) (lf 57727112241161)) (node (lf 63227757764691) (lf 11677532206) (lf 63227757764691) (lf 63227757764691)) (node (lf 15772246187) (lf 114354578513968) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155217544) (lf 3293509) (lf 9003056034351061729318) (lf 936836693155217544)) (node (lf 91882494582086001678942224) (lf 9298140881439586730008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430036119) (lf 981901273039798344) (lf 14430036119) (lf 14430036119)) (node (lf 1085498367919587536) (lf 1062972120894373958) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84626873552489231146975240) (lf 3309933) (lf 1044956066809086000) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 1116987273641295912) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 122604942254092) (lf 121510733455517) (lf 121510733455517)) (node (lf 13872528070710259515496) (lf 747672308155727880) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 11208302727) (lf 2105567) (lf 891789696731316236) (lf 11208302727)) (node (lf 1269911) (lf 774698305577123856) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 102266124582956) (lf 1695823) (lf 1695823)) (node (lf 15638257863) (lf 990873288258060308) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 3473693) (lf 9002947938064399990804) (lf 702640716170477700)) (node (lf 129204361732267) (lf 1116976278524985368) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043744303020015894674) (lf 8265123225404600696878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104396091565) (lf 882803389875388466) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 3440975) (lf 8707746001783609655338) (lf 14161240211)) (node (lf 7852204053) (lf 1134992876326158364) (lf 7852204053) (lf 7852204053)) (node (lf 136353804877976) (lf 131955220676686) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577880243) (lf 1004423677142073424) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876937) (lf 3449251) (lf 9003056040948131495986) (lf 10268876937)) (node (lf 1515681) (lf 1008906378532012072) (lf 1515681) (lf 1515681)) (node (lf 778319) (lf 74773166424072) (lf 778319) (lf 778319)) (node (lf 17249018089) (lf 9002776794681489833992) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 40134926082057) (lf 17249050865) (lf 8707754992490189996044) (lf 40134926082057)) (node (lf 15100813469) (lf 9150368766067990708240) (lf 15100813469) (lf 15100813469)) (node (lf 131405532684431) (lf 123156845821996) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129453998121) (lf 1004417077253636134) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 3522857) (lf 882796790993518630) (lf 11745222795)) (node (lf 130303739125901) (lf 819738699897421848) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509879316) (lf 123157516910646) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175194343) (lf 1004423675531460664) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525703317) (lf 3359063) (lf 909828284765110320) (lf 117108525703317)) (node (lf 828762948696850582) (lf 8855256896282189807644) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 136354072559706) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664576213) (lf 1098999263142862940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 3539327) (lf 9002902928456405270596) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 123151745351720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248821457) (lf 1044909887320743944) (lf 17248821457) (lf 17248821457)) (node (lf 16980598971) (lf 7231952413996934955016) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 90117) (lf 16846119099) (lf 7453367386077380771848) (lf 90117)) (node (lf 14698373275) (lf 100060054863912) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 1630279) (lf 14227767336) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 1099000913752653832) (lf 942181) (lf 942181))) (node (node (lf 79791760605869320014209028) (lf 2105593) (lf 9003074034455920082956) (lf 79791760605869320014209028)) (node (lf 15100813457) (lf 102264245534736) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 8043708252224643252268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807751456828358694338600) (lf 1062940778773078054) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842263877932630150) (lf 3391789) (lf 1044926379994775590) (lf 7600842263877932630150)) (node (lf 1433647) (lf 8855256894083166552088) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 8855446061760190873654) (lf 14295916693) (lf 14295916693)) (node (lf 16040911055) (lf 1099000916973879352) (lf 16040911055) (lf 16040911055))) (node (node (lf 954848893111279762) (lf 3490139) (lf 1062950674377408560) (lf 954848893111279762)) (node (lf 1515577) (lf 981870486714122268) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 136355548954736) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298276040563618513108) (lf 1099005867393450088) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1089541) (lf 139105067180253) (lf 8560235080896750436360) (lf 1089541)) (node (lf 14832345243) (lf 684626310882066448) (lf 9003056057440805912656) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 1117010363385823272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1089999768121016514) (lf 945832893937762316) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 2885902347) (lf 3211529) (lf 936830091722620948) (lf 2885902347)) (node (lf 100617059360903) (lf 136349106503696) (lf 100617059360903) (lf 100617059360903)) (node (lf 123709085573265) (lf 9150666019036560490540) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449960523) (lf 1062972119015325738) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724190736521) (lf 3359035) (lf 9002893904764476096550) (lf 79724190736521)) (node (lf 26941189365777) (lf 119856968712216) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 14227767368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225898279995991730552880) (lf 1099000917779185732) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282159251) (lf 3228003) (lf 1044946171204288560) (lf 12282159251)) (node (lf 1531963) (lf 8043744272225569259548) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8855446078252865290324) (lf 68725718556701) (lf 68725718556701)) (node (lf 16577880247) (lf 666607514862911496) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1613957) (lf 1056863) (lf 6789149493632830849036) (lf 1613957)) (node (lf 221207) (lf 819734300642836496) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 8264925065921484406828) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007269) (lf 1004403881905946644) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 3326229) (lf 8117450179329202356244) (lf 80999653353768227677749252)) (node (lf 10920940896786848227366) (lf 8043483061248158040088) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 102157552558725185994768402) (lf 1080959575597318190) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727060930605) (lf 120952655151152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570224147) (lf 3342663) (lf 909820588183650346) (lf 5570224147)) (node (lf 7718002739) (lf 783712100156768284) (lf 7718002739) (lf 7718002739)) (node (lf 14430150809) (lf 1008923970718318664) (lf 14430150809) (lf 14430150809)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345582600) (lf 3441009) (lf 1099008059235991600) (lf 10330428900450345582600)) (node (lf 2072763) (lf 11677319208) (lf 2072763) (lf 2072763)) (node (lf 139103053717661) (lf 122609103093823) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710125199416) (lf 8560036922513145774088) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 13355901063) (lf 2023647) (lf 8560090967907697573900) (lf 13355901063)) (node (lf 1826959) (lf 9150359758868735950864) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 927836086473392172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781927) (lf 1062972117538930708) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3440927) (lf 8560280123490093989908) (lf 1171471)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 9298239972726016966702) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135037413930598572) (lf 1044932977064927282) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1677893651) (lf 3211601) (lf 9003056036550084984874) (lf 1677893651)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 123159530176596) (lf 67626206978131) (lf 67626206978131)) (node (lf 2007157) (lf 1004423677276291154) (lf 2007157) (lf 2007157))) (node (node (lf 12416393353) (lf 3219847) (lf 9002893914660080746552) (lf 12416393353)) (node (lf 614467) (lf 12482723880) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1004410478170505224) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 909801896485978120) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155655) (lf 68727732019293) (lf 8707745983091911983112) (lf 155655)) (node (lf 18143888187405) (lf 589859) (lf 8707854102468317904964) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 16643981352) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843811) (lf 1004393985764278284) (lf 843811) (lf 843811))) (node (node (lf 684626317392527492) (lf 3162371) (lf 7748380189865518874644) (lf 684626317392527492)) (node (lf 417827) (lf 954842291477479440) (lf 417827) (lf 417827)) (node (lf 44535523123217) (lf 8043735273822407524396) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905372803301) (lf 122606955397162) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854089) (lf 3178801) (lf 8117369124431514189862) (lf 26939175854089)) (node (lf 91277957943850287122137102) (lf 7600896311467144855576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 12482838586) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 1004413780731969604) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3293533) (lf 936856480001851440) (lf 1237015)) (node (lf 31339772715033) (lf 113260167282716) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 8265096221399022469198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135041812513980628) (lf 6124949611188743929864) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 17249050869) (lf 8707854069482969071624) (lf 1409392645)) (node (lf 10805813389) (lf 83572547584016) (lf 9003074085033454960744) (lf 10805813389)) (node (lf 57729796874311) (lf 1135026961187029032) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 1044912086343999500) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3326217) (lf 1062930883168043028) (lf 10403029131)) (node (lf 126456052375686) (lf 8265096187314162008080) (lf 126456052375686) (lf 126456052375686)) (node (lf 123159329751184) (lf 100067235512366) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846266603) (lf 122607492284464) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 3522875) (lf 8560199068592405823526) (lf 114908697043081)) (node (lf 62125695688721) (lf 138548666662936) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248672326) (lf 16107044936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192074449) (lf 945864779774967878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905047) (lf 3211625) (lf 1044949469739221040) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 837764092583575592) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12839492374438441861148) (lf 8855446081551400173658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9150697582724241866934) (lf 7305577260705321746440) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2617319431) (lf 974959) (lf 8707610877302113878028) (lf 2617319431)) (node (lf 778263) (lf 927820693310341136) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 819749695013699628) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986815079) (lf 1004411578487455764) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652997286160605188) (lf 3424537) (lf 8560181044298291658772) (lf 9887652997286160605188)) (node (lf 1400875) (lf 819738698689347608) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 117659421818926) (lf 120410953392339) (lf 120410953392339)) (node (lf 13429788193594314407980) (lf 127558314950704) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10134659219) (lf 3162443) (lf 1098971775351783466) (lf 10134659219)) (node (lf 133053390700723) (lf 10469310492) (lf 133053390700723) (lf 133053390700723)) (node (lf 16711950549) (lf 1135030259721961544) (lf 16711950549) (lf 16711950549)) (node (lf 8255332435) (lf 1044957722653294666) (lf 8255332435) (lf 8255332435))) (node (node (lf 101715094462601) (lf 3539313) (lf 9002893911361545863218) (lf 101715094462601)) (node (lf 2072749) (lf 1116988373152940072) (lf 2072749) (lf 2072749)) (node (lf 1135030266232520860) (lf 129757338239039) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 136905775456441) (lf 6567806576947399835656) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 22541129293831) (lf 8658067577) (lf 8560117989505461846028) (lf 22541129293831)) (node (lf 6509830173) (lf 783705504831881232) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300559) (lf 1080958476085690412) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528037642343) (lf 122606686961702) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301723147) (lf 3162407) (lf 9003074038853966594068) (lf 5301723147)) (node (lf 59926672416781) (lf 8855211858086892765208) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 954863182198407222) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211047) (lf 1099000916571226162) (lf 7584211047) (lf 7584211047))) (node (node (lf 5704458261) (lf 3342673) (lf 936846584397054000) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 6862972507520915324956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 119861129461846) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727597867093) (lf 1062972121699680338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 3506557) (lf 9002956965054864048184) (lf 6107144219)) (node (lf 1663171) (lf 1008908577555300392) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 1004413776705437704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8255332411) (lf 1044909887320358920) (lf 8255332411) (lf 8255332411))))) (node (node (node (node (lf 1106053) (lf 68727329366109) (lf 8560181037701221892104) (lf 1106053)) (node (lf 10478164982626875818004) (lf 14362001443) (lf 9003074065242245660740) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 1117005965339246632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 882782499154460684) (lf 1892581) (lf 1892581))) (node (node (lf 83572548509828) (lf 3227907) (lf 765693303735009300) (lf 83572548509828)) (node (lf 15302230148) (lf 1116971880478736400) (lf 15302230148) (lf 15302230148)) (node (lf 62128917192777) (lf 9298113870836938735660) (lf 62128917192777) (lf 62128917192777)) (node (lf 136355080093924) (lf 1004411579963850794) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 44533509398541) (lf 3375413) (lf 7305739406784581795878) (lf 44533509398541)) (node (lf 131403384971407) (lf 954846689523990552) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482325) (lf 1116994970222919738) (lf 16443482325) (lf 16443482325)) (node (lf 62129722695729) (lf 1004418178778546244) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838659603) (lf 3408225) (lf 1062957271447273520) (lf 5838659603)) (node (lf 8120639529) (lf 123155772080156) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 9298140911126400680014) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147479) (lf 7231754255613330292744) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000343173) (lf 139104664527069) (lf 9003074032256896827400) (lf 10000343173)) (node (lf 121506572181645) (lf 702640709391581200) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 1117024657037197352) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1098955282677751820) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3326221) (lf 7231952420594004721684) (lf 13624270987)) (node (lf 57727649128487) (lf 8855419019271705673744) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429430928) (lf 102266258800686) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040943787) (lf 108858027065392) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 3195205) (lf 8707854085975643488294) (lf 7674566190327676371080)) (node (lf 62125695639569) (lf 8265096191712208519192) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650899) (lf 963883575726948424) (lf 16577650899) (lf 16577650899)) (node (lf 141303419314385) (lf 1044943972181205062) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31337759301641) (lf 3195245) (lf 1044950569250865200) (lf 31337759301641)) (node (lf 12550758555) (lf 954857684640038952) (lf 12550758555) (lf 12550758555)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926621122665) (lf 8707529810309797806088) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4765048839) (lf 2105595) (lf 801717702841729036) (lf 4765048839)) (node (lf 1319063) (lf 1116971880478474256) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 9150404810258172526636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 1004417076045676564) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3375389) (lf 7748569341049868779540) (lf 95117487743109)) (node (lf 90068884532266470469812234) (lf 954846689523728408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 138550143057966) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057873069) (lf 134148203733040) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 3293515) (lf 7305793452179133595690) (lf 12013723795)) (node (lf 3825623061) (lf 1008892084880736284) (lf 3825623061) (lf 3825623061)) (node (lf 136354475983060) (lf 117661569302606) (lf 136354475983060) (lf 136354475983060)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715631349909) (lf 3375481) (lf 9002947954557074407474) (lf 101715631349909)) (node (lf 516155) (lf 12214255656) (lf 516155) (lf 516155)) (node (lf 794719) (lf 1004384089891045384) (lf 794719) (lf 794719)) (node (lf 16712114409) (lf 7453250292487068925960) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 22541666230281) (lf 8658034785) (lf 8707745985290935238668) (lf 22541666230281)) (node (lf 10805813401) (lf 8043564121643404345360) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717255) (lf 116559775957036) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528037642341) (lf 1004410480183771174) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956871) (lf 3326247) (lf 9002776811174164250662) (lf 9731956871)) (node (lf 15906218155) (lf 6862972505321892069400) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045589) (lf 116560447045686) (lf 64327672045589) (lf 64327672045589)) (node (lf 7449960495) (lf 1004411580903374904) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235091) (lf 3277139) (lf 1098976173398310960) (lf 117108257235091)) (node (lf 101717107859607) (lf 819740898920677404) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 138552827412566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 112434676557187077582389332) (lf 1044957723861254236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537361555) (lf 3408255) (lf 7674737355146901635140) (lf 10537361555)) (node (lf 11953868501719538221060) (lf 589864) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17248821469) (lf 1004418174752014344) (lf 17248821469) (lf 17248821469)) (node (lf 16980599027) (lf 8560090965708674318344) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 9002920909869565952008) (lf 1138823)) (node (lf 10537361557) (lf 16107044899) (lf 9003002008747719229510) (lf 10537361557)) (node (lf 1035945575865442498) (lf 1117009263874179112) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3318163) (lf 828743699055116308) (lf 2885787659)) (node (lf 30239724216359) (lf 117657408552976) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078771784) (lf 9298140892434703007788) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7449976939) (lf 1004423674591936554) (lf 7449976939) (lf 7449976939))) (node (node (lf 82209907429028706310520840) (lf 3359031) (lf 7748515307749944885286) (lf 82209907429028706310520840)) (node (lf 130853629149326) (lf 1134990677303164952) (lf 130853629149326) (lf 130853629149326)) (node (lf 16443416725) (lf 136351925076026) (lf 16443416725) (lf 16443416725)) (node (lf 111225898279995991999184976) (lf 1044957722250641476) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268893331) (lf 3514795) (lf 1044943972181000240) (lf 10268893331)) (node (lf 16711622839) (lf 7896134290838605381660) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 8265123246295321624660) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1155205) (lf 9445872513900345131228) (lf 8707529812508821061644) (lf 1155205)) (node (lf 270359) (lf 85771570872336) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 6862972516317008347180) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1004396185324437524) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3457297) (lf 9002839851673342902292) (lf 7453250302387237781643)) (node (lf 31339370061833) (lf 6346382606463792283672) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026200147) (lf 927837185985019950) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224444023324234301610) (lf 114355585286192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3342661) (lf 9003074048749571244070) (lf 1204243)) (node (lf 11216124826914795094032) (lf 9150593950447406153752) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164807) (lf 1008922871206674504) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153054011731837136) (lf 1098987168514957382) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10330320810210796666888) (lf 3342701) (lf 1062970465587003440) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 1135001672419213352) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 122605479125012) (lf 139103053766813) (lf 139103053766813)) (node (lf 113643749955258445950943288) (lf 6567788562548890320904) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13355786375) (lf 2056439) (lf 936825693676109836) (lf 13355786375)) (node (lf 1269903) (lf 94567664025616) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 8264979109117012951084) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257831) (lf 1004423673115541524) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 3490077) (lf 8117513229723985657876) (lf 774698310208405636)) (node (lf 102815948431499) (lf 1134990677302902808) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929188018558074372242) (lf 8855446057362144362542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135039063399416036) (lf 1004410480989077554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3457359) (lf 8560181056392919564330) (lf 14161436819)) (node (lf 169328549183508) (lf 6420241642551826022428) (lf 169328549183508) (lf 169328549183508)) (node (lf 136354475983000) (lf 136353267253326) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846315731) (lf 1044957723055947856) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416393365) (lf 3473785) (lf 9003074055346641010738) (lf 12416393365)) (node (lf 2105529) (lf 1080963973643681832) (lf 2105529) (lf 2105529)) (node (lf 1843423) (lf 122604673695752) (lf 1843423) (lf 1843423)) (node (lf 141303956185273) (lf 801715503818473480) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 79791760533807327459983364) (lf 17249050849) (lf 9002902897670079692812) (lf 79791760533807327459983364)) (node (lf 10805780625) (lf 9297942718657935556624) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297862) (lf 131952938975276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500509225) (lf 1004418176765280294) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706443) (lf 3162411) (lf 891803990382477350) (lf 13892706443)) (node (lf 1417357) (lf 100065759117336) (lf 1417357) (lf 1417357)) (node (lf 12544308438262509764628) (lf 131953610063926) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175194319) (lf 1044936275599810616) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108257235077) (lf 3424599) (lf 936849882931986480) (lf 117108257235077)) (node (lf 1107986675685277862) (lf 9150404801462079504412) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139083) (lf 138553095848026) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 1080943082922598416) (lf 8707773037675025088580) (lf 12550627475)) (node (lf 125358554259650) (lf 131948912115752) (lf 125358554259650) (lf 125358554259650)) (node (lf 15101206689) (lf 1044957718224109576) (lf 15101206689) (lf 15101206689)) (node (lf 16846315739) (lf 7674674271766769500168) (lf 16846315739) (lf 16846315739)))))) (node (node (node (node (node (lf 155653) (lf 9298289549712696230074) (lf 7674728314962298044424) (lf 155653)) (node (lf 8043618171440365453450) (lf 116553870016547) (lf 8560235113882099269700) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 14362001448) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 666609717040283660) (lf 876647) (lf 876647))) (node (node (lf 84122371432583) (lf 17248952545) (lf 747678905225494548) (lf 84122371432583)) (node (lf 1843361) (lf 7822257235954015617040) (lf 1843361) (lf 1843361)) (node (lf 1712209) (lf 8265069181109560524844) (lf 1712209) (lf 1712209)) (node (lf 108807751488355205487591464) (lf 1062972118746890278) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1187857) (lf 3359023) (lf 1062940778772693030) (lf 1187857)) (node (lf 26941189349415) (lf 9150404799263056248856) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 9150593966940080570422) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023))) (node (node (lf 954846693886673028) (lf 3178845) (lf 1098979471933243440) (lf 954846693886673028)) (node (lf 3825655849) (lf 1080949679992668188) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 138554572243056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1135043461982863588) (lf 1099008059235991647) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 872488965) (lf 16980599021) (lf 8707809033486695284744) (lf 872488965)) (node (lf 88521223348365) (lf 6346364587667236257808) (lf 9003002015344788996178) (lf 88521223348365)) (node (lf 44535120453701) (lf 1135024762163740712) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069))) (node (node (lf 5033385995) (lf 3227913) (lf 945837291111579668) (lf 5033385995)) (node (lf 100067236438150) (lf 138548129792016) (lf 100067236438150) (lf 100067236438150)) (node (lf 132505178595473) (lf 9298239971626505338924) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255266891) (lf 1098971775352168490) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059469) (lf 3391803) (lf 8560181054193896308774) (lf 114908697059469)) (node (lf 62125695688749) (lf 123155503644696) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 14362001480) (lf 1761367) (lf 1761367)) (node (lf 111225898279994892218925104) (lf 909835982755938374) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429642899) (lf 3309923) (lf 1062960569982206000) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 9150666010240467468316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12839492374438441861204) (lf 9150593983432754987092) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1105927) (lf 1007735) (lf 7231871351402665394188) (lf 1105927)) (node (lf 221199) (lf 837748699420753936) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 8855220876281263800364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1876165) (lf 882786897200971796) (lf 1876165) (lf 1876165))) (node (node (lf 9887580933094851559428) (lf 3211543) (lf 8560172037099036901396) (lf 9887580933094851559428)) (node (lf 10920940896786378440712) (lf 8264843990133075312664) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438002440724053245970) (lf 1135002771931070510) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788193594314408036) (lf 122610311200816) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422773267) (lf 3375433) (lf 936842186350526506) (lf 3422773267)) (node (lf 92487031319406406267060242) (lf 819740897712603164) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16711950551) (lf 1008926169741606984) (lf 16711950551) (lf 16711950551)) (node (lf 7852679219) (lf 990902975072010314) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122774184073) (lf 3457393) (lf 8560118010396182773810) (lf 84122774184073)) (node (lf 12550774941) (lf 927837185984806952) (lf 12550774941) (lf 12550774941)) (node (lf 1135030266232520916) (lf 122609640030271) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 136905775554793) (lf 8707610875103090622472) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13356032135) (lf 1958111) (lf 9002812825677532119052) (lf 13356032135)) (node (lf 999887088542466190) (lf 9297933711458680799248) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 100949364644899552838074382) (lf 954857684640268332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15503777959) (lf 1098959680724262932) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973579) (lf 3473695) (lf 9003001981259928535060) (lf 1140973579)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045651) (lf 7896044233139708969014) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135039063399366828) (lf 1044957721042681906) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1946329107) (lf 3244369) (lf 9003074050948594499626) (lf 1946329107)) (node (lf 65424633258023) (lf 8855211860285916020764) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278171) (lf 131955623329876) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727597867123) (lf 1044950569250971730) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 8560226100085774745656) (lf 6789122479188201341064)) (node (lf 680003) (lf 927843783054671912) (lf 680003) (lf 680003)) (node (lf 53332555735073) (lf 891787499385962504) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389615731) (lf 936823494652854280) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 155659) (lf 70926889558125) (lf 9002893888271801679880) (lf 155659)) (node (lf 51129505521677) (lf 123151745351715) (lf 9003002007648207601732) (lf 51129505521677)) (node (lf 98530627489893313900199942) (lf 16912449576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942187) (lf 76972189679628) (lf 942187) (lf 942187))) (node (node (lf 79174032212100) (lf 3187075) (lf 8560036929110215540756) (lf 79174032212100)) (node (lf 15369347205) (lf 981863889644355600) (lf 15369347205) (lf 15369347205)) (node (lf 62128917192783) (lf 8265096202707324796972) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465828) (lf 1004403883382341674) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 18143082815497) (lf 3211569) (lf 8560090982201348735014) (lf 18143082815497)) (node (lf 91277957943849737030778894) (lf 7896044216647034552344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 954865381221662778) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 936856481008582724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 3342685) (lf 945863679390810160) (lf 3691192343)) (node (lf 66524279136297) (lf 116558702215196) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 8043744299713359953998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1135043461982748884) (lf 630578717843881992) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 4630618117) (lf 141304224653533) (lf 9003001974662858768392) (lf 4630618117)) (node (lf 121506840682637) (lf 7822104113566684741648) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535120453641) (lf 1080987063388209192) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 1044957718492545036) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3178765) (lf 1098959680723877908) (lf 11476770955)) (node (lf 1035927981531652230) (lf 8855391997673941401616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773392) (lf 8264961095818015064110) (lf 131955422773392) (lf 131955422773392)) (node (lf 15906726091) (lf 122607894986800) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817677) (lf 3350935) (lf 8560226090190170095654) (lf 114909770817677)) (node (lf 26941055115281) (lf 7822347312344609701912) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248672278) (lf 16643981384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347177) (lf 1004418178912763974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026202252887867526) (lf 3309929) (lf 1062963868517138480) (lf 7896026202252887867526)) (node (lf 12550824107) (lf 94562832187432) (lf 12550824107) (lf 12550824107)) (node (lf 12839492372788973043740) (lf 9150593986731289870426) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 7674512142180183867400) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 974943) (lf 9002758782482003574796) (lf 4764803079)) (node (lf 778255) (lf 954842291477217296) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 100067101294636) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 909808494965243924) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 3473689) (lf 8707754996888236507156) (lf 86321394720907)) (node (lf 32438747504683) (lf 837753097467265048) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211795902611) (lf 123156980039726) (lf 118211795902611) (lf 118211795902611)) (node (lf 13429788191944845590572) (lf 129749620351024) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403094675) (lf 3195211) (lf 8707664936990316838954) (lf 10403094675)) (node (lf 133053122240658) (lf 927827290380107804) (lf 133053122240658) (lf 133053122240658)) (node (lf 15101239449) (lf 1135039055815114824) (lf 15101239449) (lf 15101239449)) (node (lf 7718199347) (lf 1062960569982378058) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893321) (lf 3277173) (lf 8707755013380910923826) (lf 10268893321)) (node (lf 2072733) (lf 1135002771930857512) (lf 2072733) (lf 2072733)) (node (lf 1135028616763703452) (lf 630578720997998600) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16712130745) (lf 6789167505832317108232) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 22541666164743) (lf 8658067569) (lf 9002839847275296391180) (lf 22541666164743)) (node (lf 2214797329) (lf 95667175669776) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967751) (lf 1116987273641525292) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454243913) (lf 1004400584578973734) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301723143) (lf 3211559) (lf 765703199339659302) (lf 5301723143)) (node (lf 1351139265060642858) (lf 9150359763266782461976) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 64327135158293) (lf 981884780365283382) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704491029) (lf 3162451) (lf 990889780730806320) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 783712101901647900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 123159664394326) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389599349) (lf 1098993765584724050) (lf 8389599349) (lf 8389599349))) (node (node (lf 3959644179) (lf 3539325) (lf 8707908139066776682552) (lf 3959644179)) (node (lf 1728707) (lf 1080966172666970152) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 936823495659749384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8255266907) (lf 1062924286098276360) (lf 8255266907) (lf 8255266907))))) (node (node (node (node (lf 1138821) (lf 14020102025499227619436) (lf 8707754990291166740488) (lf 1138821)) (node (lf 10478164982626875817996) (lf 14630469667) (lf 8560226107782356140102) (lf 10478164982626875817996)) (node (lf 127008023109831) (lf 1135020364117164072) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3260675) (lf 8707628896098669903892) (lf 1138699)) (node (lf 1867908) (lf 1134986279256653840) (lf 1867908) (lf 1867908)) (node (lf 53331750363153) (lf 8265105209906579554348) (lf 53331750363153) (lf 53331750363153)) (node (lf 136355549880550) (lf 1004413778987139114) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 44533509398537) (lf 3391797) (lf 7674674288259443916838) (lf 44533509398537)) (node (lf 131403384938639) (lf 981868287690866712) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832803989) (lf 116560715481146) (lf 14832803989) (lf 14832803989)) (node (lf 62129722499121) (lf 990899676537126980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691175943) (lf 3440993) (lf 1098986069003108400) (lf 3691175943)) (node (lf 8120639513) (lf 131951865233436) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 9150593980134220103758) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122437) (lf 16980549869) (lf 666609713886167052) (lf 1122437)) (node (lf 14832345237) (lf 6346382602065745772560) (lf 14832345237) (lf 14832345237)) (node (lf 57729259970569) (lf 1135039055815114792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1099000914021089292) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3375377) (lf 7748461254658811691028) (lf 11476885643)) (node (lf 31338833174537) (lf 9150666003643397701648) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 8264979110216524578862) (lf 1728595) (lf 1728595)) (node (lf 16846250187) (lf 122608834625584) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155233932) (lf 3227973) (lf 9003001991155533185062) (lf 936836693155233932)) (node (lf 11215841098488869093392) (lf 9298113859841822457880) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134423) (lf 1117005965339246664) (lf 14430134423) (lf 14430134423)) (node (lf 9445818464107210014928) (lf 1044957722384859206) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 18143619751945) (lf 3244397) (lf 1062964968028782640) (lf 18143619751945)) (node (lf 16845856939) (lf 1008900880973791272) (lf 16845856939) (lf 16845856939)) (node (lf 123709890977949) (lf 9298276037806919712880) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926621122617) (lf 9002677715489687502856) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 9597689991) (lf 2105591) (lf 828739301008605196) (lf 9597689991)) (node (lf 1319055) (lf 1134986279256391696) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 9297978762848117375020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040927463) (lf 945837291984273428) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 3391773) (lf 8560226080294565445652) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 1008889885857480728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605092909203) (lf 8265069182209072152622) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104396091621) (lf 134148203995184) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3342667) (lf 7453367404769078444074) (lf 14161207443)) (node (lf 7852204083) (lf 1080949679992406044) (lf 7852204083) (lf 7852204083)) (node (lf 123159665344664) (lf 119860592590926) (lf 123159665344664) (lf 123159665344664)) (node (lf 16443662515) (lf 945870277333106768) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780629) (lf 3408249) (lf 8707854092572713254962) (lf 10805780629)) (node (lf 516151) (lf 927841584031383592) (lf 516151) (lf 516151)) (node (lf 778331) (lf 1004393985495842824) (lf 778331) (lf 778331)) (node (lf 136905641238713) (lf 8560054936911655288840) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 40133852274697) (lf 8657969249) (lf 9002893890470824935436) (lf 40133852274697)) (node (lf 10805813393) (lf 8264925050528321617936) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 117659287601196) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528037642313) (lf 1004411579695415334) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745239183) (lf 3424553) (lf 801731996492890150) (lf 11745239183)) (node (lf 11611234445) (lf 95667712540696) (lf 11611234445) (lf 11611234445)) (node (lf 64327135043605) (lf 117659958689846) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449731119) (lf 1004418177973239864) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108525670547) (lf 3424597) (lf 882806686598234160) (lf 117108525670547)) (node (lf 135802102669479) (lf 100066027552796) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 123159932829786) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104933028083) (lf 1062970465587028060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 3441023) (lf 8560181070686570725444) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 113254932742184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101304993) (lf 990866691188293640) (lf 15101304993) (lf 15101304993)) (node (lf 16980599019) (lf 8707664918298619166728) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204359) (lf 14020102025498824900700) (lf 8560226073697495678984) (lf 1204359)) (node (lf 121506572230805) (lf 16912449571) (lf 8707908146763358076998) (lf 121506572230805)) (node (lf 963883583311200390) (lf 1135023662652096552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3326211) (lf 882786895388868628) (lf 5033271307)) (node (lf 56628003282983) (lf 119856431841296) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502259728) (lf 8855446056262632734764) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8255283307) (lf 1044928579018416170) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907429036952849072140) (lf 3424567) (lf 8117450189224807006246) (lf 82209907429036952849072140)) (node (lf 130853629116558) (lf 113259898847256) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330671253) (lf 8855446063959214129210) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279995991999184944) (lf 1062957271447494724) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10268893319) (lf 3539297) (lf 1062958370958917680) (lf 10268893319)) (node (lf 136901614297241) (lf 8043708243428550230044) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057749) (lf 8855419056655101018196) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130775) (lf 9002641686692668473352) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221601413) (lf 1056891) (lf 9002677717688710758412) (lf 13221601413)) (node (lf 270351) (lf 8855139796094808195088) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 783720897994670124) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676933) (lf 81370236190740) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3522833) (lf 7305793440084505690132) (lf 1155085)) (node (lf 57728186064937) (lf 6715317487938654404632) (lf 57728186064937) (lf 57728186064937)) (node (lf 63228026216531) (lf 954858784151896110) (lf 63228026216531) (lf 63228026216531)) (node (lf 1941613) (lf 122609505796144) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3162439) (lf 801734195516145706) (lf 1543675923)) (node (lf 1466419) (lf 9298167903037351002136) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1080980466318344264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731804368) (lf 1099000917913403462) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 1098999263142838320) (lf 10330428900450345598996)) (node (lf 1126002723126591642) (lf 819750793317302312) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218709) (lf 122606687084582) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515448) (lf 6789149491433807593480) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11208351879) (lf 2056431) (lf 1044912086343614476) (lf 11208351879)) (node (lf 1826971) (lf 7600833256674315042832) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 9150422824656682041388) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911047) (lf 1044916484390510612) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523466) (lf 3522845) (lf 8560235087493820203028) (lf 774704907479523466)) (node (lf 1053944579064430763) (lf 6420241640352802766872) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8929206032956583854226) (lf 9150593962542034059310) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298240007368016167084) (lf 1004411580500721714) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 3490127) (lf 9002902914162754109482) (lf 7748434236364146507923)) (node (lf 169332575764530) (lf 6715389547731715719196) (lf 169332575764530) (lf 169332575764530)) (node (lf 136354475966616) (lf 138552290541646) (lf 136354475966616) (lf 136354475966616)) (node (lf 16846315699) (lf 1062963868517261392) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349897) (lf 3506553) (lf 7748515317645549535288) (lf 101715631349897)) (node (lf 17181376672) (lf 1116992771199516712) (lf 17181376672) (lf 17181376672)) (node (lf 1827035) (lf 1004400582565707784) (lf 1827035) (lf 1827035)) (node (lf 17249018041) (lf 828737101985349640) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 79791760605864921497911300) (lf 2105597) (lf 8707800028486463782924) (lf 79791760605864921497911300)) (node (lf 1319065) (lf 100065222246416) (lf 1319065) (lf 1319065)) (node (lf 8191291231262545068174) (lf 136350985551916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 108807751488355205487820872) (lf 990883183862710310) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745222791) (lf 3195179) (lf 936839987327270950) (lf 11745222791)) (node (lf 1941677) (lf 7600878297068635340824) (lf 1941677) (lf 1941677)) (node (lf 14832804051) (lf 138550679928886) (lf 14832804051) (lf 14832804051)) (node (lf 16175194287) (lf 1044957721445335096) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 3490135) (lf 945857082320945200) (lf 117108525670533)) (node (lf 1107986675685277846) (lf 837755297430192156) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 131956428636256) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104933028053) (lf 1062977062656868447) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111123) (lf 1080943082922860560) (lf 8560226106682844512324) (lf 14698111123)) (node (lf 116561454579844) (lf 136347495497768) (lf 116561454579844) (lf 116561454579844)) (node (lf 9445746397716005126304) (lf 1062924286098661384) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16846315707) (lf 8560117987306438590472) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 7748515291257270468616) (lf 548869)) (node (lf 1286173) (lf 136347495456808) (lf 8707809066472044118084) (lf 1286173)) (node (lf 56630151028807) (lf 15033172008) (lf 56630151028807) (lf 56630151028807)) (node (lf 942183) (lf 1004384090159480844) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 2105585) (lf 6567788569145960087572) (lf 84122371432581)) (node (lf 319523) (lf 9664266256) (lf 319523) (lf 319523)) (node (lf 53331750412361) (lf 9150512896649229615148) (lf 53331750412361) (lf 53331750412361)) (node (lf 108807751488355205353373736) (lf 1098969576328912934) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9346855575561) (lf 3440943) (lf 1098969576328527910) (lf 9346855575561)) (node (lf 61026049810471) (lf 837753098406936600) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 9150666024534118629430) (lf 134705007206611) (lf 134705007206611)) (node (lf 16040714415) (lf 1004411581708681284) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848892909928580) (lf 3244381) (lf 891820483057057840) (lf 954848892909928580)) (node (lf 3825655833) (lf 1116978477548503068) (lf 3825655833) (lf 3825655833)) (node (lf 8191345281055680184474) (lf 138555109113976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1135043461982863572) (lf 1099008066416705644) (lf 1135043461982863572) (lf 1135043461982863572)))) (node (node (node (lf 1409359877) (lf 16980599005) (lf 9002956938666584981512) (lf 1409359877)) (node (lf 10805813397) (lf 6715299469142098378768) (lf 9003056058540317540434) (lf 10805813397)) (node (lf 57729259987013) (lf 1008926169741606952) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 990868890211549196) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033517067) (lf 3260681) (lf 990873288056373268) (lf 5033517067)) (node (lf 126456052433063) (lf 7822347307946563190800) (lf 126456052433063) (lf 126456052433063)) (node (lf 132506252353681) (lf 9298276000423524368428) (lf 132506252353681) (lf 132506252353681)) (node (lf 7181262891) (lf 1099000916034355242) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059465) (lf 3440955) (lf 8707755006783841157158) (lf 114908697059465)) (node (lf 26941189333009) (lf 131951596797976) (lf 26941189333009) (lf 26941189333009)) (node (lf 65426781003847) (lf 14630469704) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107241) (lf 1004413780866187334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 3342691) (lf 945870276460675120) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 783720896249823272) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12839366271999406669852) (lf 9150666041026793046100) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16577781943) (lf 6789068426640514777096) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1006706695) (lf 1007727) (lf 7453232280287582666764) (lf 1006706695)) (node (lf 778267) (lf 79169669365776) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 9150368781461153497132) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1892455) (lf 1004410478975811604) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3375385) (lf 8707745989688981749780) (lf 9887652990688889487364)) (node (lf 89464347826477860678582280) (lf 9297861658262689251352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 102158438020455122562727954) (lf 113261375242286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 110016824881924623630630956) (lf 127550328660016) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570256915) (lf 3424585) (lf 1044928579018031146) (lf 5570256915)) (node (lf 102816619585683) (lf 837755296490520604) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255833) (lf 1117012562409111624) (lf 15101255833) (lf 15101255833)) (node (lf 7986896979) (lf 1004423676739420234) (lf 7986896979) (lf 7986896979))) (node (node (lf 101715094462613) (lf 3482023) (lf 9002839868166017318962) (lf 101715094462613)) (node (lf 16980074669) (lf 1008901980485435432) (lf 16980074669) (lf 16980074669)) (node (lf 1008927827197329564) (lf 122610311200831) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16712130805) (lf 9002758780282980319240) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1122313) (lf 1153058960071049438) (lf 7231952416195958210572) (lf 1122313)) (node (lf 2214830105) (lf 6715398548333900709904) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 981879282807144492) (lf 114912858300615) (lf 114912858300615)) (node (lf 9076870068535266164902) (lf 1099000914557960212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3490079) (lf 8707908119275567382548) (lf 3154255887)) (node (lf 59926672416811) (lf 8043555118842196099096) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995624981) (lf 9150422830154240180278) (lf 51132995624981) (lf 51132995624981)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999))) (node (node (lf 1946361877) (lf 3260753) (lf 828760191729549360) (lf 1946361877)) (node (lf 93694038668630720082395158) (lf 9150359765465805717532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978123) (lf 136353669906516) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389566579) (lf 1044957723190165586) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269787) (lf 3391869) (lf 8707800052675719594040) (lf 1269787)) (node (lf 1614019) (lf 954865381221548072) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695248) (lf 1004411577682149384) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8389615707) (lf 945830694041813000) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 286739) (lf 70926889558109) (lf 7453376393276635529224) (lf 286739)) (node (lf 51129237020685) (lf 136347495497763) (lf 8707908145663846449220) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 954876376337989672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876611) (lf 122604942131212) (lf 876611) (lf 876611))) (node (node (lf 83572078723204) (lf 3195139) (lf 8707610881700160389140) (lf 83572078723204)) (node (lf 1409156) (lf 1008885487811231760) (lf 1409156) (lf 1409156)) (node (lf 53331750412305) (lf 8855392013067104190508) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117024664621465828) (lf 882798991828877354) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 26939175837705) (lf 3244337) (lf 9002812839971183280166) (lf 26939175837705)) (node (lf 96218744414351) (lf 10201137176) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 1008908577555415098) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084186217) (lf 1004417079266902084) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838675991) (lf 3318163) (lf 990899676335603760) (lf 5838675991)) (node (lf 66524279136281) (lf 117658213859356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 8265105228598277226574) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 6567671468958578475016) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 17249050861) (lf 8707908112678497615880) (lf 4630683653)) (node (lf 14832378013) (lf 8855121781696298680336) (lf 14832378013) (lf 14832378013)) (node (lf 57729259986953) (lf 1117015860944044072) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1062926485121916940) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3244301) (lf 7674647256766074994708) (lf 13624254603)) (node (lf 31339370061863) (lf 9150539902853831098384) (lf 31339370061863) (lf 31339370061863)) (node (lf 1080987069898670224) (lf 9297978763947629002798) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 15906726059) (lf 107758515421232) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817673) (lf 3547567) (lf 8560235097389424853030) (lf 114909770817673)) (node (lf 62125695672361) (lf 8043708241229526974488) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856248573974) (lf 16912449608) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507057856721) (lf 990900776048754758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 3342697) (lf 1098992666072973360) (lf 1253401)) (node (lf 12550824091) (lf 11543085096) (lf 12550824091) (lf 12550824091)) (node (lf 12839492374438441811996) (lf 9150666044325327929434) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 66528440393833) (lf 7748299118475156291592) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2617434119) (lf 909407) (lf 6567806579146423091212) (lf 2617434119)) (node (lf 86441664369572614215221262) (lf 1008885487810969616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 7822239236948668891180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 1004413777510744084) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3490073) (lf 9002902902068126203924) (lf 95117487743115)) (node (lf 58827831894059) (lf 83567715876888) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361361107) (lf 131953073193006) (lf 133605361361107) (lf 133605361361107)) (node (lf 13429788193594314358828) (lf 129749620613168) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12013707411) (lf 3244363) (lf 9002812842170206535722) (lf 12013707411)) (node (lf 133053390676114) (lf 954848888546983964) (lf 133053390676114) (lf 133053390676114)) (node (lf 16711852185) (lf 1135043453861691464) (lf 16711852185) (lf 16711852185)) (node (lf 16577896691) (lf 1062972121162809418) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393367) (lf 3309941) (lf 9002902918560800620594) (lf 12416393367)) (node (lf 16979959965) (lf 837769590141796392) (lf 16979959965) (lf 16979959965)) (node (lf 1135030266232471708) (lf 1004379691844468744) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141303956283625) (lf 7231889363602151653384) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 40133852209159) (lf 8658067553) (lf 7305793435686459179020) (lf 40133852209159)) (node (lf 6509830169) (lf 7600842263873569800208) (lf 6509830169) (lf 6509830169)) (node (lf 114912858267791) (lf 1135001672419442732) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454243881) (lf 1004403883113906214) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301985295) (lf 3227943) (lf 6789167522324991524902) (lf 5301985295)) (node (lf 1417387) (lf 9297933715856727310360) (lf 1417387) (lf 1417387)) (node (lf 64327672045637) (lf 1008906378532159542) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584210991) (lf 1004410481391730744) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980732527781374738436) (lf 3195219) (lf 1044932977064558640) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 131955757547606) (lf 67626072694811) (lf 67626072694811)) (node (lf 8121131093) (lf 1099000918718709842) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107127819) (lf 3359103) (lf 9003056044246666379320) (lf 6107127819)) (node (lf 1613893) (lf 1116994970222805032) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450596896) (lf 1004417075240370184) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8255266875) (lf 1098953083654111240) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1204357) (lf 14020102025499227619420) (lf 9002902895471056437256) (lf 1204357)) (node (lf 10478164982626875768844) (lf 14631329882) (lf 9002947965552190685254) (lf 10478164982626875768844)) (node (lf 118211393151111) (lf 963886874261880872) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990885) (lf 891789698409218060) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3285391) (lf 9002776801278559600660) (lf 1006739467)) (node (lf 15302230148) (lf 113259361976336) (lf 15302230148) (lf 15302230148)) (node (lf 62127843385361) (lf 9150548925446248644652) (lf 62127843385361) (lf 62127843385361)) (node (lf 136355549880548) (lf 936842187357421610) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 82208726765350394861289480) (lf 3424565) (lf 8560118003799113007142) (lf 82208726765350394861289480)) (node (lf 96218677297294) (lf 1008889885857742872) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443416773) (lf 123157785346106) (lf 16443416773) (lf 16443416773)) (node (lf 70926084153393) (lf 1004423676336767044) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5838921751) (lf 3473761) (lf 936857579513495600) (lf 5838921751)) (node (lf 66524279021593) (lf 136349911810076) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 9298167932724164952142) (lf 68725718605909) (lf 68725718605909)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 16980549853) (lf 6789068428839538032652) (lf 13221568645)) (node (lf 14832345229) (lf 6420169578360718196752) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874249) (lf 1135043453861691432) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 747678908379611156) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624369291) (lf 3408145) (lf 8560117993903508357140) (lf 13624369291)) (node (lf 57728185999399) (lf 9298239956233342550032) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 9297996778346138517550) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250155) (lf 111057050353712) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155233928) (lf 3260741) (lf 8707908129171172032550) (lf 936836693155233928)) (node (lf 11216124826914795126824) (lf 8265123213309972791320) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577650887) (lf 963886874261880904) (lf 16577650887) (lf 16577650887)) (node (lf 1153054011731837160) (lf 1062958370959122502) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759285257) (lf 3260781) (lf 1098993765584617520) (lf 31337759285257)) (node (lf 16845856923) (lf 1080958476085461032) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766869) (lf 122604673818632) (lf 139103053766869) (lf 139103053766869)) (node (lf 66528306077753) (lf 6272640657369000624136) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134560903) (lf 2105583) (lf 882782497342357516) (lf 10134560903)) (node (lf 1826977) (lf 6420241635954756255760) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 837764093523214380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 1004418175557320724) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3440925) (lf 8707800032884510294036) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 1080947480969150488) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056162730178) (lf 9298086850338686091310) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507057823917) (lf 134155384815664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013756563) (lf 3359055) (lf 8560172049193664806954) (lf 12013756563)) (node (lf 7852154901) (lf 1116978477548240924) (lf 7852154901) (lf 7852154901)) (node (lf 1117015867253227672) (lf 123159127523406) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577880275) (lf 990906273606893648) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 3424633) (lf 8707908135768241799218) (lf 101715094446217)) (node (lf 516143) (lf 954863182198259752) (lf 516143) (lf 516143)) (node (lf 778327) (lf 1004396184519131144) (lf 778327) (lf 778327)) (node (lf 16712114361) (lf 8707628889501600137224) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 40134926016521) (lf 17249050873) (lf 8560181039900245147660) (lf 40134926016521)) (node (lf 1319069) (lf 8855220860888101011472) (lf 1319069) (lf 1319069)) (node (lf 131405532717199) (lf 119858310889516) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528037642281) (lf 1004413778718703654) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892722831) (lf 3457321) (lf 828753594659766310) (lf 13892722831)) (node (lf 15906218155) (lf 6863008534118911098904) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262509879364) (lf 119858981978166) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194347) (lf 990893079467360312) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657349) (lf 3490133) (lf 891813885987192880) (lf 86321931657349)) (node (lf 135801968418983) (lf 7822239228152575868956) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 131956025983066) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641320661) (lf 1062972122370768988) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550643867) (lf 3506559) (lf 8707755023276515573828) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 116553870278696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474257) (lf 1004423672310235144) (lf 141302345474257) (lf 141302345474257)) (node (lf 16980599003) (lf 9002812823478508863496) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1204363) (lf 139105067245789) (lf 8707800026287440527368) (lf 1204363)) (node (lf 10537361549) (lf 16913031292) (lf 9003056051943247773766) (lf 10537361549)) (node (lf 1035941177349128326) (lf 1008923970718318632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990891) (lf 936825694683004940) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3350935) (lf 891794094777827348) (lf 2885804043)) (node (lf 88859811084653856798556166) (lf 123154966773776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716473473078771728) (lf 9150593961442522431532) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7315742795) (lf 1044957720505810986) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849072136) (lf 3506487) (lf 8560172046994641551398) (lf 82209907429036952849072136)) (node (lf 1071952929991475342) (lf 116558433779736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206549) (lf 9150666026733141884986) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225344864161882050265136) (lf 1062972120760156228) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282175639) (lf 3162467) (lf 1098987168514752560) (lf 12282175639)) (node (lf 16711622809) (lf 8043735265026314502172) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 9150566961834990714964) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1220741) (lf 1056887) (lf 6272640659568023879692) (lf 1220741)) (node (lf 516129) (lf 774698303698042896) (lf 516129) (lf 516129)) (node (lf 50033081278475) (lf 95669054717996) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941733) (lf 122605479002132) (lf 1941733) (lf 1941733))) (node (node (lf 15944059559947) (lf 3178773) (lf 7674728321559367811092) (lf 15944059559947)) (node (lf 57727649128457) (lf 702645109585575960) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618214931) (lf 981880382318772270) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727060930667) (lf 115455096930352) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 3211591) (lf 828755793683021866) (lf 3422724115)) (node (lf 3959873587) (lf 9150666008041444212760) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 1117009263874179144) (lf 15101255893) (lf 15101255893)) (node (lf 1153054011597586640) (lf 936859779543466058) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10330428896601853558792) (lf 3375473) (lf 1062977062656868400) (lf 10330428896601853558792)) (node (lf 1532077) (lf 837765192095219752) (lf 1532077) (lf 1532077)) (node (lf 123709890928797) (lf 122608700391487) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872496543863466164280) (lf 7231871349203642138632) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355835527) (lf 2056415) (lf 1062926485121531916) (lf 13355835527)) (node (lf 1237135) (lf 8264916043329066860560) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 9297996777246626889772) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911015) (lf 1044957719029415956) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3359007) (lf 8707809040083765051412) (lf 774704907278172292)) (node (lf 1053937981860438154) (lf 6715389545532692463640) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8929206034056095482002) (lf 9298167915131978907694) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1080994218402152620) (lf 936846585403932722) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 3539279) (lf 8707854088174666743850) (lf 1220629)) (node (lf 1387172460663029780) (lf 94568469331996) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1794139) (lf 117661971955796) (lf 1794139) (lf 1794139)) (node (lf 16309182643) (lf 1062972121565462608) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805780617) (lf 3539321) (lf 8560172056890246201400) (lf 10805780617)) (node (lf 565315) (lf 1135007169977434152) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1004403881100640264) (lf 1827031) (lf 1827031)) (node (lf 16712016057) (lf 882780298319101960) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 79791760605869319544422404) (lf 17249018097) (lf 8707908114877520871436) (lf 79791760605869319544422404)) (node (lf 15100813465) (lf 7822239221555506102288) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092566125297806) (lf 138550008840236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 108807751488355205487820840) (lf 1004423674323501094) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706439) (lf 3309867) (lf 945847186716229670) (lf 13892706439)) (node (lf 15906218125) (lf 7896026202248525037592) (lf 15906218125) (lf 15906218125)) (node (lf 14295916741) (lf 8043708257722201391158) (lf 14295916741) (lf 14295916741)) (node (lf 16040943823) (lf 1062950674377728056) (lf 16040943823) (lf 16040943823))) (node (node (lf 702645114753925252) (lf 3539287) (lf 990893079265738800) (lf 702645114753925252)) (node (lf 1107986675685179542) (lf 102265050841116) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407855819) (lf 136354475212896) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641205973) (lf 1062977070374420584) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 981870486713819164) (lf 8707800059272789360708) (lf 12550627467)) (node (lf 125357547602052) (lf 138546787188776) (lf 125357547602052) (lf 125357547602052)) (node (lf 843877) (lf 1062972116733624328) (lf 843877) (lf 843877)) (node (lf 16846250203) (lf 8707691939896383438856) (lf 16846250203) (lf 16846250203)))))))
set_option maxRecDepth 524288 in
private def p38349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eb630e878491eb276447a497d933625f248ec9d912394eae37e8736a75301cc7ee5131854a0a9c00986130529422e8459130a74f1454049431590ce0c5413253a580ca199421153a381fa03e401043f787be0fda88dc19f06f9136e1f684daa1174e8c84584f522354e8e27684e921114e8607a9282a73f07a4109520389da480a902c4f509da48129cec20101e209929cdc6330d254e66439859f27124e5e135899d0426237649788dca72b07c43f884b70ae117be2e985ee880300dc20053938bbe176c2a953918cb61a4a9c7c6f90dee188a9c6c19f06f14e2e4ca89d793b2275a9c4c5d304d6167c2f553878c8a4c92912d0e5241a13ac91244db8ebe136a898d091226213ac89153859cce3dbc2758f22a707465485684eb236d136e0ad84da852700ec17f8292a70300d402c8088a6ff1a8404d861105a2269c480c92d12014df612b826103c94dee0a884dca6f3177c2ed8556a6ef016415553758bba177c26b53738cc6197c433537187da054426d536f87da136a9b6c64d009a1a0c03f936b935a22a64c788a8a6d300cc0ec808ea6cf0dfc0cf81a7011d4d961f48659083d49b632d82a6920b49b4482465181ce0c2a1b2c6510e920d9430882a1113e269a9b1c6b901720b829b0c86b0eda205a9afc27501aa04d29aec643052d4d6e3158682a3f71a8435391faa6b30c649abc7050e02188a1f9c3df07e54d56144809b05a54d4e5438b810182318247dc2e911f54d4644483dca69f10d431583f6a69b4d347ee811120a94d3608981151f214d2e01f817ea69335dc6c285931af94d1e15f82b120914d167e48fd505663eda9a1cfc51fda0acc817534190da205a99fd0f90572464299ec02d266d4cee14480a705a54ce617d92f0a66f18bc1fc48fb8c5e1a841ef8289013600b416988fb07f124e64c78938a66b1914999c04305294cc63218784a65f00ec147532d8fae146c0ed8093079a1e1a995c8372653144c3c353279276230e49688c2a64b010c14953238c36187440253218c2a185c40252438cca490a98fc16d042511fe2ed84a301ee11fa98ec6ef07ae0cac0738308a63703d409a53198dde1b0c39053178ba621d424c85eca62b0f7c31783f4a627044454f52b981364ae2988c7f510ee219a987c3e90bc2177c21140e1850603823edc7cb0fb6219a986c0a705a124464f08910a61731e43618d80a61300fc14a530784f64c1607b8132a607056c26f436b87aa0daa980c02907ea01ec97fc8a312654bf631c8292a5f700a41fa52f987d2017c0808422a5ef0dbc92152f58c724bce17892f180760a4a977c0af08a14bb64f88904a5d7264c974c9e911a94b9e93689568feb1fd43f98622a5cb0a04070c0f5026d037606e801501c14b8e0578452a5c3220c1cd83dca5bf1ad422787fb0c4504e61408138a5bb1bbc1948722a5b71bbc14d830aa4e717840809272a5b302bc22a49999336266296bc3d505361bbc185824906d94b563f881f107514b4e40086f710cd4b4614283dca59f1d7c0ad834ca59b03d4965c28102614abe30892af0d994b26329805308214b1e0fd80209147278c45152c58dfa1cea961c7f910cd4b0611b80dea57f21e441d52bd92f227c446352bb90261b3295cc0250222031a95bc88d12614ad641c86e0a5671864309841ea5631844957c9b113c2267a956c69f0d914aae35082e90d914aa61d98264a54f0fd4952c6cd254324d44dac9d1136923ee95088faa5471ea40d5837c9297252c950c9e112614a7e38584aca53b083c064529b83a2071413252998c6200bc27a83f8a52f1cb43938866a52b09ac12785eb11be27c44c85293823e279c4f488b6918326f446047cf9296278445647c58f8a1f3c4335291841e032a947c18f0f264a360e0928b8f824a26467899b13b94a1e37d873aa50b0954129831d10c20dfa941c6fd06394a061ea818d0f2a0db43e0891b13e2274a0c4c7f70b11060e31c82908127062400b81828123024c0098090a4ff1a3493ec7c924f71f64433527787d649da39fc65b0d9f0dcc03082aa8d971b3c30086ca8e731ce442b873ea4f31a7c36652778d7202e42295275829a052c13252738e0e11fa938c5e10e0e120a479c5e108fd227e44f88f2a4df214439189ef24db27c44df493d93c2252a446c88d127926a649e89e1135114861f38520a4d7278447d5155834209924b9c6a10d3e455244bc89712e5001e0038001135719342074891912226aa934c6830c0e1dca49fc891127d499e1f3851907f90ffe1f3864507fd49964a789d112e1498e44d88fea4c31b3492fc94b13c226c292ec6cd0d92496e436872291db278c476525985fa417a290c6410a41254e1f3863707fd148629084009137226c4a9525791da278c47e52558a32494e1f3840091d72784475525187ce0ffa927c64f0d0549360a88503030d492e4cb88bb938e22ea372c27501a208e20d4c1a503520082370c6e50c2a1b820d1c1a703460082924c19d03360082923c7f703f21622922c73b0c661cf2921c0650555490649189f113c91e360a7834c822f030408b47878f1a185c3c3523f8e321c548f6523d829e1d541a6523b83ea07e422a5239a47245c438c91d6a4731c54388916ea46748cc91a92379a5212645435235892612246ab52339afa2a8424a8d2aa4632164917c05d00c20992916c039030d) (ReplayFast.packedGroup 6 0x45562ef9154a8a7221c39e54519292265aa27c17702e20082a26c2cd0755512e4ae89a4a637222413c85fd046e4c6aa24c9a3288f25ec297544580ea047aa21c27100ea51062f793b503814f5e43a93d7262d50fe01e83fca87b0c5c18e870105c150ee46588b8a8734ba44c98400a86f492c2f7543581de118aa06c5a1281950ce401858ca81b09ac24c833101824c5ca068997048a22ec08e54318dae188aa17c58d0b16132c2e7542d880a50ae3cb81970a5d50a613d8130a8131bb4a0454278072036216bc2d7063550964c088d291c34ba447049ed9032237646e89eca847067c1bf542180b20aa2a0fd3d70bd9507632d82a8a83718f41fd5419831e07022e0c2790b8217f2a0bc63f052150560fc858a93d71994210492d925a27aaa06c26b2819504e139817904714fde9fd872093e71fa44f986ef059a26fc976892327ee0c22392c16904251c7e39288410e3d504607a831aa81f00d414a540da62e4bac10a540b81ea4ecaa04c0e908c1501e31a8692a80b02bc06f54038fee162aa00c03527954ffe97488c8a7fb0e0c1ee53fba7de17ba9fcc40508714fde12283aaa7eb4f1404653f383c608dc09c53f18dda1c8a9f7c99913914dfe9bf811ea7db03d416b93b2a7d71c1c18d53e992ae118a9f3c6590d254f9647c89caa7c70bec99753e18c6e0fea9efc11f26fe1c8a9eec897126d4f6e1df834e8ae31f9c2b853d98bd24f5e40c93d5939a264a9e9d3172496047a9e8c4cd069d4f3e49c88e491cf240447353cd807e4f2e31c8294a79326844c853c784ee0f729e2c05500ae0992347c6330d1d4f0e13e83dca73b093c4d25395823a1c849bfc8bd13954db637d8480a69f03a408f53378df61cf298cc035051d4c3643785a10bd14c06274909ca5f73e347f682e91f914b7e82e91bf05d2451a96dc9c50e414b5e37e8318925724ac4ce52bb92460ea295cc15b0ebe0d3a953cfed0c5e3f7a94ac28926fd4a462e99294a5030f7c95352698c5249a21b2c28706c927e6217936c93ef0f7c98049f586524b5a2f5c8730bd527ce436931893e300ac94849ef8c5a4aea4f4c32925b5279e1c7928093c717749ce49e18baa4e524ecc029269d19461eb865093a30f7c99b49c787be4bea4d5c6a72619266e17492b8931f221c39d498387c226aa497c3eb25bd0c261eb830885a70a2416942d585120b52168c28905a111261f184488bdb174c2f6440b87c2102a208c3e108210db61ea836c85430a1c150429f850e0a7a185c3d7061511161f1844486d30f541b4436787aa0d9a1d3c3d3074d0c361eb830c868b0a2c1a243f587be0fd21f8c3df07e10fe61ef83f8898b0f94262440d87c21032207c3e1081d104e1f0841289830f9426044c987ca1322261c3e5098515ce2ea857288c3176423048df925e237a495c92f125524864978920923324bc48c48f9925e23e2468c92f11a122f649788bc849f266c1274977933625da46dc99b11b525764cd895c925b266c4c148cf9336233a008c92d002122ce49688b2915724b44554899931e22624c5c98f131525a64c789689163263c45849c5938e27124adc9c712b525264e3894891ef271c47b497593b225d248bc9d9122d25ee4ec897a928f27644a349cd93d2279a492c9e9124924564f48914920727a448149a193e2268244ec9f1113926064f8898092f327c44bc495793e2255a491c9f11245246e4f8891a937b26f44e64989937a26224c3c9d1130d25964e88964929f27444a7490f93a2243a457c9d1115d06664f1819892c7278c4b1490d93c62432474c9e111d1222e4f0888a92db27844b6485193f221424d3c9f310a126964fb8850934727d442849a193de2142308c9a30c21267e4d0861091d3267c30848e7934e1842472c9a50c21093e473824e91c7239412748df91d2093a462c8e3049d227646f824e833323140cc4011913a004244cc8990021225644a80109127224c008488f911e0042445c88b0021235613585d30bda264c4f488d503d2084c4f387e9102e26444f8892306ae0ea21d2c3d307490ea61e983a887570f4c1d545718baa15c2295c5d70a5514b62eb852c8a5f175c29744658bb21192231c5d908c5110e1f18442888f0f8c223444187c61102263c3e5098d17a62e985ea8bcf174c2f344018ba617a21f3c3e7080106262ee8188a7830a149a8537b87da4dea97bc66525ed4c5e1389316a6771a9c99d531b85024c6a977c3eb25dd4c0e3af9302a5b30fac96c529987be4a62959c05b25654b561e992d4a5c70fac97152c987c24b229dfc03d24a1495631b9254a48f16ec92353bd807e0a3a933c04124cd120e2f084828b0b17742c243fd87ce0ff21fdc3e707f5115e1f5845688a30fac228444f87d6113a23ec5e108f911ee2f0847a8903178424044d787da135a26fc3ed09bd13661f684d888430fa4210453d8bbe14f2211c3e90845107e1f4841e88370fa420d441d87d21072229c3eb08a511561f5845489bb0fb426e458d8bba16322c4c5dd0b11161e2ee85868b1717742c5523b87d648ea2fec5db0bf94e961f493a4852718fc149537587da4dd29ddc6432611254e01e89528a43010429053b9826e017415453b7837a4ed64ca88cb93b2232a08bc2690182045c1228210a7671bf418d4089862e03f407a808891c3238412753b1805e0fda9d7c6350d1e)) (q (ReplayFast.packedGroup 6 0x7e42e755fd83f21632afdc55d0f3a1552afcc69f2bef1c4436455f590261692af9c64d085e013420755f1813a1a7c22255ef8d420ba49aa55ed86de0aaaaf5c64f299d57a6326842f0d0523b6476888eabcf0dbc1a655e58f5253c2af1c6150c26119c20f95e18036114a930c09d0d3e49842224339853e0ce448788eeabbf4f741fc55dd9342274c3e055db803e036aaecc7d72655575e0a4874d098d5756419863b0f15574e195829eaba31f5c3c455cf8fae1e1aae6c5152929572e30a861f0f0557262b084c6913f227c49d55c78d421b22ae2c01b01b555d60189574ab87005c00f80d8ab830fe495086c8866f0c1419b55bf8d4227baadec561088d56ee21b864d009a1a0403e8491081d49e6064859b24f156d632695b4ab7301f4adbd36b0d0156d621587190d0156ce4dc88b12b1556c647f88b12aa556be3a9936eab5b1cec34655ab8fa61a32ad4c02907ee4bfc03e533b8a024dba473c6a711ce4ceaad3c2c1005224ec49988ab112201fc1c7935aab4b004c14b55a38c361b8aad0c91d1189567e30d86daab3b0524445559b806607640455599831e53acacbd2890379194619594c5120a1942acac63b10661e0aac9c04d00fd564630f8784ab1f1d4c0a8850f26dd563602681b700fd562e04d80c6ab1304ac2f884b2ab0f1c4c340558592fa2692ac1c6a111d1560600b9252aaff186c229557d92fa14baabdc56117214a7e22c8105253d55e63328065055955de35692d8aaeb022cab9c01b01b155c62339276aadf1934205556d8aea4b62ab5c5312ad3016c2105567814e1a9c2235565813a0322ab1c64107f555862f88554aabf1d4c3c1555d8d5a1b6a92ac04124a9556e2528136aab3010c1fe55578c4e555638986c8aaa7026c06455518be2173aaa7c8070f15553627083faaa9718d43c4522d846648b2aa4c42f0c9a551e0268410aa8b19041f35543884e19349ad55418a624dc2a9fc5312a7b1964210553b8e9a0524262553982a20612a9bc6410a2e0f9aa9ac6172a67005c14a5531806e4942a97c75326f554b69259504aa5700d4a94c6430529549e02c82a4a98b1bbca62536d894a4db2a92c3d30fd22682a91c61d083e135626a853c8eb31d743ac43698f2a0cfc1c48368aa431fa440c551f8be212aaa8ec8850506129c2fe551b8f261ee2a8cd38b0f85545e0779464aa2b21544308736aa271e4c0c7852ea97309c407494b90bdd5446025802900fe4bfc1f948038406200c2c454af90de52baa87c26f00ea12549da550d81e203cc01041f383ea07cca85c087010a0082a84c1e90fd20ea2a4dc2852935541e3d38380a8e709c42479472aa0b09c424a85eeaa071e5c0cb836caa03168410a54ff831e1e4c29654fd923a249aa7cc925134d26768cd8429232124862f794f91242267246cc9c511b153ee05680dea9d30e3ca7454f9871e06343ca836ca6174c2c6be54f78f2653ac4ee899912fa17bc11d852ca9eb164c2d08b62a9e719d461b53f18cee4fc2a78c1ab0a792b1e2c98ac6a9df1f9ca0f54ed84de0702a75c7930f7953a60c694de82ab05640aa8264a9cf132c2ad54e59656168456054e38066060267ac18f19e9538600a801b011d537e439944184de5102a6ec0130036037aa6dc1f704c953662da85fca8db01d4a3654d78e0e040424054a3832e528aa6ac0ad29a95226a4483f4a9ab1abc16f54d385be02c40568134a9a31d543c449bf83d6166498f4697934226fa34ac6950c261a5aa2cc6ef01ce234c46c92ed11762714a2c546ba8b64e56925811c923f21d413893948547065c3cb824f123e0daa0bdc0fd05460c720b9c17302f60082471c8e3023950de1389437023d042e134816700ea51ac0e1410983d20f4c134810b0422042408788d7918a232c0dc410b91ae234c465889d021606e2a67c04b0541529e38394a6a99b01d40e054cb8d6e0b82a64c16704ce084aa63c7e7103153161958720a987233c48f54c182ce52fe19f88db8fd207a41d488db042552f66bf85a1172d235643788d4a97700cc04554b988c2256e4ad8996a96f0cfc96a54b58b3a09bca5754b3829e0d2296dc59d25b552c61998331177152be2f493d5a7aa205aa56c36b2957248442854a989be148aa0fc86f283d529e080831ca94b092408f54a38f2e0daaa50c01d02fd527e3b8816d21c94ffe9ff8210a88f511c4ac495f91be257aa4ec1fd04c9526e44485fca933214c42b858b1253096c47948db91b624a24f6c1e90fd227b410a549791962312a4ac1db01254b6e3618331093221bc98b93d7132e211c96d549391ba205a46ac5a111a9524612d858aa91f22444cf545fa8be111a92ec8ad116223a44dc86eb24ba192c4d053eb82024faaa46c0c7291722cc49d4899913223faa44c683290f2244499548585f24b12a41c27928a9520601993c5004151fe12d8136a8fb00dc1fe547b8c860a42a3cc28f0522005430a82dea8ef00d4a3ac63f052d51ce074811ca72b1bb407493948b8321ec2e054718c721a4aa37c1f303ea0082a36c18d0381238e45d88e2937f26fc390546ba876047a9dac5ef276a070aa34c8b31375519e3d08866a8cb1bd423047598eb2219aa31c6f50611518601f8296a8bf226c472545d805a03224a3c9470871516e2d0886f0bd9516696e86510572047aa2bc1e90fd20eaaa2ac8850bf9) (q (ReplayFast.packedGroup 6 0x1784b1748bf9efe22fcb3f55a38c26568aabdc63d277d4b562ed85dd2ca122fe7bf851d1e96177496a96931ee655ec78d88bf2c923d9ca09c56109c6358245fc8bf0a023d9a45fd6932af6146c7b9851d1e96158456180bd04ba504c2708f1b005a02741f196590bbe17742f08e5f041e05044ff8b9d02de2e0c45f840511163cd4022841caaf7145cb49863b0a3a3d2c7b980bd0bbe095c12e85dd24a6148400b8e5f04721364107957b1ecd5a4e41996918a265a4296acf7f2d263dccb18969725a95a6e56181e306b23bf2b4cc51107f55a5e2ed85dd040e5a5641c85caad273e0c28e8f4b013a3dfcb4b96952c72397c10780c9116624ecb495697805600b472f96971e355a561718f830bbe1774b4a96972d323d9c0a884df0c2e5182b4ccf831e3613bc31883f9127622ac498896d127a14747a5809d158659642ee87430ac2110c26395d702763b94b4c81db03b2153c77e8dfb2d363cd420295930726351ab4dc2610bbe218c2f093a508360dfc30e834cad3314747a58f831e3613bcb4c56978a3a3e0cb4b8f670a3213947a5969990be5862b4bc50d2c9d5a561718e5f2d2a3c6c31e9324ad2b13cc107835725323b9449d967311863d9c0a0816ead273dfc94c8f1b0c8a010c17e82968a3b1474b368f66ab7f0ba4adf566d8bbe17742f08451089e007c573c61f09bd14762ee85e10a3a4bbc716451d87ca5a3c74f8ae71cbe58d47bf82e90a3a3dccb3696932d2a0f24b328f83102613946495695ad1e0f945738e5f2c6a3dfc28e8f732d2600fc2ee85e1030e007c22b861505295a4e74f84e105d21a849dd8f8313de26e449c933d266a3c6ab36cae71cbe58d428e885f10b259b228ecae71cbe176c2ee82352d26171c40384e10a3a59a478d56938bb617742e556918bb617742e2568f8bba178405c86b908ad5a3641b85c8ad171d541a74ae795ce5a26b1a8f7e95cf057c57396891e365a2cb4685112d095a367c186bd017a217c42c825704ba3dcc11c883b10262e62b45c5172d095a26015814107ca13ac993933c95cf176c2ee8207041e3dcc5738f83106e172a573c20f1ee6081c2769689041e3dcc10385db0bba171cb348ae6ad13176c2ee88070b955a0eb278f6695d30d5c72f4ac395d2201c56185db0bba17142e5820725ab138428a851109fa144c72f8f1b1ece3e0c017929902824c9a574c5db164a2b0cb448b2b0b862b0413585dd164607ac2708ae92d063dfc2c788371f06145428884011cbe3c6c4c88993005e274449192e906ae24c410a8ee525aa49ac58495ef075a3a7ab44d6590bbe17745918b1f096e3d9c9ba84db2c9e1d4c7728e5f2d0f0d5c7c156858bba1784228844f002a1854929568390ca21642ed84850e6a5a0c592848d164d5a0e2f08b1c81db03ac076888aacfb275c3e04ae9965620e45614ae78a223c6a561d67d16563dcc2ed85dd2cfa2b0c57483c915cd2ba61718ae91ee6176c2ee967d15863b2c171825704ba599411c568184ae0974b1c8293047159fe1498e2c9d97190c9784b3585c22bbe00a829695d33dcc7c18b351cbe2bbc40996391efd2b9e2ed85dd15ce164c5744aef966a397cb1c8f7f1ee6176c2ee967d158608c47168ecb05d60f245774b3584ae3dcc2ed85dd2cfa2b0c12e815f04723e0c27983571dca0a4c99c96731efe19144098523166959f642f88592cfa58fc41d567dacde397c7b9825704ba190c99c8e2d0472083c560567b8ac259e69778f4aacef176c2ef96758f5a156ab39c5df0bba5912b38c5df0bba178420d841d0c36006c22b566f90be2164b1c966d90762cf61e596649673010428c818495872b0c59e8b370b422ce259ec5950b362cf2b35c85904ae0f72b34c5dd0bc24bbc227927708a258d471686990c363a7c00d8f7f261e0ba479a83e10c5e4a9499e546381de518ab33c5df0bba35ac2c98d72accb00fc9ae56638bba176c11a85c6a64f4c9c0b75659acb258fcb2f56618e6e098c12b863d2a624efc098565f90ca216439b56598bb6177c6b696610bbe1784b2c85db0bc2597ab30c5df1add597e2548f5aacbb4fbc39154f98fe253e4a5b565b847617bab2cc48d092634cab2bc1050961595620e841b0026184c9285653860a0a7ab28c8330b89593e2ef85dd2c8d59360a7934aac97138427a84eb1c6a3894b24c75326e9591e0a884d8ac8b0fb498156438c7e503ab20c2350b9158fe17e9416aba71a04ae9807cac7b177c2f095932a2258ee70c93a51c1558e617e96378c7e5182b1ac5dd0bc258ce356844eac63176c2ee88390b8958be02d841cac5b31e4b15c59318ed58a618080dcab831a7c563c62f2b812b1613e839f07b927ae03289ea8bd7174c2ce876b0bd64e2c3de4ac395862b1c56252c390f24b0ab13d4870d014cee0aa933aab0f0afcac354ad80a60a7a379c29f05421bcc3ca94acab7b0274ade56258c1a131ab11c141041e1584aa984c712da22b2b10c8610e69587e262800b08214ac695895f6ac3312d42c79618ac3b20e4b0b561b8fee1612b0cc5850ac23582b0bc6af05ee1b8ab0ac6af0dbd584e3d28622ac231ab4229560f85be186c154560d8d721152b05c5f10951582603480c2ac0f1c2c259529f8d3e57c4b02929f0d91581604e80c6ac070f940a380998132222ab00c55d2bf621fc43341e183c2073c13255ff8b8a) (ReplayFast.packedGroup 6 0x397a050cefd101a3c6c5748e2d005a15cc270806f1bf63dcc2808f670282180c1fc8931127624f44b688b3098e117c3068e9f2b7a0282301c57300de3bf45748dfb0a023d9c0a08f73101a3c6c71684e10c02180c31784c71efe25c44a795bd2c6a3d2a6fdc5730a2601ba5b1c57300de144c6fd8f351cbe3bf44068f1b15d238b401683df0ae61384037825704ba17747b9823916c614047b38f5b267a0fe47bf86032c6a0bcc7a596231d3d3d6e2b9806f15d23cd42808f671ee6397c4068f1b1c5a00b4498893b1166117c0648e9f013a028279ac5730a3601ba6fdc57300de37ec28d8e5e9bf72ba4716857300de083c2898f7288bf2ba4716809b0512203478d802d07be01bc22f820f0282554c062888b05c60ba40348f7f1bf618ec01a82969dfb203478d8ae91c5a00b42b984e100de1404289851b1ece3dcc72f8561041e3d2cb4796351d3e3dfc772c2e919ff554ca4589d095d315cc03785dd0bc214042898f671ee633fcb3d8ae899ff01bc2b9851b1cbe117c2ed85df035e3b942ad87d71dfa06dc6fd8031101a3c6c2f0841d01163cd409584251eb52ba603785730a36397c22f85db0bbe06bc772855b0fae3bf40db8dfb15d2098443185dd0bc2016c02c8f3506fe10141c38cfe9dcb15cc03785131ee614047b38dc91e9636862b08da09b9317742f092ee9b4317746934ba38bba17846aa4ae98bba1784574967897431ee45c1c9d713452ba603785730a263dcc2808f670bbe17742b08d6a901b15cc28b806e81435a3c7a5406f81423c6c03789ff1ee615cc27f8f67112a3d6c2ee85e125de3d2c2b0880c93ff1444b49489590ca21642ed85e109565984254480d8bba17846aa85db1aea121c693406f81423c6c03796511e6a38b422f81af0bb6177c12b825d0bba17842aa851109fe14647b98f671cbe08e4107880d1e9615845ce8ba3080a2e0a406c5dd0bc2113c30a953080df028478d806f1e965a142888f731c5a095c12e85191cbe08e410785df0bc22e2c5c796711702101479a406f9c5a37ec01280a11e3620347c1845f035e095c12e85dd07c602745748f730a3a13fc28c8f671cbe08e43a185610282083c4ff8b83098e01bc44b889495d3028478d845f035e176c2ef85110aa914162ef85dd0a0a260626c9375003a224e30e930e9033224c4a795f0901b13842b9c45f035e14762ed85df0aa902867c180a109c25a0a050c0a1005a4f8c71640a19f0618c41f7845f07f224dc4de851d15d212d43a18da102be0504772877306b2059c2b980a1101a58fc7bf45739f06176c7b985230b26204c5d096811efd02861fc893112da131449d83df0b1e1f9c403845f031e22cc6e485db0ba217742e582371c5a15cc13785e90142264c0f7856d139a03247a5881905d25a3c74f45738bb617846ab8d29080a3cd4b3896a5013a3d2a050c26f0bd226544c888cb130222740e085730142041c0624ee588be3e0c57487430c620fe4498896d1b420504262815f096a0fbc0d785db0f5a1e4c9bc85230b1e0d643b681671dca09bc43985e92cb34e2c3e04ee59b02170c5c94da19b42397c7c18ae90a3a1db47728f730ac259a47a54ee5846a117c0d793a69b433e0c57487430a3a18c41fc8937137a1dcc6d08e5f100e3dcc2ed85dd0a2a17126d0c56110265a247a54ae99f06177c2ee8ae88a3b3e0c2ef85dd0a3a2ba67b383ed26063b945078ae8918b25ec462451d9f0618c41fc8937137a24c44b6845f035e1d0c26084c70282397c28e8f732d0e36843b987ad2cb15a1e22f81af10b2218c1c187e12cb314549bc4da19ee6397c22f85db0bba368428a8d9a9b43063c137886f276e17a228ec45f1f0618c41fc8937137a1d0c28e8da11efd4a3e1cb928e9b4318c41fc893112da1d0c26381412c72397a45fc0130839147631881af0bb6177c40996750ee5117e28e8f4b117e1a7c6d08f1b08be3dccb2c8f670ac2138cb4b96871f061d0c263800d000a111cb4dc94b13a15a5e34f8971112e253c49b844700062742b43d6872776397ab43cda11e36117c7b996591ece138c28e8f4b0ac222fc34f802f02822744498893d12da56f422384c71c5a029c3a18e9f1f060bd4765565988be3dcc45f8da11e36177c2ee83ed26063b945078e5f005e13c409f89d11276230c0b7820f06ae38b47c18ac385f63b2a507c5032c9d117eb4b969d0a3a3d2c22f80a71d3e027471680952d2e144c7c183571dca0bec1d69339141b1854170445fad2e144cb4f893b1186368478d96a31cbe00bcb4b84e12cb214747a588bf0d3e24c449e84472d0e3d9c25f816f0ada11142c783e3158637242ed8f830a9e5a6c6fd96a51e6a14a4202804d08be00445068a0f10e64a42b52c5df0bc24e9420e8e81008a0a1c0085687ad2e177c2ee83ed2606141cb438ee4ad471454b4b56a180b64c3ab4fd69709c222fc6d08f1b13a200bcb4ec5151cbd5a0e27a84e92d06397ab4bc5dd0bb65a726d0c5db0bba5a5c6d0969d8b8a0f342e356938bb6177411b85c6a727076c3f093929b435a5cac08f672d263e0c45f86bd0a3a3d2c42f88590bba3dcc41d84e50ac2204c6d05697ab023d9cb498f830a3a3d2c45f86bd10be21642ee85111ee620ec2b088131af5560627f85dd0bbe13649ba86172b015a4e3208ac30a2e0f9c290967fa6fa1f5c9c956518bbe)))) (q (q (ReplayFast.packedGroup 6 0x178404e81931b8a3dbc0a384ef086a27640998931127624cc44688eb127a22ac4598891088e1114106856708c2050c79693a51cf6193c02595eb053e544434186810f2a1bbc0c687b30ad1050e326804d08ba050c2084461857e3b020c9c02d09c656f44a583f8828f01bc3158a0f0bb6177c7b78df309de0764b2883f91e5a24cc448855b1c5a1eb473d954305663b02075c0eb141e3d0c34f96391ed5050e341807f0f5e1eccac294fe826700b431583f9127622cc25f40eb8c1a15ac050800f005a01bc31585d109c60fe4498893b12da22cc0c98dc31ea6203c6f5843501d6131c0068143028e2e8c3788133041a118425fc107018e119617193bc88c3257c230420d805a083408680c4826702f41318257090a04440998a8681d710d46e1802d0c56138c1fc8933112224c4475888d0c0a177c2e885e10fda159407595f31e4e4e9473b804b057257ac14f95110d0656a434087950dde06343d98107021a4e72075c4351b86174479a86f10aca1fb4016862b09c60fe449b89bd127622cc498896d111a18342c987730f5e1ecc4d089a51322257407584650bca14a425f40eb847a03ac6df85ee8bcb257412785e508c1203e05081931ea615ac007806f0c1a203a79ac5db1a5112fe30686052c3d102625f8409111536fe01685951b7d3c2ea4b81ba9c5b076442c85db0bbe218c2ad8f350fc1203e016862b09c60fe449b89bd03b2176c2ef9675101d36fe24780c4901f1dcc40996391e9d064e050869f0d4e064c7c3866d1d4d064e30680a10ad6003c271802d00de18ac1fc893112da158426381470982064c09d893d013a110c34f8937131226f449d88b30ba236fc01981d91c5a1dcc407817f040e03142d3848f01d209c42f78991113a58e46e54e2d83b259da6dfc0a10ad6003c03785610d4e1a7c2ee8dbf086a349a6dfcdd70cda37fa007c06f0bb6177c7858f23001e1eb43db8e2d1ddd226e2ef85e10c9e1934404ce73274a3c1a007cf23141e3c4c037809d0c5213942b0874307c636fc2e88f5b0982131c00781931e9656f44a8889b137a23943b986490c961934404880f28913d6e4b8894f088e3d2e34f96391e3d15a62b4856727393cd601981d71d3f01640474a158bbe178474493a51e7928465078f628ad702842b5806f1ef6284428c8f170c5213841fc8933112224ec4598573142a1eb474f8df7086a2ba43414e9f9e8e3c5c04e80330ae6176c2f08e9f1eb212ac08280c71e370b8c1474e9f8bb61784218867d1a4212346944a15814215ac0378f7b1422146478b862909c20fe449988910bb6177c50a87b71df238b60ed855a9937176c2f095a90d022e7e082870b095d28560378f17142615cc3148683142a37dc574c2bf1d8928562ed85df03b2156a509c5db0bbe10d42ad81d91bed284601685191e2d15ae2b5802d004a3c5ca3e8df68ad73d1c04e83e31ef601bcb278f630c52177c2ee92671dfa3c5c6fb84e9086a271c6af8d61142215ac498451d90b2218c9c9851c8cdb18fc17994608ae7177c2f0864f0c9a117e73f93a51e61028603780a1173e148464d857308be3c5a2b5c4bf111612e4798804d1dfa37da25cc0450bbe178420e445f805a01bc31596491ec602741f185df0bba178422f8d5f1ac2354450883f9097a12fc21e8931111623a4022840915d1117e22f802d00de18acb248f63013a219442c85db0bbe58e47bb84b90ad612dc25d8d6d142619b439b8d6e8cdb1a7c6e383e30bb617442f0870b0e2221d43898f590bce12bc4c88997020a271492e960489731a7c31583e30bbe177450a8d6b088e12e449e889b126226c447283f50cda1b222b9cc9b10be3c6c3158f351c5a15ca285c5db0bba16642854e2dac9200b4315809d0bb6177477e8df3086a0fd449d88b308be3a7c28580c88ae759242b98e2d1ed53cd627196189e37592442f85db0bba3c4c2b096191aea16742cf8d7b17220f3cb324efd8bb6177c0ec85549d3f0274b2485db0bbe15842cc8f1308be18ac01680c9116624ec1fa84350aaa07646f94e5fa7de1c82716c5db0bba35846b18593106a35a264dd6491e863d1c78584e30bb6177422f8d611ac631cc2c985951ad20f3c5c64b9fac9202f412b825d0bba396c72782391cae158464d8b9f09c6391c6fdd5452cfe147264dce4f1cb6592472b856110be58642ed85dd0a17167c6ba40a1817a01bc12b825d09c2146c72d8e4f047202847318e2d1936142c723862b005a0fe449882fd1bf5326e72d80bd04ae097411c8e570ac20bf42ed85dd193253d441a8c9a9c5b146c72d8e4f0142398c71689311cb602f412b825d04720284731883505c618ec27083d10a02395c72f8e41075a0b9671d82e51c7d397e2b082e32bae25c44a795bd0c020a5c011804307f2391a716c2e3017a095c12e82391c9e396c6fdc83512da24f427083d10a02395c2b095bd2bae1a9c72083ad1c75028604e84e100de177c2ee86270d3e37ec72b850b0ea6391c26f802d07f2005c498893b126a24f445989b5088e0284171935c9bf71a7c1f184e100de56f449e893113624cf472386411bf60b8c9924dfb8d3e189c5b1d5551c7d15ce01683f9126224ec49a893d116626d42b94ae98c8e4c3c798480d8eaa180e0a7834e8ae7027434f84470142117e17196648143027493c406f80de2d8c17180a12cca) (q (ReplayFast.packedGroup 6 0x24ec3db82c111563a9cac9807f0c861e2474980451125283e01686270a2a01441fa8efd084e10d4b388de680a31a84174809b005a0142295c6270a2a14ac25d8ea68cd7521c9ad452b881e3a641ef85db0bba13a499e8937137a14ac3b9456b8de601bc313968f0cd615ac74d8e9107be283c74c84e3267a24dc4de8a130e86257a509d68f27763a9a4d2ce93274a39a24afc8130ee51ebe1d188fa8ad70ba414486f300de189cb478a0f0f5e26944af8f1307ca17944d8856b1d61257e03786f3141e1ebc4d2862712be22bc3a093bb1ede138c3a688fb1dd60e8c30149a580de193c32693bb142922be01683df0d420ba4144861111d24abc45789312aa6168c99e495fa7763dea408c207030d1ebe35082890c4e1ebc1ef87650ae63d8c274880f8e864f3c99e47af8d420ba414486271e26226c3d78f168cd71bcc03786272d1e283c9dd866b1d223c4c44d8f171e460a2417486a10f5f0f9440986a58e864aba335c7ad0c4e5a3c21d802d0f220fd449d8935116626d43358e9b1d4e1edc74681db0d4a0bac74546a58bba17844f7869908ae025400f80c9040e4d2a335c02d05d21ebc33586a48f23176c2ef8427086a59c42ad81d91bcd19ae35082e9013600b431385db0ba217742f092810cd60fd4408880b0f2224c449d893524d622cc4da95ef05a2554cac595f70d920f4c2cd85a101ce1c346c8944b28c91a963d68f7b14261a923d7c2e9005a283c3d687651ec6284c3a1866a8ecb0f7c27795bf25424cf2352c6a10f5a189c940866b100e1d04998466b8d420a2431383df07ea24c449a88e9136a19ac36446a3801e01bc73186a30c561bcc78f46a380de003c731966d1ed65a3c75186a30de217742f0844f0d3218543798f1f005a1a9449883f48d4b0a2435282e328c11bce28c968486730c1419c46f18bbe1784327864d097d1a961f2926b11d24d543a6874307463b9c4068f868d4759c479c842f084e37fc78f85191df904ce09984271c9519b649d88b32b151796350926b11d257bc3a6874307463b6c4068f228b8712a4729456b9e3e3a4435095548ad3053c0bf456787f2522c064452b900e5902294c69f013a01462ed85dd127624d44598528801f14ac0289663001d14ae007851500a114a64da80c90d9a081c40385c88a3b10d44e345058c9e012c15c829e897f3ce49d28e84897708d42ed85dd0a3e5a3222ec4352b4d111e35782e0887b10d421384311e5259446f7440f8a12593a0c8c42707ed03aea4583f480a3003c7278051032203aa106c2eb1c7d06460c88e47005a01bc315842707ea24d44da893b116602742ed85dd0bc208342e385c52c62081c4038e63018a1a7c5cf86c4841b0644723802d00de18ac21383f51266224449b89bd127622cc04e84450bb617742f084e10a2613f47338e570e86083433e87730e16201c25785cb020a081c062420d9c8e00b4315842707ea24c4446809d07c611142ee87ad0f6e390c1068dd3009a57cc2088d2714161022106c5db0bbe078c2ad4191912a03ae0378e5308b610ac2f08d2080a3014499a8e4680a3003c72780510bc2177c72593a51c720a1c1f1806f088a18ac016813303220fd449c96311cc61a7c10688e5100e1d049ba8e57097603aa0c8c06f1c9604cc016862b0bc2177c9d28e39088a13841fc893311220644b288dd3009656a464d81111ca5083649a89b50c561a7c0c9c0a10d8906461598e3e81d7393c725806f01d604ce2ef85e1086a107402d8dd281d717842ef8e4b274a38e41438445005a18ac1fc893907c623943a08935136a24cc44880a10d8a19f43b287ad2662399a050c7131c7d0146725809d0b1e01bc2ed85dd0bc2028410380eb1c8e18ac016805109c2170c1fc8d751aaa35ec498893b127a22cc22380c50d3e1a942478271283d014672580eb1c8e01bc02896511ba50146016862b0bc2177c72593a51c720a1c04e83e3088a36ec2e882b9009610d402883f51cce24c4499964911d624f444588911cae0a84223819102921a0c34095a70d4a21c437940eb8bc2177c9d28e39050e02741f1806f088a176c2ee85051cae14442e29631106e398c73386270d3e1d0ca2f40a180de17842ef8e4b274a38e404e84451b76176c2e885dd2ca2374c01280a11c8e10d4028862b07ea399c4988513127a1724223883301d502862ed85dd0a22171a028c62900960ae4012809d086a0fd4498893b126623ac49e88ab11220a8414f8447088601f434186810f2a03bc37786a502221ecca258462801f01bc050800f1cb6393c0998e671cb6391c2778629005a0fe4498893d013a02f412b825d04720144223869f0325014622284ef0c5200b41fc8937137a24c444683e31b76177c2e885dd0ac2159c72b83ed260639041458745041a1ebc3d988e90d4610f44d2897d08ba14ac296842700a2103a22ec5db0bbe17846c78595173511162ef85e10c9e193471c93a51c9508363a287731026064eb1f8e62828f2e1c2ca8d488267177c2ee85e12b02395c2b081331c9635ac6aa84051a4d04ce2ef85e12ca903ae34f8e62801f028400785190a39003e2b580a100de217c42c8a0f001e0f7c315802d01d604cc7a18f5309c61d0c1fc8931028623a41448e950cda20ec7a788131439050e2ef85e10c9e193473b93a51e4d04ce016806f0c560f7c50785df0ba2) (ReplayFast.packedGroup 6 0x12fe023963f0326561c75a44458cd2028404b8893097e283c1f28445142a190c2b2856f0026010c98781470c3a276449988910ada1e222b7c6690142111450a86430aca12fc50783e5012e224c929814713b224cc448856d0f1218744a1456d812e224c21a80470f5a1f5c9ad82c1101d159625f8a0f09d60fec0a34445897e283c33480a109da12fc50785e10bbe4e9404b8893088a0afc73544bf8bbe17744c044458bb6177c1f284450f5a154a222c0971126011c2228683135a24e44ec9559028d111604b8893086a4cd40a341938bbe178425f41638a2e051e2ef85e11011050e0a78186812f025c076c613281d025e3348143012e03b440780a12a560d6450a4143ad4239d402c826110c60cf40a1837d0555050eb508a1e813f078c04740478cd2191c327864d008e224cb50809f014103b6b508a1a813f193c32680471126191ca07952b0c2e28541ac8357101e025c43282631cea0dbc1a6834b003a0eb418d82ac808f19a4050864d0c9e027c50a9335113610d40148a1d0c9617fc30385db0ba2177427a835707ee24c449d893712da230c45589bd012e59cc5078047028213140b784c7040e07ac46286710ee6201c2cd85cb0ae5011e327864d013e28541ab80972ce6283c99a889b086a00a42ff84f507ee24c44b6860702c6131c0da864d0c9e4cd444d809f142a13d40b18047143a06c42e8864b0c0e10d401485ff07ee24c44b68357012e59cc50784c50a5e25fc46f897b1266224432486090c1607bc2b6856f1116050c4d1963500da1ecc378870f0d0d025e2ef85e11425011e21a80290bfe0fdc498864d0c9e182430580471116025c9f18790813f03b4326864f266a226c21a8029143a192c2ff86070c12182c2ef85d10bc2064c2228b2d09c2144c28083f70ae6283c498814112da131426385610aca050cb478147036a06c4297897f11be011c445809f1349051e0a3864f0c9a2cb42808a0f0a2615cc30384e101da064c2228141266a226c21a80290bfe0fdc498896d098e1594262893b1156230c3eb8a1d0c96176c2e8816f0b2a23143388b3a828f193c3268b2d0a02283c28985730c0e13840768193088a050499a889b086a00a42ff83f7126225b42638565098a24ec45588c30fae287432585db0ba206bc0b78207118a19c40a34b2d8c9a193c0768193088a1f5c99a889b086a00a450e864b0bfe181c30285db0bbe1744b2487870aae283c40381af09d605041fb8931127624d44b688c3115626d426284c702de07ac462866f0ce2369c321829105c61b6436386f0918b020c03f82690092011c462852e81db19a4050864d0c9e203c5cd8a1505824cd444d84350052019c2ff815f036e4df432180ed09c2144c28083f70ae6283c49d8141118622ac0b7820f267258f2076c1b70c9a193c5cd8a1505824cd444d8435005228742ff86090c16176c2ee85e12c924de450787ad09d605041fb8b33165a2cc4498893b126603b446188ab112205bc03f868703d61654024887525212e7e28b9562973719a41ac80a096c713d42758a152c92283a50fce7503c600d474f4a1d8bbe17846e093a51b79286e73a80592bd9284e76e93a51cd9283e2ef85e11cf64e9479649ff8c8a4efa4a1c5df0bc2106a449c5df0bc2379c9d28dd4901f177c2f08ef3274a39ba3c8c5df0bc258ea379c8eb11411a9630f86170dc5184605682de83271f5c0c9456b9156250a0c9c1db0a364de2099c5dd0bc202bc22b40a18ad62b0c351856b01420a4c73140a18d4601bc0c98e47026602820c9c56b13fe064a050c6a30bc215ac2ee8e6725de393c34f83e30d4a01bc31484450de61e440508a1b0c211e4635e965e8de71a8c2b58e670d7a1a94037862910ca216439b85e10bba4bbc727869f07c611140508a1b291e19f2308c61111ca26d449c86c50ed60fc2352c5df0bba1d0c3a28e572c8a3902351c1930ad608cc2ed85dd0b8e14540c945e590ca21642ed85e10e6e12a22b5c193001e5a8c703452b8e26383a25dc88d2591103e14486272b05064e0c9966f0326103c007806f10ca216439b93bd09760bec71444bb897614ac38982fb1c6114ae2ed85dd269112ee17d8e0e8327103c007806f10be21642ef85dd0bc2381c2228e631cb6189c25d8e671076204c9778e4f07c61a7c50e8a1f1af6158472b93031c821d1430889b5032512ee0078ac31c0d103e00796390526381a028c5012c91003e0079635001e5a3c03786a30c4e103c2228e3b05121a8425d805109c213f428985111cae399c72383e5101d0146b478e3b0c4e5a14723802d026601441fa44bb881e003cb478e3b0d4601bc72d852b0976399c3b2856a897701bc351840f001e5a3c71d852b1cb612ec2b5d6851c8d12ee32186a105d21114313802d026612ec457452b9cb61a8417484450c4e13842958e670a02145c72b8e4707ca4cf449a89b516c514ae35082e905121d944098e4709fe395c1f286a489774a043a0954e881f01bc351800f0de615ac207968f0a56179425d8a0f1d3112eeb4787430976283c75345e5881e3c4c3a184bb1e4514ae20786272d1e176c2ee85e10a563a4444d8f130512026c17486a10a2a0f942f292b1115a26c47878efd0b8a171c6f18807040e00943638b9f018514ae313968f005a283c29585150f5a4de43c881af03b2076c1fa8dd71d1a))) (q (ReplayFast.packedGroup 6 0x282e02f8264940b281454f848b1aad281624a8487152d27e64fc849509262a824fcca9f092e35f24c0c27501e609924bfc4ef09ea438a4a1c9f912862604217897e928727e44a19005085640224fcca05130227e44bf4a05928640024fcc981086e47ca4bfc97f23f926062198980934b269421384252445269690f8431242d268e327829e930310d4214921492ff10dc21691f49287250c80e84272021250e21884252025237e21a84292249231612e88c18eb20d3a457c5e101ee0992372c2590dc9229e28094f09137261c4b8435f867e0d7a44ac2930e71224e37f862290c717f412882550b162174479480f8656039c24c9395262d1b9613a82390dca0334924480981d2124437684628fdb02dc2be84548f6702b417046f190ae217441d468384f6278ca8585dd293919c64418ac48c130a0c25381348ae709ac109456f90e653aa2b6c45b1ab1149e21393b0897f177c2ee85951ad512f62ef8b8e88c3164c595444582825722208c333023d058e3aa8784819719a4050815f02c619a405084450c861184065805104c2025c78981412a56378c217802708223bbc0db958d114e23040b793391c2a083c78b8513097d118606593352a56378c15f8eb082c7145c6fd40cb897a032c1c184611586025c213862b008e19a4050952b088a00bc0a083f7127624cc46188ab112256343418dcf0f5a4cac0b1820f072a05ba25ec4bd0197098406584118fae219413186432a520a4400982ef07960c6c998861d0551032e2b68ac3012e109c315866901960284a958445005e373c1fb8931127624cc44688ab11221042065c097084e011c3158669001e00ac22283f712662244341868110e224ec45988ab126225b449e888d08c205040af8ac30ec60f842ed825704ba1784321952b05220b8c2088db70ade149c2898df70472083c3058b4d16a6032c376848d2971149e43885df0ba217846078c170dda149c5c194ea8adf25b43a584c70ac61fb46fb88e90a262812208c0470d061a0443887ad02be1d8c2ed825704ba0134ac995bb082206bc0da94eb26f227742898999047217bc0b38b5288c32b0c04b84270c5601443b180470cd23894007802b088a0fdc498893b1266223445588910ade1184341868110e254ac6f9804d2b261044a7f94eb12f2274a230c0512a5611846f9456f8cd2003c0158097084e18ac22283f7127622ac2b982c10add15ce015958d0adf54ac6f944bd85820af425e456d9d5a0afca958dde897b54ac6ed42618cd2028433886f11d1215bc3a082610f5a190c3c442618c1239cc3158445012e109c2b786f11d1219c4334856d07ee24cc44885731cf6177c2ee954304c2366425e8d9e84c3098443187d71cde0dfc1c28cea8adf111404b86091ce6109c334856d0c560fdc498896d0ade15cc73d84c70ce224ec46185db0bba203c0b782070f6620242e48e7e901f1bc47448671088a025c3048e73084e19a42b6862b07ee24cc44881af26f21eb43eb9543072239ba404c445012e182473984270cd215b431583f7126225b42b785731cf6131c3788e890f6620dc73f47b38ce211142ed85951ac51bc63388445012e182473984270cd215b431583f7126a26d449b89bd127622ac498896d0ae639ec2b785db0bbe1d0c26383590de239bc40387b30ee639dc3d685610aae39fc0d781e31072375474295930d3e19dc36246f1808e15cc73d86091ce618ac33887430de11ece22280970c1239cc21386690ada18ac1fb893107c2011c2ee85e12d1e39a4144840f11d23a1434c863f05fa2bbc22b46f18bb617742f085c51cfe504c73b968f2c6a4bbc7348e85115e382a338c6712c7e3a12338c5731cf6111404b86091ce6109c334856d0c560fdc49886711cfe144c74487430de239dc1f080470f231a7c50588e88de3025c1f080472d1e58d4734840f1d0919c622280970c1239cc21386690ada18ac1fb893b116615cc73d85dd0bc2368473b968f08a258d49778e69012a3a1470582e92539182e2b096252b79182633488950ae639ec30485171d121d0c31485111cfe025c1f080470bba178473c860b1cee5a3c6e48e691c160a2422796350d323a1417492b08c1717742f0845b0ac23552304c445012e17843048e7908565a1473b845b1a61182633488948ae7177c2ee83ed260639b430485010ae518262ef85dd07da4c0c73696490ae70d5c744456f8bbe17740a0813f1cf65914736456d805e0282222c1930ada1114270815f0bbe17742b984f50ade4e122b9c4e10bbe1774789856f89b254d49ba45298c2e0a52222c56d0326138404b96491e2618ac01784270a5254ac77a815f1be64df4222452989c259242788f630c8600bc2ee85e10fae15943c382950522187c419801500760b8c7b584572c963d0c29483f48adb064c270809709d6139c2768f231e2e54acaec84bf897e189c96a8f1e8acb190cae844bf9bc6009c0af937d1dde11169bc82c1036e1eb44fc41938c8a55320b1cef91bee051e013958c812f025c31581470086189492980970c5228543158162812f4cd404b963f0325025e2f085df097e4e940a383df088a138404b889313b224cc4488435008e561c73544bf828e0f7c22284e1012e224c4ec8933112210d425f44458cd20284222955916c6051a222d559028e0f7c04b889313b224cc4488435088a) (q (ReplayFast.packedGroup 6 0x5c5488943083e108429c84790e0e0994154929d0a8e0e041d0529d875e0d3a948c545051e004c210894315232fec1968a9097934a045e481089ee709bc3ca818d10e64a425e4c6390c8a184c147932f00263dcc53bcbc914a22a44190929d14ed2f26191832d17922fec94ec7070962107c4a152958ede05b485852918bde26548ffc8cb123a275c57781bd06ae1ef2873c71323fd435e87390d6a5034a04084497fa18a25fc87450e78e321c5487350d7a1ae1c4c86a5281865e0c94198828f00264cbc31c86450c260f647a18a41148e1c1c20f84ad128549e642b83dd192609f4048525d90d61db43de52578e7e0992923c05900ae0e0290bc87304de17ba90ac89f0a4d47d611880dca03b4074194833314ad47ce0c69440a3af4a844e851d1a4ae0a7a80fc3051c9d407651f832b174d40162f8883a9fe700a47254fbb8156087c06f4e7f802a39fa652cbad066629624a3c94712b1251620293f90a5e25e44a24c8f8ab6157427f95e495d751442f74a65876602d4a1e4a3587660b82084c85710c2190c31c8109146a29943f083dd194609f413b8aeb16ca0e540b391ef216e1db49d386f119492eae4398f5294cb190c31c83d9191e328c9de8bb7051e4cbc0098017006a3d0c5d58a61064e31143838a65200a01cc1cc8aea94cb40c480e8a65095d323e31c86430c2e0e6c9de828f265e004c00b80351e86407a5d5ca61022604548188bab1f31299642e8857191d28d608486390c86185c42b88611fe61f841ee8c9304fa09dc147932f2022005c01f803514ca3eec51f8a25146a0e4c0b390b69fe704247f9512590ca0d341a583af02a60992871c235012542061358f52a0c74edc2f75039880a14ba7f9c6390c86185c9de828f265e004c00b803507b240e47a18a65200a0e648314a65a0623ec43b6835714ca3fcc83fc3c3069d418e997828f006a3d0c00b86390c86185c7dd8a250c2e190c31c932f051e005c01a8fbb1e8628fc03c8a589f770ccc08790811f761db41a783c3177540e630b83d91e8640441cd901f869a4014809cff320620d5c7d85011a962298a802c6170c260aac1a68fbb021e28fc1588eef211a40061ab910c9f77420481c835720c504267dd8108991f1dbc3b68c8f1d1a32927ddc71318f53e0e30b861305560d347cf8fc70e2f0d5c7dd410982121c5c31c8643245647b4147803f06b2439a5d5c85d10ae1db45d58ca49eff49d40bf47178c72190c9158613277a0a3c99790e7002600d483f902f021e3dcc51f82b106ae44dcaf691d68213042438b9319176e0af415f8ffe8e2f042432186130e2d3dce1408f439e863dbe12f81309ecf10bc21a91f69eb74dac03e4e8d8b7a20ea38bd3bd176e0a3c15982bf002600d48198fc51eb63eca084c85702121c5c649c28107b91c5e31c86431d1a218442b87e10e2e1c645dc8a3f27820f741958bb504a609f45d38ac90e0e324c033938129d20dfc5d44c93a78228fc2578c929d1b215c1ee822b01b939e6257833f23a1324e83e810f203d2ec6649876d19212eae41d823701b9042631c8613265e0a3c009803507b204241548f6b1ecd0426084932f051e00d49668e8d0e2f0ccc33b8a628213184c3218639265e0a3c009803507b20e0c38b864507360e7c1558f6b17522b240c68f670e0e4b3473c8bb1147e29942ec83cd07862d045d5816702113d9e30a86130e122e9c1958a3f01ee04c273cc303259a3d9c73c4f6b857e4d0a7b3cba9159228fc3b8818d1766152c5da8deb175939e6909913b210640cc159810f1cf13d6e1ab95ed1fe93d4eb2c85ee9e9f05ac5b04f4b866628d27a1c6150c2639ec09888af01ea1c22796cf2d0bdd3cd63ca87c09e5b26543ca967c9e4f1e5462a4ef980523be277ec05b26c93be603e8ef5a5fe271a779d38b0bdd3bbe89c82b1206129965dd833314c93b764eb89c29d5b16fc2584ea381ea0c5a74cc7df0d293a565db8e8d977219d45d64e8584ea04da740c0ad01b539fe00d808a9cf7094412d81309cf300a421a804b0a0a1bce379807c9cef04ac01880da9ce711a49714e6f80b6107a736d62707e939ae13a81309cd3274c3de4e67809624c449d893311d622ac44895d286a3185c309836f2bda00741a8405180a24cea473c3e311cd0a8e2eb82a29caf09bc9da4e53864e5162727c2e92529392e317928092bf18b44af45eb90d617aa721c6272b0d39062c994ee8ca31bbc328491f8922247a716c26b2a01383e43794b49c1709b4a364dfb8b46527a6f5c495288523160ab88c4901f09c4407444589ce1112293c62b0a4d377e01683f89bab189cafc49e987ae27a2607c2e9181d371644383dc914f1ea44534dc3857257aa26ac7a109a9370628195409b7f09e4a6c4dbd84d6516a6ddc3df267927661ef89d893570a244d549f5871a1e544fa4db7806a4bf26d3c2f929a91a8e0af86a29b43143ca974d9f81ee4db26ccc5dd248d09861308e809937094412d81348a3b18ac28e4c179802123c6034c0f81361a841684ba38aea11525cdc3e3013a58244454b63807e08d40c34b4da4ea061a59dc03303b20612599c05b26d12cc631a87d327212cb632a865710cd287e2dc8a1e95df1e541b54ac58b6a520a54bc0ad01520c6a50fc4cb143b07e42c44a1b80f20e2ca764a1580c61072509c01d034a548a507c65d083d) (ReplayFast.packedGroup 6 0x2f0c3b684870cf64532720c86f0bde264c4e6899112ae26544eb88071c823e0c6ad8d792a2e4b54265843b0b193e0e3b6949c89f713ec0848ca58316229e37e8ad106422bd227dd4b90316229c08484850dfa215c649839b070613ec1908cb900f23334aa0818d195513ee0848bf30dfa2f0c27d8c0695bf10143cb944689f7215c649838302120e6c24286fb10de09bc2f7899112ae26544bd86e718022f4c0778463285a13ec60285411805229e45381090dfa062c56f8c8f8642334256fc8a71815237e2ad954f0ab9229e08486fd031652e446f872b0df6215c64983a107060a0430b861310c2156c2ae81ab158a229c647828f2632004c1548381067a21ac3b692ef06ba24544ea943d0f852b16432886125fe107c1c0801d00be329246fcbf3064232e20c5c1092972062c25388df0d1653bc08448df958a31f20c5c8df158a04240c58add15d9062e30981090dfa52e446f82812772215c6498ac503162b7634594ee83170e0c37d86fd0dce21845dc8c47190e327c636807901de21bc13784870bde51044c8818b031a063c4ab8c53192e118c1c084032bca52d495c83c116cd237e084872b29722b1437d86fd0c26215c6498c610c8a190c9de9319051e004c00b82a9141e4d145648add15da0e6c56f829b1f060afc46f911ea68b1854a5c810910ae324c14780150dfa0b7c0099319002e4ef43218ac5090a31843958c7d02121bf430982a907060e6c5d78079268a561462183051f055616aa0818d1899560e0c6954190de5102647c39b191d269631d89a52a8147b625394ee98ef2694908842b23f12b16ac181090c7e1ce4334886b2972215c649828123da0e0c2fe858f175e1db43e189d5139a205c3f38c6115c631dc03c8ac50b623d3c0e15583a972042425391ecab03099ca2c546d8fd251b2796c26b1e5947b631f810923da18e439c555598f231842438c70a3db215ca5c8c93090a0e0c4358baf18f23184571826f0cf647b2aa7c4cb2bc94ee6a1093b8aa8b19143219212aa8318ec31e87292401383e3c08e8c8bd709bc2f5876b108a383a27dc26f10de17bc4ca897502d616743b88e57085213eaa9ac5bb282954be03a9458aa470b3419f914e9e970b347a5551982ce540eacb87bcaa031bec25554ff8baa4e5aa7cc795272d53d6656833f1969085e0b38216a9e321cc2f7436792360d9a892c34d224a040e00f801d020553be31f873886cf248c1b38305074d539e9db8400a9ab29ac1908a46a97352e408486fd29aa0cb41908a6ca9b306ac1c054d5821252e452486fd06462f0aa5cc109175e296c37e8327187d52d60b38dbd0b4226544c988cb25d206ec1218572a963163427e85cea87350e42b954ad979a0c8c52a4c178bc6305a531cbb914c60c9c6234a3d947a2d52a55cc35065a2ada7a7c1671e9d08460878210a72f0f54a7c45eda72e17b25b2c39b0fc128f65b2832d1479341e808832f1a0d4bae97585e8a93f21cc619549d902a21143de549798660cb455a4ca5a53a0992622cca5065e3112a47c76d1941042631f8108a8db0f543cb94ab2a05511ea238462a8b3063ca2c92bda57a0702a32c97d119e14b40df84b502be148aa2fc9a5240151660c7945891470634577488f80fa228c447545b8b1616140fe936e924321cc4905459880a1e4c2975451939a2752490c26f1241512e43a85eea7ff099c9ff81bca89316cc2c554438492118aa1ec435085e47e24f3c67513cd504e5328264a7f31e541c787c0a7df055c1325289a51207029dfc875092651029dac18d10ea51029d2d4e70ab94e763298412a72b080c0fd84dca72706ac1bf53818a2a438a4f3c87113cd4df621a8a58a43b40bc90784292439046613885ef249604629bcc65329594dd648d836ca67b22bc97cc157253949e696a858aa47f1db46de938b0f75070e3e189dd119e06fe0e1823b037d47b63b6914daa3217ba88bc243042540762a68bb49e970cfc8a642178b4236f49758216988b2eb41988a4697932f241978f4a979328cc1988b4094c34cf480e8bb714c20c9c6224b03a74a4be418b4a81883e03f418b4a77a5fe01943838a0e944f289c1988b02946315742ad84fd0a7904260848bc924f104265e48a770211289e51883950712289a518ca81070e28c253bc63914ed341e5298331186529de42b8c93267a1c1c9e086130c8a190c257886110ae324c1ee827d0fc2341c9e09117051e004c53b4d079a0e47b41968ad7072a30ca8f6ca51156a479e1cb8a2e9a0f0cc41978a53072a288a59fd06d05d647c2581cb3f072a0e245814b3f9a0e0e1c59f5117a47e479c38991e49f7b445c7fe82b31f79445e15f82b1222d47868f68fff086a47825e4d31917914db628883fca6d702bc06d5369a5720e029a5c0570a794d0e567816716914cf6958933b86620c941978a40914f229c1d0532580623eea987c6c31a5d330e9818bfb0642330a981c325065e2f0297fc06505514abe97f8082a5231b0c606528b8f2a4a2c705528180963be2746c85d10ae3a327a1d0eb05d640f25e4d28102122f241ec929127c63d0a948d2af2521299612d8a65062d4bbe80b9031084e403296ac20303f20f42957c4ad0e0e4ac2948c3d90c7219143099291255d4ac65508323199d246603185390841214648c8850a55f18e432286170c262194430828f0026))))) (q (q (q (ReplayFast.packedGroup 6 0x19c437e86170c2a1e1c3f288a707820b741a58bd32a462f8a453c18b10ae09f41ee83830732229a531c8730ba61bec37e86e7148e52b45258a43090e1db43ca87bd13ba274c4cc95251b7a298a504c8730ba61bec37e86e7178a2f045de8bcd090e1e543b687bd13ba274c4cc95251b7a28225b3cb67065a0c8453c4b6797960c8c5294a6394660f045224a0996860f045df48e79c8254945f148a78fca21cc5e9879518061ef44ee899927122d2a3f2c76f0eda3072372c1090dfa184c0c5885704fa0f741cc82a70ce2185c37287e50daa0f341e1834b11ce229c6238bb918a62d9c62e8c91053605b419f81db210d229e08486e50fca1b5445388e79c1e31e2453c8570212062c13e83dd07321b943f283c30dfa2ebc30b834b0c260a9c4538c3f064e239c639876f0c862da2473cc4b18ae319452c829b067e1dbca8e8837221d229e6218c6918a2316c646867b05360cfc3b7910f0c6a44323f2c6e502121bf4309818b10ae09f41ee8399054e19c437d87e514c6311c64f8c6d194e2ee46298c872a3a0a6c2a3854d2652106c64b8c91080a1dc489447e597761b9c08486fd0df6062c42b827d07ba0e0c1cc86e5114e2ec4312854d07ae32846348c8514123144a47955510d619ec2ec80ef0f2a0a6c3dd89dd13a6257497695251342545ca1a830d0fca101c4734bbb83161b9480e88a69763153462148a782121bf40c58671187e1e1c4538baf18c22da608486fd0c26062c42b827d07ba0e64153867b189a0a6c31c913894af05b486748a78ede2ec2372c1090316215c13e83dd07320e0c33886fb10ba1b9c45386e50daa0f0c3c0883b0b1e16dc52b8c7c96bb19ec7964a5790e6178caaa85d314ae179c4ca89d7175e19ec79a8c4c94af312c62b94f918cd1b960c5867118fa042437e818b10ae09f41ee83830df6178caaa8c3f14ae229c3098399054e186430b861516d20f040bc834b0dca31bc5dd8c5518be19ec14d833f221a1cac88446e590e6178caaa876d16ba21742c7962d24f21b944f1845296d330e46378bbb0cf62da261cc8730eda2d742d08b5e974f21cc3b68b5c94af042437d85e32aaa1bf40c5885704fa0f741cc83830ce2298c56e8873174e30e461e8a570f2a19ec1388f5296d321cc62a8f2d16d12ece19f910a96c32d6c6de4add975e0c9c52d48a78bc6215c0c5827d07ba0e641c1867102121bec37e88a718760f341e1955516c22ecc6208c6d190e317456e8b66988321cc2f3899513ae1dbc3e187bd0f2a312c33d8ba89767167c5af4b6198ca2ecc6278c9116c219ec3ca8873210130ee2f18613054e185c3c3955518e630ec6208ca71772314c3b8829b189244d41e085ce9893314c1a58c5d067e443a620c8730bce26544eb876f0f7a2d6c7934c3b8b3a31fa5aecb5b0bcd297652e848714b12d6e4ca899313ae27343de884526c1229e2e986e71882311c61c876f10e60f543ca87bd13ba274c4cc89a127122d6c1e083cd18761fa4624418b82122d740c588a695bb05b40f48adc96bb062c5714add890e09ac2cf943891bb02c416f418b831652e40848add11ba129c5ae810929722374253951d05021bec37e86170c2645342de85592772335a562cd4f0ede350246ecadd0316042446e8ac516bb1a2c39c86d51c812b1646e810929720a0437d86fd0c2e184c8a693b919ae156a46ecadd10ae52e4649810903161bec242872923da23741cd877f0a822b147c18c78958b09bc42e88571c820f341e1883b0b1e10044ca899312f64ba462c832117e630045e9942d180923765628add0c26185c08486fd0df652e424291ed229a0f34394885d10ae1e0441d8f8311b92b1608486fd0df652e424291ed229a0f34394885d10ae1e0441d85b70b1e184c30b885719260e0c1408ac504de10044c992e916ba06347b994e702ce2e5a5aecb7519ee059c0f5857291bb31e42c7885719260e0c14088dd158b156c27e8ac491bb23740b38b671ee62d72562c1ab158a579262ccb5f18b2059c0f48572a6d3163412c853ca3db52e40848729090a2b7442b8c9307061bf430b861310ba45341e683c3012615741cd877b054e0d2c41d858f23da0c84603826f17a606349a294e6969f05ac5a7534582d6300a8f6cf4f11ba2ed462d8c51067e0a6c84348dd84de539c2008243031a264c46e8b5ca29b2b740c58e4198fe0c846064c6f98de0c845ff4cd78502215c649886107860e840d58ac526d214f256ec63915b9329666b8cc5090e337a56ec18b02121bf465281090dfa52e40c58add090a1ca42538e409437063450d4adf84de063456f4e4190ba215c6668cd304de0f341e1878116de32cc41d816703d2163ca1c4add8316042437e8add194b1ce436a8cd295bb042437e818b29721214253872910ae324c1c1855d07361f5c56e4adf82ce539a56ec85d10ae33346558cc919a609bc0b5818d1076163ca7348dda5d215ca2f5c0ef09f7065c56f4213902e2374109418b8c7252e408491ed0212062c65243a78fd20e9a0c5c4fb03162b74084418b831604242f58e411f070c846034e418dfa33322f5c4fb1f0652e40c5832102121bec2f589a597e6121c60045eb8642215c6498383021218e413786fb0c26217439c86bd17e6302c2f5876d18062694720841a9f07042437e94b910ae324c1c1826f10de1bec65c8cd1198e) (ReplayFast.packedGroup 6 0x59c0b58b7686d31bf4383836894d30c44942436b86d6090c53444cf8b72133a534c1692731299e0c6879523fd28f65e48a3c94c7341ca4b4a5da9560cbc1988a5492b7121c202895b0bdd28de32a869092b7256ca1a4a09892a297227dc0ef090e13ea501c85d10ae1ca48024a0198ee517a4f2c61d0c3e1c224eac18d0f2a540a1bdc37d06f6069c15448e790de059c47349a584be04d24d1cadd187d084e2d18212914f21ac453499f8342154a453c26b114d26660f4931e91cf16844734915807205fa485d38b0619239e13385e9132a264c46592e9222e06f2453c5a10eda2d6c2f44817aa4a1fa44f288169127195434648518d521b7a3f7c70311251fae136952e8f7f06ac3df95e4899f133c50e47c382d61dbca8147bf8ebe0e02372c5790b8d101e01c8180874b00c4047436b84de05a49db938886d312a4972435d8cea19ec5db433b9e9e2b940b68aba8647013c148430d8f8620fc3df4199906e1e1a0cbc701009e1b7a0cad0111945062e0fc82388233540439c4109829e14545b1404f8316042437e86170c2a215c338827d07ba0e6437281970daa0f0c16e834b0232013c0c5885704fa0f7430b8399032e0f0c1a581090dfa0f343728383032a0cb41908a6d03320c3433d832306d20cfc3ca835d0676244c1218a0886d31bf436a87630ede33347468cc886770d744898915124627541d4883d0f750c8e1e18cb2861b33045b68cb10a9a547419f8cbd106e076c94a4199873232aa0cac27d07ba185c1cc83c30696185416e86d5178606640ca8be283330e645e9404f8316215c13e83dd0c2e0e640cb83c30696042437e861505ba1b543728671009e04666478bcb17ba06545f7404f8dca046419088730316215c13e83dd0c2e0e640cb83c30696042437e861505ba0f3436a81af0df618943738323009e06545f281090316215c13e83dd07321b940cb86d507861bf430a82dd0c2e0d2c08c8323090e1b9c31286fb035e0f344398321009e1e541c18b4704d617bc4ca897b13ae50b43de8be90ede150c5f3404f87ae174c5a28bcf17aa280c500826b059a07a407784870bde2644976892312ae227418683ab074a50d402787ef0fd60d0420384050332267a191c32117a22f840cac2cd067e3d2c175932f209d046637286e702121bf437d818b10ae09f41ee83830732065c1e683c3023221cc2e986d5032a19ec65587951e6a27744e9899912360c8c7a985e9090a163c39c86350de10c8e11d826b15de0cfc5b541958dce32a46588795067e4e5c65f819506ba244c48a891b13aa0da415987ba832b217442b87630ede20ec2db8cbc823321cc3858bc5177e2ef45a1833f0f2a09ac08c833b12162f0447584871ea617bc4ca891d06d20dac0ca89a2823309ac43980e9091e03045e095051ea604644c8842f27d1065e37281090dfa184c0c5885704fa0f741cc82a70ce21bec30a88a7032e2d9c1918321185e304c61b8bfd2a3a129c2a3854d2652534c20d8c23183610143b89129060a4572191ca6319b9065e08486fd0316229c3728197065a0c8442b827d07ba0e6437d86170c2a0c8c4288a6319bd214630a861702121bf437d818b04fa215c1ee8399114e065c372832d06420c8c1c186e711ce0f045ae876d10d653d465a8cd5195a0d741e987e90bb21e5442848e78c2a185c08486fd0df6062c13e885707ba0e6445381970dca0cb4190832307a232e433d8a630eda21ac42b827d07ba0e641c1885d0dce335465685d907aa1e543dd89d313aa268448a87e706ba336419e92d5077a184416f80b113c6072c098432390ae0f741c1885d0dce449453a8a6b14f6299c537867b10d61db41ea87950bb21eec4e989d52a4a268448a8a690fce0d841e08a73146e4b540b683bd14e20b7c05c85b124f1065e08486fd03161b94453885704fa0f741cc86710df6269447383c1032e30c45ae94ac832f185c1a5861505ba0e0c435876d032e0c8a5aed51d094e4fca191c32317a22fe45f094d52a3a4ca4a9148e78212062c37288a7134a1bf442b827d07ba19c437d861316ba31bc6188c1516b252b4a8e93290a8e15340ed841b184a1f944738c1c96bb1b94084818b114e269419186fd10ae09f41ee839907061bec435876d16ba065e5e98795180e30042a387bd180a277420281972af92d765fc94d514c7129c0f18a57a65e04e24d2c6fd1785239e2028a56914f1b940c5867102121bf44538c8f031619c44538c0a89f31dc40b684f8914f1b94453832110e6178c0c5885704fa0f741cc838302121bec37e88e7078226946628ca5195e32dc33d87951e6a0cfc7a989d30476282648d8aee934b215c47383c1114e1b941908873031609f41ee83990706042437e876d197219ec3e189d5122a0d74655833f1965239e37288a7064221cc2f1818b10ae09f41ee83990706042437d86fd11ce33146528caf16ba2dc2473c6e5114e0c84439818b10ae09f41ee83990706042437d86fd19561e5465c867b198e2dbc243923e914f1b94084818b10ae09f41ee83830732282419188730ba61bec30a885d0dce298c45389a50782239c5ef8bf10f2a4e5c61581cf0b72278c229927891cf1db45e9879510e6174c4738e68934b04240c5885704fa0f741c186fb181a1db443989a5169616845b048a78212062c42b827d07ba0e0c1cc86e51412)) (q (ReplayFast.packedGroup 6 0x188a9a8c28326a10e761ce9422a957097c24053fb89421bec442873ca77f220c64952dda7f64b72742c26d299927a603c93be810721d40414905889a120a2f7c67710e2039c96e890513d1020e13884990bdd020613a84a501ee04d404084a501ee367c37d88f310f21cec39e95770cb255ac6cc4081894a03dc74240018106000404045ad89e64a648f585ac8c1303d4304549d8c6e494aa4bc41b1856523e3308866a8ff2cb43465443ac6e20ea3f2c7e5288551b624b89f2a8c710a48ca545fa306204c8c2545783b64f02a28c9eb063a1c1c615544982ee05c49d1826503ea513aa23c0212746016418e497f9fc248144bf544398361dc461b4a758cea29d4716c8711c59257637688710cea1c8c4e189c912f62572a20d451102950f60cf81e492bb257429754398ea6135aa1ad18b235213c4851542d8c3a1a327f0cfe12421504e30e8bb0a3bb47748c791bd09ea429a9fbc4f123194fce309861b0db9017e210805f11e54fbe02d808ca7d3463c21a8fe8a79346cc8c884eb21514ede8c791b109d6429a9cec04107f94e6642e88530e6d390643884931c814e5e34586890fe94e4e4ae89088197032c037538b90fe1cf29c4c6590d214e0e02687130c4e0afc326842f2b714da632a95aaa6c30c448ff4edd9dba1ee2896c2af057a44b24f9c32513e5312e1198c4aa0d321ec834534b8fee512260bc727182d228e1c788a28f7f1ea43df531f8c7e5512982c6f52869284e3d08a12899f1fec26753018fee54d297fc7a927254bae33292fe9ce71ac473944d5834a13525cdc025173510261f08408a55f46048ba842722ed4aa602d934aa51300c409592889e973d2ca254a778cbe29da94ecc03209e348a94ac46d141d4a262e080dea50b258c4d9525d850617f2336c66d07e948d600b801d011d489e358844e9ab3489c91a84871ab148fe02d8a0e91ef23dc46652298c661b7a913d2351af9487e31e9530a41b19742398e6ea3ff016486d51ed8b4a47ae4c389349e5b3cb45c044bb897624c27f0d22709d643a267bcfe119ee4e0a8eed1dd215a13bc84e51dd89e613c48ca51878e5204e28aec28309464c128a6c0f5026144a632f82a6880321d42004c41827239ec60e8c40a24b3f748c082b921ed445e7ea82b71f6d44367cc82b71f15442e885902f056e3f12885c2c1056a44da884cc0f22952ea65d48bb5159253a45dc50679f2210d483350b5a30245d421a8fdc9f2b3e542138f989a0f10d4214921e98b7341c69548ff98b623fa859d0b3217613a485a50db8cbe0aa2813d1c309ea42aa803d00709ea13ac8f55007a3c613b48ee4fafa00e3ea47d784e91f69401e80384f509d6409a803d00d09da401a861c7111fd9312e01c850918953f869c184ed09ea46327c1cf832316430c7ef4f839f06430c2128fe09f073e0c7f250c3885a10cc8c35087abca156a840d0811fca46ac21a918aa103420421884371fbd42067f58433232126764ce8feb1fc2109c7ef499d933a10bc21a9186a0ef15742a981a10a7941a62de85fca09f19ec33c8d82a03b43142198fb0a023271c01492aea00b013402590fa992f1d7c64b4f838852465a7b9d17522ee10a47ee4f6fa32646742148fec9e9f1c446954cdd9e9e33748c8842523353d3e8c59197084e46aa7a5c8752cb93cb65ca848917153c9e2ca8d60933f267c0f24ef382d22c8a4eac38f13a93a364328e6982aa136272fc2cd28c53906a2586752cb938b633a87229c1f436c27490c28ae707ac2ca85729a0f12346904cf7a602429266ec42b0862461a66cc42920ed335e43a93f68803397c20044cd8aba13342ad492b9b7a24aca2b4cd58a2255621afc91706bd2b963c98ae48adf21cc779856e95df1ac4234844e84872bbc12183a8998f16dc41d436780ea06e60c687e9067e06e41b388c6998341a40878ffa934f14fc66549258fd221ac3ca833f134e2494a844cbfa5725792150c053054132f60c7928929d51c962d1872496b72d6ca2b4cb78b6a5052658c03101b127b635e89ec995f274c92e4ca984ce5302653c6a90db5329613894f099430f2c6c24c9fab86245264bc15b09b932462d9883a991f28145434c8d80a64e72643c031011531de12885fc98a7175c6294c6f914e3532633c3dd04a60dfa62fc0132ae50f3e1e785c498bb2174430936898b722c40634c5982b6579262ac86510c20e041328c552539315e31d86da98ab21940a993ee98a71e4c3b6952513a6546a16dc2db017531460d5855a95d72bac21c4c4fa97a361a625c151030131262eb946c988f1c542b64c45872a229a620c8af095130f631a8892987709d406a81309873007c1a74c2b8cba106a60ec2531edd1c263098708982f18cc44947098c2a1c225f8c6b108a52f569069229084e486a5e4c75526612566202846312b2255c4bd89912cb640e25ddc0ab015209925dbc1e307b92a4660b8a48862721941888313282529ce6228a9091bb219453988dd2551292e527848714950ebe0ab83af06912ec602f841e8a5f1e4c20294430a5d2dde0f193c096e31acc16f4b6d8432037a5b5c25128fd2da60a8817e96cf007c0c04b618b6654725aec5bd2a39269612989a496b74904a904ae5a79217ba56ed3b907012aee2d092eb1c590dae439836a94eb3b741864a738d660b72538c3950f8529beacb87c094d7) (q (ReplayFast.packedGroup 6 0x271c4988933127a258c69b8443093a126c7be809d014e04143858e2b1d3a0be406e85bb0dc13c86003840b0c4a3c8431c80351ef2138427a84e91cba3d940ec95389ef317642e983f11266258c24d87151d9134e62ea8d389edb14249bd4f3b8baa174cafa4f0189d23c02790c6390c7e3df2780c3f727ba1302774cf751c5e3d34ab68f68898317542eb8743098139962ec85d3093a539c1f8440b8c32189430985d50ba2175c31c8ee9086610c42128df91e6639bc48c805b2ad214c47b284e90e86130444b89371e423c0407b83f92532008c0168e5d1c5639942054f2183b2078c72e83591df53c06045802307f13ba631c86131e3210ac21b8f051bc2016cab485311e223694774803501153ba631c8f1908563c1421b8de10c2655a42988f111b4a1d0c737805b123217642e9810501ee3ba475787191e0225bc4b1849e9e0317542eb84c9098204ec0a084e129c63912774c6190ba209d4132803528dd36962e981d903c615242a185471c8a3bb427687b71b4906763a186190baa175c26484c1027605042708e45007208cc01080d9030206740ea88ae9137044c75745a58baa175c3a184e50b4a226c26045a58baa174c40984e50b493a1e05780209ccb02ac5dd929b0252321a700c7151d5d00de2ea85d709d21d0c01b89d08e9b13bc27a8f2f1c9218de0ec8c4a881700840949274806f4f74260400788163c8400383ff1c01001eade85d90ba61d3401b8f01000e39940db95bd12d622ac76a81150576000201bd5bd006e380431b8f81250a2fca69bc5d90baa1a7c2204637806e3804ade85d90ba618dc4a089650e9b533c24e463788163c8431b95bd0bae1f7c9c886931d0e19649648f3a806f56f469b8961111a1d342058f21006e027a752c2e3270d38ce2ec85d72add34deade85d90ba61274082951a8817001c732802f2b7a17642e9840b0c4a0fd44998963093634dc7c086331dd23e1269bd5bd0ba617640038e65005e102c31283f51266258c752440b800e3994ade95c91eda00bc2ec85d50ba657447bc84f107e624c449b8933111a26244b185a709361274103820f0e160414719840b1f021c44b148f848817175c2e9840b1e761964298868d1a86152c69b55d1800e3994ade95c91eda17642e995d11266258c24d870b2bb63e1438895eb1f01102e2ec85d70816191c34855eb8baa17442eb85d31a4e34a469285770be61514a3f55db8baa17442eb85d31a4e34a469285770b6617cc2998ca710cd574e04e8442aba3001c73295bd2b923db4017931507ea3e143158f810baa17442eb85d31a4e34a469285770be61514299929728fd572601784eb07e64f7426155bd800e3994ade8f21005e10cc21884251c023e0479d865900b655a42988f6d09d6130c44b893707f2189401a86930a92023aadec0071cca0ffc7008437085a3e0479d86370cb24944009803d084238cc29881111eda56f426184e127c156f631b85d90ba625bc4b1849f0e161a342a093e087ff00dc1ff55bb841e130c44d85a6ab73083c2d344c38baa175c0a084c2ab57110c7a8c93d13093a9624d87191da9001e0038f211d4a4e72774c7151da93a9600385191e411d362ec85d7008a016c2068f3a85a70a0409a40078bb217542eb85d3007e0b4c71995b91d4a3e0431595ab1c023b5438c849b12c2258c446893d12da24cc1fa8003000a001c2218f3b1ea20fa402d80af004205440a78f6d1dd21d3426455ab9d4a3e04ad59285857e3b52752d5b905a638cc01f8ed525fa17642e982e305e20bfc7528f850d421c5431786c9250a126aadcc433084a56ec70042d385a63804adc84252b772ccc79d55b9807e3b54089802d0bb2174cadc42d3805a00fc2ec85d305a60444adcc49d12d6258c4598933262a3e14a3a82e305e6562c75255ab807e00a416985d90ba6533cad5807d001256e4719849d12d6258c4598933018e147417192fd1f0156e601494cf05a617642e9849d12c624cc98a82931f0956ae2ec85d3114a259424e54cf822a3b52169c43708663e0492a8f2083db49ac05182d303da222a22ec64f009624c422e88eb299d569ea0786132841565e01a80590119323e6478d29091e3482a42c5b329350b0e14d8f35058623e44ef54318eea1dec3f7528f8f3e219a944c6d3286118261368073251d0386442940b094e1824a4292c5248a038454b92890d5e1b8aac6c0b92c19561e0329586a45f1a2c3448622a2af221437d85fd04aa12028a9c0172bb50ab691782ac9f9f454c8ab842f1f9d561e332841eab0b01e403b8a2aa9970ed4a65552f8dfa4a0ca978318aafb186c30a8692958b2b143b8876d1a7d55de5a48073157d495e92b928281f3006c07c82ab250555ce93b953508a5555617a80dc8eaf1d6c3ab8866aa9f1e84433875b0a7955166b4876d1acd54d607c831aa9eb221ca7a9531ac7e4eaaa97c0f905c1548e1778182a9eb4f0437e818305de18e4a7a55219a4635442028d5eaa37078c048551785c6060aa7cc26704d228aaa7ac3190636017432d939107360aaaa78cb0f150e01cc5f954ef8fbe4f9aa73c965126953563a8874f10cd534e3ea8198842b09a40608214a99b190c3c554c18ff20ef2a5ec17502fa4e8aa5cc87f25894f56437859d0ee21fa49ea85e6a90b502c44284a7290a1822a56ce2d10961f023ccc79b0f32) (ReplayFast.packedGroup 6 0x2eea23fc09f0816001c00183f10e2218a42ec85d308fe126c4b18969136626b424e8de10c6e181436482eb1d5d18de7218eae893b18a402d8da51ea219f43db8eec88ff027c205800700060fc438886290bb2174c21b8de100b63d446d28eed0f6e127433f847f1359127615e8eae88ff25a444d849e813f027c1f3c47f00061c4400385d90ba60f9c24e84e10a3213fc72c8f61098225bc4b1849b093e0d6421b81051dee546c6fa449d88fe02e41fd43e780061c4400380b90bb2174c1f384370936259c4c4954d1e750f9e05c8007093a138427983e724a601046e8449d800e000c38888131e7626244db894088ff102c003800307e21c4435e86290cd2175c2e984851e2a16944098f110d8a14c4784847f086e37849068d731ada35bc43d873488ff001c00183f110261c4405c85d90ba6126c4b38963131226cc79d86cb09e60b8ca308e448817001c00183f10e2217642e9840b08fe1274782447f80061c442058637000e17642e9849b12c2258c44689b308fe3cbc40989419d4a1b2a205c637000e000c1f880b9085610dc7828f2f1bca169420583e68c6f001c00183f1017218dc21584371e0a379428883e68c6f001c00183f10c6e3354782463780061c442ec85d3093b38cc4a0896509350fc638886bd0c5219a42428431250a0be44b08963111a24cc23f929907e24c544e384ef09d2008c0168d390c6e0fc427484ef138e174c24e8c4b1ec2538c6f84c4b815e0fac1f884ef138e4a64298874d1cb237d40a8805b00411d362ea85d70aea35aa24ec4e91e561d346f2447f885638ca220c7ef08f6120405780ff00410bfe35686228007000c05c9332813f02e4b4c4003813e001c31485d50bae11fc0018441005a020478083f51e9a3da449882ff111a3dd471985751e6e14c46b54441813e11fc00180070c52399471786290ba23da417f8f7509fa348c27a8e61007208cc62581af03b607640ea81c91dfe37f45dd82c101b2041480842ff8c5213bc7c283f08007000c00386290bb2174c2208029005a00bc17f8e0d0e32126c4b08963111a24cc71983f109d234e2220c0070c5217642e98f0107ea24c4499888d12c638cc24d87190bae3accab68ebe810300b4790894b07e9000e05c80070bb2174c242956f0006127424d81050e161b7c34c861f0d5a110406e9353010111062ea85d30b824c046ba40818c5217642ea8e1b0882253449e893f12623e02001c6290bb217544b08963111a24f44998e3307ea271c94c83f10046000c01684ef09d2110cade86df0c6e020469ccd391c450206a0280af25c6020406d4d399a72385c6e6861d2ad518de70d8f451e8237a431b8e4cab7b187c3568f411e4a3704726556f800e18a405c85d90baa174c37186e10d32187c356870b093625844b1888d127a24cc719844125320fc47928e4d09d237047a04d218bb2175405386a7089111fe78e809f08fe0a4c7094b618dbe1b8c37d88790fee219c3d0961288ff02e42e982fd1a5217642ea8b610d561aa43568d211a4e11fc65b935296c3175424286df0dc617046938b6126a555b62988d24a9cf186c36f409f8172001c218842b086e4ccc78e8f05013e37826d2c03500b6191c210956b1e22369404754cf86b23bb27a8c1e30c8b00d4047409f80b600d4b1c8e4506b2027c77640b98c8a02e2599c5311e651b1634f8d3724be1b124b5cd371ea23cea205c4ff1e550be62ec85d31a6e126c4b1894c833b053c0c240b98c7e2ccc17c8007081617642e98f1d017206744b08e010935067630a893d12da34dc78480af2ada4b8c22a8f110afa067205cc2f91c2618e417c8f1d000e102c2e985d9299e12744b0893d1a6e3c244b588b312da223459986150baa175c2428f190e2238cc78294e31bc2266c74780b917463c443a184c109921384276813b16c63912a71cd291a5648342f98734a99f0be444d4b3385f22ccc31c8f1896670be4003861708163c54599863f1e392cce2ec85d30e22169424d8f1112c2259c44689891c663cec78284f31b82391217cc0070816189417c8b330c7e533c01794e309de0fc44988f8512da1302a71c6170c4a3dd472c928512c2258c44689331c660fc479784e91b823d82a67c63f0816189478083f51f0b24c4499888d12c638cc9428f691f0a3cda942c5d90ba61c4424d4f858a623ba62eb8d2496670be4003840b0c2e18942ec85d3166600b478083f5126224cc446893d12c638cc790849b0e2218fc7b48f371e9a15d429884fd09ad2cce003840b0c4a2ccc732c4e90982225c49b83f0966718fc003840b05f23e142c785d90bae174c7328e33166613d494c893312c6126c3888f691e6e14c427e8d5e9ccb185431285d90baa174c4a0888d12ca253c498849b07ea1c4400184431dd12cce30b85d90ba62ccc24d87111ed239846e08f369667185c30a86250bb217544b08963127a24cc28e83f50006110c7328b331e8237047924b338c2a55b47958b331be13e1630b86250bb2174c31f8e2f0e22126c4b08963111a24cc7c0ce3325320fc42748d389ef317542e985bb0b8235d2790c5d90baa574a17cc0071e4218e417c4e659c9a55b472a4d399c4638146e08e1685f3102c3128df905f23dc42778e65022a3b2217cc625081600a47808f650c2e0be47b68e5d09ea13f469c42f98bb217542e985751e92)))) (q (q (ReplayFast.packedGroup 6 0xfec23f8d9b0a821db46d6447f87ce0fec00385d90ba611fc6c585410eda365223fc48501720be41fd847f0ed711ec1f48a6e88ff02e417c83fb100e000c00385d50ba2215c42e86fb08fe1504265947f0b0a3d247b2851109823c6465396971ef911fe1f3847e8de313443f743fb8bae174c6b683e785f2175c1f383fb0a961dac37888631abd1bc624286f10bae35ca431c771000d1dae1f387f48de321ec37843fb87ce001c2eb83fb0fea16cc2d88d711ae61dac6af47f58baa1b162eb8d6a87f70f9c2ea85d71ad60be424283fb2932218a1fdc9b307cf151417c80b9000e12145b3887b07f60f9c36286f18b6631dc9a546c58bb217542e88a171aaa11ec29b84150fea219a1fdc967017214fc1fd8b670006001c2ea86c51e3216cc2748d271eca109459943e78bb217544498c170df61bc41f38d5496cf259c2a2800716c31dbc3b88d8694df11ec4798531082a096c3fd858c946314dc433496998ba11ea4b3ca050a8a14fc00385d51ac216ccaa247fb8ff61ffc31144418df623ca17cc48505f2526c05c933301720fac51885d305f2000c003848514de11044b385d90ba6355c2ea8d75089a28c417c83eb0172001c2e884850a62134c2c084cb09a2358c3f7896909de120472c8e2704aa03dc98994811be911062ec85d31aae17546ba8b610a62134c26584d11ac611044b484ef007239625b0c5d312cf259c6b184e909de3d824b3c5d30a8615042918b251afe057c1ca896694df001c1f582f9146217642e98d570baa35d42258f1514de3c744098d810fee20ec43c8e011af929be2ec85d31aae17546ba80b90ba20bf45b04a318ba6175c6b682f9140b1214a4d49b38bb2175c6a9496989ea13cc78a4967909a0904125884314dd259679984251e3119fe03c867e8f4314c472446c59ee213bc2798f191cba0104929467f872e1e821f8c6311e010be617c85d50bae102c1f88d6a8817175c2e98d6c87e30be400385b10b66175c6af87711ae50be600180b90baa17442e9848505f20fc420586c5089e115400a80b324a23c644b284810cfe18da4b2c5d50ba2174c42b885d0df651fc4b1c5451ae91b161f882f912c1102e1f882f90d8a102c4b0c0b708a925061ca87a1909a0904125884325191d3643084730a791b161f885d50ba619fe2fa8d748817102c29a82f90ba209940598ba288170fc417c80070baa102c28a844f0cfe13a46b0467f8baa174431b8f2b084a349a31bc53908ea0992205c00707e20be4205449d8bb217542e98d910a7e3622205c5d50ba64b6422a80b30816395427a8d750a7e3582205c63109d2130444b89371bbe18c42e88e05005e09947808539084a385a1f8c2f90006001c2ba857b0afa102c362844d093a17d42f9854507e23d9427484c1112e24dc3a680031eca0fac05c85d10c6e06a4132847508ee14f4aa796128c6f001c3188003004600cc780849f886637e21f8c3eb017217441f8947e893b1b1400380b905f2102c2bd83eb0ba2127427085150a86150433f84c1112e24dc24f87a1093618da3d0c007093a138433f84c1112e24dc28a80030e9a102a24fc0030172001c242849f0e9b4a6472e449f8d1a224c24d849e8cff12742a085430d8a15ec2ba82f907d6000c05c84851eca126c33f868d1126127e32c849e8cff0fac24d867e893b1b1422680070172000c17c840b0af615d41f585d108fe13d42748e551eca1e847b48941046600e42e7874d10f212724a0c3eb0ba6126c2e884851c46250437d8ebf10ce044c1758879153e31e42e780f726bd25062e985d10e9a34a401984331be1226e4fc8d288f430fac2e8848509364a5c36d882d1ef2219c239853d03424e9a362c3e7000d102e2bd857505f20fac00180b9000e174420584e12d323c6478884ed1c8a1b142f985470a8a16d4a3f87a108a60fc637d83f08f4300545b346c5800e0f9c36280070172000c2ba840b2d323c442768e451e3213842bd82f907d617442e98485089a126c3a6803300723784694842d13f23c14983847324f615723a6c3eb093606a429e865908e649ec34646c5881613842be857b0aea0be400180b9000e0fec78c8f1109da39141f383eb0ba21becb00854903aa455423a849b20ed19fe2e886378df6221c433440b881611fc2db85410c6d126e32b849a8c6f174c6bf80070eda360224fd4ab1461127637d85d107e32cb41f8449b8f42188a23fc5d31ac5102e2bd82f907d6000c05c80070ba214fc2f9854507f63c64a3f8b2d07ce1bec1f8d4670c450be600382f908960f9e2ec85d31aae14fc2d985451aa235743b58d5a85f31ac435a861b01720be41f383fb0e16000c05c80070baa17441f380d70be615143468f1910ce14cc6b084e91ec90f9e2ea85d30a7e35d217cc5d50ba635d417c86b10d5a186c05c84850be61514ad642f98d621ab435a80030172001c2ea85d1090a035c29f85f30e6a219c6ce85331eca0fec2748f1881af17542e98d74813f28146474003813e0f9c205800700060fc42ea85d708fe384c06b8f0905f225844b6849b1e221d0c26084c909c213b409d922d1c89126e298874c85f30fc406b8f09015e1c442ec85d30936127c21b81051bc200c411b80d881af0fc438885d90ba2174c69b82f9129a24f421b89631362378424f8dd500b600c411b810505c6022c06b81df039a) (q (ReplayFast.packedGroup 6 0x80e0cc80030ea6215c42988550ba2121417f86f111e615f441487d10be6080c2e742ff81721202101c63704e615720ccc5d30332080c00182ff0a26358a17fc1990ba617546ba83e7090a0bfc23f85310b6d0bfe1f3819905fe096c23b86ff10b614cc2c442ff88960f9c0cc8203000612143b583fb10ba1d441f580030ba6121431186410c6a0bfc6b18d291afa1dfc24f8d7f0a86019c33a894116490fee0cc82030ba6358c1f385d1090a132c2c482590e9a258a1f3c40b0333000c50285130332080c2eb8d5e833328140018513140a000c2a2819884070f9c242820307f61eb427084170bfa09fc2ac4417882e0fec10185d50bae16cc6b544f78bae2e3a23cc7510ea6287220bc3e70f5a218a1fdc20308150fb67b484eb1e390f9e2eb83e70ba6080c6b643e78406175c1f38ee907da35c410185d70aa22c821f6c20300061384ab185d1035e15643e387d30856127cab486130c3a1c0c4b3878a87cf175436282038baa0fb410180d70a8a35e2101c3ed0406035a17fc63b0c6a1cd2101c4e10006558c1fd8485082e09542fe858f0a8e1eb41f680f704be000c3b1884d10860f9c33487b913ba25dc23c85f5040610940488de4840718d43b185d109ee12d429e820310b61d3c3d282ff250e51fa2fac433085a3c1223cc84d0baa0904125884314e22c521f3c417090a0fb499b83e687f7105c12a84850bfa1eb41f680f709c2000c2ea85d108f214dca6a88672b2a207c3c186350e6a0fea24fc5f5093e3c621f6c41704aa1384001848507da15142fe85b30f0d0fb61f68485082e1bfc469847b08960fac3d285d10006535427080030ba6558c311847d8c6a11f2469c85b0a761bc237fc0f704be174424288670dfe0fa420a80030ba612143fd863b0c6a1cd444d46ff8a7a15fc23d44739362571a1f6c41704be000c2e988610e061bfc23c853d07da1d4c23985450fa6234c23ec42b1a5111ce430841704be11e429e80030ea60fb423b86fb0dfe1c0c07b825b0ec621241238241108612142398dbf0a8e4d2c61e88d308562c3c5c087251a5d11ce37d85d31135105e4948417090a1dac27080030ba2174c23e85310a6e11cc4798d292ac625943e989691e32535417f87351e3a1c446be49698ba210c47b284e310ce15ec7b84965800613844b2878692cf1fdc433447389c2105c494847d0a62000c242885d08e657f423f88370b9d17d621884371bc111f600185d3090a11f42408d292ac617d43e9842a92cb1fdc2e8886692c728c424049298a8a138400189290f0d1c962d194930e4924a620b84852909218e27087618f0e000a20bc4850ed6000c2ea8761082e23cc23e86ff0df60fa429880d70a8a234c4318d7891a7190431148638006151461e854710c6175446986751aed234e0018763109a1754120824b10863c643dc8f650866277427588cf03762c8a20bc3eb0ec2121427080032ac6105c29884810fde18d42158862882f000c2709563082e218a449c6350f05218e2ea8d268ed71c0c20a8480882f1dac20b85f580061bec2398c3d08572594218842b1e09105e06b854709c21d843b580030ba2121424084172a963c647b2843310c5105e24284810a6e174443386b5082e035c2a38431086e3c446f085f512c218da2fac5f505063c5404584e700663912431cdf909d6138c72e8f71006617d431b92750f8708740c0476b8baa174c4b14761800621342ea85d10482092c42185d30eaa1d843b587c30fae15242a287d325462cdc68083871df6535421584731de11f0e3e185d51af11f0e421824b0482175442680030eaa1d8c43188930f86540c59147c3872a1f0a449c7530ba2224a431c0030ea61744431889383421d34a6a48638baa05ac59147c387064a8c1c48b008ed71d543b5476180061d5442685d50482092c42185d3090a49cc47986fb0ec21dae6a285470a8a2c546a387c307060e3c9518cec8ec3000c30b93690baa174c3b58dab0a8a000c30b936910c6000c3a987550e821d82431c0030c2e4da43b585d51b5e19ec614476b80061d4c3aa87410ec21c442188719086e218c4498ed90ed61322449c6172a9913262ea85d71e123c44709814909924994790476b8baa175c3b5957b1e123c4474781490992499469048639e3a54dc6fe476b9b4e3b3a3b0c5d50bae3d247718f65029213244b8894f1a6e34847908f7d1d3a369c71542ff87d618ec17f41fd83fa0082378c25b08ea163233fc38f25150fee6938a9d092e35da1f3c5d507ce349c2ec85d5092e355407b8a9c87cf17546bb40038ba6000c1f382f98baa35d2101c47b08fa218405cc25f0a79000e1fd82f907ce000c10183ed01721bc420542038bae174c242847b0a6235b2001c3fb07ce0be405c8485081625a41f48a6f05f22174afe848507f60f9c20589690a6e0fa423f820310ba163c00183e70172212412382410ba62e4c68b87ef0ec20cf44cc92bb11a516de23d847d10ba524223fc5850b0e21744944203840650ca1fdc5d90ba60f9c6ab40078bb2174c6ab400387ce0be42ec85d70ba6001c00183fb1b1e362c6cb84cb0b6e586a1fdc3fb07ce174c6b185430a82121405c82f900061dac00183e7274a157400382f90ba621742c285b71b01000e1f380030baa175c2e98da91b36150c2a08d45166e36b433f8c26800f0f9c00385d50ba6) (ReplayFast.packedGroup 6 0x259e319872f0db525962778dde92c70c1428249418aea3682494c27d176d249e2ef946691db187430b86928243185c36d411b823608f40904203840623b424a8493155923b654584991a79238e255945291a7221c64948a1a65e4b3244dc62b110310d4ad448638c2618743c547b98aee135a3c8d00721651dfe67b8d228eef186c30f834f06f51dae1c8839518151c161e493188dff568c34946f196c25512362cc972bc90b1e33b82c68d4f1ab422a463790b614f22fad48b018917ae317862b0c6248aa2e0c61b0c2a1a322dbd24903e609922b6c8850dfa219a25cd38f0e6d117e250948288b723b414f443d821e031a212c01f002a05fa1c6c7d3280d0bce37a85ea847721cc33d838d05363cd47a989d304764dd2099c8870d29032e35086cc814f2e346b485a11ac5029617980a5019601bc762871910ca2164242873d084a029c6fb85e125e2184c30a96a102663cc42b68f46884b0bec17940a781960284013845f00ce16dc0378047014e0294242886504c6216412b85dd0bc23b1439e81370e320afc08a8aa913f627f403e8ab3114222ac44589af087e390c31b8f468197032c179c0a7014a121413185db04ae178409a8c8e8197032c1498f768197029476280cb1e2e18e431782f30e2a24d44da92f105c60bc4ae38e9a85e7032c78b862f014e271ca008df681970294242886504c6216412b80cb1b9258d47148f771d8a04d439d81130e2a2a82065cf4701963ddc3a68f31014a121443288590bc23b1439d8c46819755ec3a68f31014a116c12b8263014a121409a8e29014e17843788a88814f02942428425266a3c5a052cf59266a3c5c2fa806f014a10f43828df6814b3d6405285f501424cd478b84e10d8a13ac3b58f7a814b3d6499a8f170bea01bc31580a1005e0fd449a89b5127622cc49880a51bee1bfc7a380cb1c520bcc74d80a70d4d0bce178931881974cd478b85f500de18ac050802f07ea24c449d88b3126a26d437f8f47006a011c1ef809d0d4e3a6c25c80cb1ef6170417987911eed0bce179947489734cd478b85f5014200bc2db83df050e222c25c80531e611a9e99a8f170bea028401785b700de011c31583df05121a9c44588e9097217047988f7b00a6032a37fd26b266a3c5c2fa80a1005e01bc315968f1b9258d437f8e9b1c523ddc607958b2b8e0cac76240a59eb24cd478b85f500de18ac050802f07ea24c42db83df08be02947a3968f1b923a6c71486818512026c44540a588be3d6499a8f170bea01bc31580a1005e0fd44998891126223ac2db804707be371c2e8877701960a1c15c9511053e222c77c8681036206d4073809d014a0cac47147779276230c99a8f170bea028401785b70d46176c2ef8f7b0eee0d5c0b78ee1035e59cc29185548eef17d403780a108be24ec45593351e2e00bc0b38ae900fd1bfeb478dc92c6a3a6c71482e91eed17d699a8f17280237dc21e80290f723ddc37f83f31276545c2fa46ffa66a3c5c3dc8f770efe3d1c1498e29013a1ddc3188f7b0bb6177c27087d30aa517d61498e29280237dc45985f50dfd1dde1498e29280237dc014843d03060b8c3bb47b98efe3d1c99a8f17280237dc21e86390c5e1a7c4e38935136a060c14a803b1c520274171862f0052176c2f086c90e16595c310477fa66a3c5ca008df7005210f4b478dc92c6a3a6c7148f77013618bc17487778bea18823b5d6491ec51d8608793828e9b177c2f083fa8e0b109cb288f308dff031cac5809d1d365a3c7a346f182263b12362c4f509d2284472d4637ac6a3dda310d48d138d17d60878ec488bf177c2f0804b009a117a21ec5df0bc210d4214806f07f63cc2212c5e11eb210f4212843300de3cc477e8df68b6f050409f85b68b831d143a185b79dc259cc7b144cb828213b424fc743098d11fe25594f5095911f68e882d088ef2b5c0b38b5484870e2419f87950fd2090c6574475910e1cda121c91b1246090a1afc33f2a1205b41af892688574bac080958687d7168413594ae85f316644df942513c108063bf87770c4506663828866800712142eb88430482091c2ea85d91092000c3b1819905f208046c6849d0a8e2cbc1f58b9d29361c9441b8d9287d7176410081990baa0be42eb8d8d0a8a14fc001848507d50fee32c841a87d717043c3420184021214a4d82f884030be40cc80030bb2175c2d89563040215143e98d33085658bc24f420185f216cc2d8876083fb08040fe43e780623a1a17cc199000d080e69d8da3092e2aaa0ccc00303321f4417c83fb0406215c429884d0482092c42185d70ba612146b683eb07ce14c424080f708ea1e0c43c889a88eb175c2e982f91ada0f9c29880030c8211f21f3c5d305f21214421824b04822134001819910aa214c42b820307f61f442eb8d6d07d628641f3855d05fe112c0d084752ac6105469486230c6a127c34184cb13f10fae3b18543143e0faa1fdc0d705f322240cc4203833222242e982f908ee066442980030ea6080c50e858904b20fec12d85d30fa2558c2ae8d2908fe132e43c878688ff188430b861d0d1a27e4341849e88ef066442980030ea6080c50e83fb082f220443d878687f722242eb85d31ada000c3bb8763109a090412588430ba6150c1f5cb93164a35fc1ca95188407000c28985d70ba6080c6b685f303310f9e23d86f111e5))) (q (ReplayFast.packedGroup 6 0x3dcaad47c78f8e1f444334339809a194c15883389b5b1ca439894d487ef00bc0a0932707ed200600c87fd100248ba6d5c6b508a9369e43f87369b4b16342c387f70b9d367631883f69b2b21fc9d544fb8dea13ea6c5c2f52995356e2a884b29333167c4cc4d4d886a456a6a3c79f06fd310e0148c4299b721c466d4d1d8796037a4d4c9a92bd11c8624c83310e4115ce0b385729a2309bc8314d038c56149c32693ce99e31bec39b4ced90fa324a66fc27501aa45324adc6f512b5336e33a867e996b2214253873a995b03dc2414c9d84ba219a239c9ab24d611ca629c62f138d312e31782e90d924a844e34c439dea01fa150c6530541038637e80e0986f0bd4a084c27875a2fea208c26d00e61042248c87101d2124437683330cee4f7a60fc375055523860c683d511c253225fdc27d0732067c6ad837c978f21c433b8608970b1fa46c946198dda335a00cc61900320a52531c47f14c52de612a93b296ef05b43b8821296cf1bec23d4b598fa6552a5a9c10124e12d461cd879f06fa094c9704b4790ee1ce450187369687184c30e868909712d0692194a695d709cca6d4abb88560c6a494c27d110e0e641ee418b84e6062a076c92901d925264fc8bf29253016c01a93ef01ea24a4ac38c2927d524a6a538a0f06392496433857f07d1208e416882310cd23ce14092e08b6f119cb084439910e24a21f4c75709b90ede96a83b726450c8639d873d0cb24e6a076c05b01da00d404640ed80b603b432242db8742324a076d2eb1b160b6c21c80ed06420fa45bb83cb19be0efc65a82430b6e32b21f4cb7718860cbc66d432181da362c66780ed1972367421c80ed01ee021c13d805b00ce100c1f4849315d6503c309956922aa51bc5b740ed85b60c8419484391b164bac5bb80ed193a0f2c1df8db31a3a090c68185b7833e0e641bf8855192503b698c82db065210e46ce80f71b160efc07683cb10e609ec0338403019e0f2409a84850b6e36941358b948b6f353468888d5170903b61e582db065210e46ce80f71b16021c13d92eb2ca2016c1f485b700424924132815701da3534688824319e20e649c640ed84f659446ce80f704ca079c1e5843910e60b6c1948d8b01da02f45ca8abb1b0903b6439827b25d6019c201813501da1214ab48da5156609ac5bc823b8f2a08ea21ccd8b1b2a360c6ca82db064b0ca466842db9b16365416d8dad1b160b6c4928d9d11e6128c21c8324924b369c5fd4325985a2f1c1928bb48873362c16d8d9d11e604ac24280f7010e09ec60488732ca2016c033840307d219d457584391292265c2f3858f124a2d041928b42924b51bc94d823885b736744798467094604ac24280f71b16365449282db25d6019c20183cb07922fcc5b38c1f16a62d5c5a18b4716b221d46a386750dde314c1cc92ff16a1307e60f8c37185d307e438867515d62f1c6188beb0dde090c6298bd9183e0e6497f4aeb84d62baa5b3c3cb010e33b46d58c4b10aa4d9a16dc1ff05b52bae43a867515d524966ce88f30946121407b8d8b010e09ec6ca92eb00b6019c20183e916ce0f2c8aa81fd28de00840fd81571566312c4928d4717fe2f865a488d517c124966178bc717b230c45a98c2717d60f5c37785d51249351e6a38b57186f2fbc46a8c369a8f21d433a8aeb04d62d1c5ac824316892d9e02d80ed084123ce6ce80f7010e09ec02d83e9026a351c210861b0cba2d9c479819b0d064b626d6cbcb18660c945dc4dab99da324a6d4cbe104862ffa6a3c1a104f6367407b81352ca20fa4a07861517761a0c49488571a8d369e9818bac957709ac55d4d9d80b603b420f4947928e4c126c5cd9d2ca2016c1f48d6b1b4e049c25292b32c5e107c330861d110e219c6c588250971362e0d0808704f6219c8aa86832646362c9634da79ad63674a294da58cf62baa6d1c0f7094a04d26cecd950d2a196477e8d6b0d26129444392449b2f30fc5d7832918f5365602d80350ce2023a6c9c5a104d6507a6c8c8770fc21df42aa4d8d980630346fd8b4a9b17455443381ff264536262bf85229ad71bec91f46a98d521aac4334b378c26567a531c6fd166d065653181949ab721541ee4d4788aa23ca676c39919d934f630a95909a77532c1ed886699db0f2c6254b6780b60fa401083e716cd32fe3a984dc995f1dd43bd8622994f329c38c90e6994f47f438a920e991f126446a4c77a68a2b42625cc3517da30cc1218bda988f2f2c1958a5298530bbc98c4bb78a3e438a058c6af01612e8e01783f4973b03dc078845296cf02a44794b618c56193c7364b3790f21cf2599c2b3222902c622382dd01620c72597c18f257a544a58ac0f506392c0633c887509264b72574c3230e6d28965748b01147e01e45124b0180ee01d45644ae9975a29640398ae095671ea4a6c466b886a19ac28e4aad8aea325a555d5b12bdd2aa65a3824316b129be8e1906105d2452a486c27d287923f619f94b729fa528a19bc2b30e260bac4b488fd121a0cda3b0c0250ec128c61818c0e943f1ad42bd8454943b119cac34a198d161e6250bd58d27d61142508c61d0c2e1a322bec57d043a171a502c2ab24da017418d49fdabc6119c9288013002a55fc20f49fb88ce107a4f0c4592be526fe2ba84dc873b1e7c1ce49b3831a568445149af997e4a8a4bbc6150c3e1e2a4b4c305181d) (q (ReplayFast.packedGroup 6 0x573241dc00f014a176c2ee96948fe3380c79184291e791f9e31c886504c638e432d82ef052a0c6c3bec01305511c8628a8b3a8c1724f44b6860a8e371c6c01780291ba51c6e72380271bc51bb62ef85e10cb2108a25ec5db0bc212c425e46a3806605fa2e8c65b0d2116569e686a28b272b9c22b45919c863b5a2b7c1110c41158e0f185db0bbe1f7c2ad452f84c6176c12b85e11c4204d4919452b84c6176c12b85e1026e48cc6f7450b8cea19e45ab44bf8c5600bc1fc44bda4663af2243c45d0a390f4e376848d10ea5024973872084bb265c45d811c801f003c1e483cb1cc508f636a8290801f003c43288591d89083601880db037b006c046400f8bba08f4103920d0a16398c00781bd245612fc2ca8d770dda09ac2ee854f1af2512c4ca899112f6255c2978d26837b176c6be86ed0a9e35fc43885df1ada1e4c2ee8d752cd60e6467c94ff0786345a007c5db04ba08f4103920d1afa1bb463c8e630a1608340af858f10be216400788711afe1df4a21400f8bb62c942b082670bbe176c6b6818f0bba35d40f58d7d04c6095c0de93ff119a02f400780c1138a19a454f83d3090a04d21e9c72305d61c6a12ec23d040e4834106815f10b2095c2ee922b097e16546bb8b2310ea4ff412e423d847a176c1e98d7d0bc2355c37685dd1aea177c6b6820d02be216412b83cd0dc24c2c6c08dcb10da08c41e08e311a2e003c334848707ba0e0c1cd88fd19f1121e2ed85dd1aea1f9c2ef8d6d0ba235fc3c9876d17410f4e2ee85e1090e0f4c6aa8593079a3572243c5db0bba0f349a443d390ea12341e9446188c216742c88d7a88c335a42c98d6087a7083442c825707ba0e0c2ee83cd2cce057c12e81db047d09760c78d10847f1184591423d841a057c2ed85dd241a142c25e8b9316be2e54915823d1582153c5cb83d3172a25745c0423d8bb62e4c43a84bd031e1584688420d8b1e217c42c825704ba17749f18239241a398c295922b041a2d7c5ca86ed10ea08fc41d86bd047a2b041378cd707a70cbc5a5423d9cc6483437688750bba2e4425f850b0ba208f41e18b7f07a61fc42a78ae5172d08f625f850b241a08f4243854f172d121e3c98487170108fe2ee8b91097e398c28585d10ec61df45cb87930ac237542b794eb0ac608fc5c1456190b2095c9fe420d8b1e097412b93e3047214ac2ee920d245608342ed85e1041e12a4710452b8b1e097412b93e30472398c10685db0bba17846ba8b93041e14acb1988351c3a38d42b08e252ce60d5c708452b841a163c12e825727c608e42ed8b93041e48346be86ed1cc6142c42f8859107638c43be8d7f10e236e4295806e9b73177c2ed8d6d0b1e097412b82390a16398c3be8d7f0f261d8c6dc85dd1aea174433485011742158c7124e638bb617742e1c2e51b0235d42cd8b9285cb48b45cc8593172108362c7825d04ae4f8c11c920d0bb617742f085c327c6381c05085db18f2083431986df0d5e0b92106c20d1cc5170e91585c29dcf3b9c1ab8f86a45b16542d08d7aa45712345ca85951aed142e2ee850b1e4f48ac2cf8f26a4572e442c88b8ca44f187c30b86dea41b176c2ee85e11aaa355c2ca8b8aa3fb012c02680969e27004cae24edb9e2659cc76d450b8bb62e4c2ed850b1ac512fe25f84bc9b1315ec6c451d18b6649728adc86f1bd5455e0f192ae9353552416089a8898b050427584c4a1cf13fc9f050b38c6a1f540b150638612211ca265039910e4a1a803c0c128d53e1621089429f0312cc240411d84e204727bdd2e90429282e0318a0a9ef33bc411c4f779e7e08e27b2c0ff00413d8ea6e813086cb1fa41b24f5da5d649ccac34f5b893209c49e94f59809a04547ad95b49eaf1acc1024b6d81562db27aac86110ae1f82657c26d00ea4dfc71646878d6e188a342c6870bfe1a1232ec65d291d006600c8cae968700645a14a1980322862100c01904010f9e00c83e68ff700643fd449b8032126a25cc019097107f600c81fc9ea70064a234f47803252f279fc01928dd3cd600c93968f3300643cc4f3180325122795c01928613c5e00c92888fdf00643f7468380321a0a786c0192a1507ce00c81f29e030064a864efb8032513a0b9c01902e53bd600c93569de30064a404ee980324e3a771c01926b13b8600c9310834700640d14edf803249220d4c0190351008600c80208c4700643114ec583063aeeb1f87369d3b49dc50b92272a693a6e40986ca878b0f140bf4cc7805a0fca4ccc26b13312c061378b0088bb0ad422e46b38fee331a189c3130d650d1e0fd83468f731d6c3dc49658c62259274bc887258924361cc890c8adb176c2b64e878942455a6c5c0ad1b1539460018e509ccb000c75d4e5b80063c326f6c0031bd938a60018f569c3f000c76f4e0b80063a5a700c0031c3d37e60018f5c9bef000c79f4df180063d526f2c019274525660c79464890f121c4ac45ed84d617b2533c38914cd237613594b48d671acc46e4a7385c629ca10bc267042d01463a9805085470f541514dd590e653da6e4c38f1c152c0e9f58b0287572acc2ad42cf87520b3c1d5436583d22dda167c2cf06c9371e33b872292f32acc2ac483d82ce207603981be903721b436188148b7f0e7c3c3427984f216fc11c4463903a20f440d43bd880a255c4bc8463109640e21a3c347077936ce29889ea9b5f) (ReplayFast.packedGroup 6 0x1a642478c628d3328242458c848c1b1f7c34a951d0ab5123e2478c68898f45fc107905488af183434c84c70abe115a0a9c15304c937762ee834c8b07160c64e4ddb8fee08126e5c80106a13046135895a9497221c2f04a378df628da0e8ca4b0916125460841c5807207140e887591b96036410c85c89baf067c1324dd58cb224626e9c27b01ea0992496c3d5031a3c2a2b8d4c7125a15c26e7c3ad2571372e3ac80391df603626dcc351001e4a52030c06100ba09920c8c62909ea06420adc15b0ebe579a6d6c5092c8d35ee3a184c48adf00a42b74d77809a0b042178d769af318a49274d77836e009c03f4d3b8c624ec255dca7715764baa5ddc01f03092e0e10c8264969b2d345c190e109de43025c1c4e309ca43225a6ce0f21c91f1637e88870502234c07a93a1169a09943e286cf16cb11d4309861b0b2a20943714b4da816234c37e8887076602d4433844705c24eac3e5957c86e70dd41b98867016a0992596c79f16c90fae3f483ea95d73184573d30f1a55162622984510d6a1622530d1bf232610d42138fed247e4672520d05d20ae10d42138f8d247e4162343cb510e0a17743434a0b8f0627dc3a787510e561ccc1a849f7a85a1e0a007c00f14151976007865c9303003c7bc4925801e36b23e3c00f0f8d23060078f7e8d53003c35448bf801e24921f4c00f07d122060078aea9047003c4114867801e34ea432c00f24f9078600781e08333003c0cc4859801e39a241dc00f11811fc6007947e8fb7003c79847c5801e495a3acc00f17751d5e00787568e9b003ca6a4735801e525a156c00f05591c6e00793f48e0b003c9474611801e2d322f2c00f130117860078b2c8bbf003c96145dd801e1d620aac00f02a9176e0078ef08b93003c9e24315801e0c522cac00f26e5164600787da8ac3003c770452f801e1f12295c00f252d12f600792d288ef003c93f43cf801e49d21a8c00f10cd0996007826484c7003c10c8f7e84c3003c505841e800b003400280c684af1c44955413580b25072052c61d0c2e1a42050c11113ed025e178806f8c22185497840478e86103a007d63f012e177c2f080a1001e100cb28804704c222fc14b4047801e177c2f086130835003e0238705026a18e431280a1012e003c0528047046e219413188590bb6095c2f08737026212bc12b8263026201bc2ed85e1246612f4295852f1e1e47f41a84135808e04d41e48182826b503c0508097001e02940238237148201bc09a8f871e723b447188dff1e3e18a40268351821e0afc440413590b2219439b940f001e02940238237026a01bc00780a504c6176c12b85e102623ab49198d791e5104d6148800f014a011c2ed85dd079d02860078cd50149025e2709559012d011e00780a50bb6177441d804709c2171a04bc595148215842ef85dd012e3bacb229384812f1654050856109da13d476d4047826a16540508a410ac2219413185df0bba0d440c19319270e01bc38d8047012e0a64143831d08ee3b5c7558ed11bb63ac4314964523fa27641ef8ec1126205043a188e9081e222c34c8e8b012a0b7a23bc26310ca0a6418e818310b21cdc98c826304ae4f8c0988a6086a304d4b35859501422194131885905de0c6c1a8940103c65944ad3806f0e6e3ce475a8e750e260acc23b4351826a003c05285db0bba098428883cb0b910986130806f012e011c42c88650e6e1654520871b06a23e1c6ff8ed11e3e18a42b143518b2a1c6c04b82ef05f602842b083511bc63ac476d8e151d220f940a0859086a3025c12b826305f604c425e83df0c4e011c17782fb148215842b18e0306a2373c6eb8743203d158e1598ae684c30bbc17d82e32cd616543a68b831bce3ce475a8e191d263c1c38d809b021e52346dd4135acd6003c052826304ae178409a806f0fbe158c0c182fb0262547c0c182fd10ca216439d8694826b58fc43285e510b219a439a80470806165405082630bb6095c2f0813526324e1c09b8943246612f42958f5f1aee3c3a09ac2610c5217942ca80a104c6095c17d81350fe235ec6ff8ed11ebe009c21782bf1eb135ee2f2826304ae0bec09a87f110ca216433487351af3098c12b81350a5e12f43b0852a8fe3546cb3542618cd259ac2ca80a11482219413188591f0e3b5c39b87130fe20bec1778e3506361d8470181e32b4e11dc15982608fe3011c20185950142290498c93871c061fc47918d779c86521c29345e5907619a42f243518bbe17746ee96451be50a8e17783ad06a20a420f7c1ef05452e8690a82a09707003c05285110bb6177c3ef855295cf10d473389d88fcf0bc4997459181360a240258ae68ac31f9c2c8856106ae3c0c520c00f014a20dcb4846ed8a2617122c8c7e70dda01bc0238357027e0a2c43282630b2254ac6149335281e4f8c18d8ea71e46184c71a8ed72b4e026c1ef802f2d423a2479e83050566014c22d45918fce003c05295d906ae380c376806f008e0d5c19e93352c7e3c8c77384350a3a24cc44885908ddb0d5c19e94010c72060ca919339266a0a54b1f82e300261bb45c18a411c692e0e00795d9014929060af871b1dce3a9c76b8f231c061fc4317809b021e18823f3c59501430284432826304ae500431c81832a46374c99c87e7063638ec7038e3f02620c14158810f14812b9e44c896895cb004ca50485f846a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ec0c890849e07545c52e82e3270e000443f804f0e6e267494a8013051d190632092509df72f4c6038c01178613ec6024e0f801e383c1324e2185220a3c30a801508a50006171932f000101be21a8fec800301bca05951727325454171938714ba1294027870b020a39ec60e8edb25be221c23a8c93050236e437c8131133a0a4414780f30c2e190c00b8023055229bc7609005000206bc1d0838120fe0c4e696876d1a5d0006770807b000222ac15c893b21f2314c882406faa2e0b8c18992f3007604b409280ad00de184c30a82e101be4eac9d081f724623882368c6d116ba126c2ac4ef199f235b466682f31aad3bae0d587a91566065c2ef88c49dcf450482b82e923250006adb80009dc318ac31391929db7013c97d4ec18c8e193c326841f21f529be0278a6e9d63013c89f918305d24152189c28105c6545c23a831326323072753cea706aa0d648574ea7a1b20d4c8e94e8b8f4e0df2734c7a722351cfe12f873f063928d605a8a349c4b4c8c9d2853c950b2a145474def8f4e0e026dbc2771b8914ee29d8350809f545c0274d0f85c636dc09c45e584ea087c06885e51c411aa631986a899df0ac48454cd9a722541a5b5d32516d53216319957d0d2632143714cc38c724bc2613c8710f812db67fa91cd0852472259ac6350e9a1e12596c0af09052abe31c9460952b065c01c8b6c8ffb18e499c44bd897a1ff235dc6bb093529ce42d8a728dbb09f438d404f94ba013a354c6a90db90b7635b82dc94e71aec3d34a6590f21cda531c63b124a1e2a52ec2e32631013e027963f05c60c8c23a4a3d94860e1c51142dd876a0b72517c75726dd238e23782649143343c54a8cee8fb706a42ad42eb914241fa027c04f05d64ac4027933a85d71f6c1408e7b183a22bc17548a1802e4d72418c74d26610bae0278cc30fb60b8c9c382910c2618fc13082ea904f220c5964825801e10823edc2e3265d1b563eb93be89ff01841524447832e1d64102432f84ea08e2156c59505590c6627f955885cf209c4184197825a0494132404f832e013c17187db0646565c18c4197809e4fac22381972816298a0cbc04f05c61f6c53982e705c6013c223887d104a1b540cb832e8fb70c8ca084447809e4fac22386fd2816238a223c04f05c6111c5398def05cf0b9c191831885cf013c9f582e32b0e4e1c17346d590fa013c171882506460c6418d835104aa0dd41ee463d8f4e0d42198c85b07620df2197c3190636017476b432d80ba0aaa0cac01b155d013e1719319009d05ee56881671695013e171819504fa0c8c0278c27073224340cf817b07ba1f6c758404fa7c64b3402782e3064611d4539938705d60a3c14892430026184ca53841e832b013c171832308ea0b8c36a832f27c64b34027832d03290cbe4418b51165a4b8431e83ad04ee20841e8432d941a228452e82e3147a0cc4196832f14ca28ba198c2e3147a29741988a65a77a0a443b681670c863d0a36ad3e3259a013c17186d511064eac539938705d6490c59a94a714ca09dc148861304c10bae1758b3f9d823e5421a8cd8966b28344419243294e0f441da828f14d3004c7444a278a8a20be007841c8dab0b8c1918475032a29cc9c383a11d4e289c36a882e944f0cb419791e691430f044504a0d878622861478291002a283236ac3cd0da920be19883a105c628f4513828f02ce00fc74546d594ba0b8c0ca83c1144e0e8459a876d167d18f644192e1073629a4382437387b20dca223c2e311410bae17182eb270e38e21d9c8770e0902c6147829100263892027c2e30d5e0ecc76d882f104a20e441a83c3079a4d8c223858b002a006c00f86d5244e585483f804f0c7a0d440588ed7183e2d445fd87a9278205fc26f8e689db70b8c3578e4295af1ea42ad433194460cc456b4ed18dfa21fc3cc83508dab1bf436a8ed12a5d24ae5a5892b17c53b5e2ca82aa9da30d442ca87a705553b068379071085e3e4a471d4f511c538762788b4c95632d3427a92248ffb1ff43114aaf80263872493c9270f4a188a54ac2431a912a1651c8a95145231145494a7f95622abc53f824315093af601d80da85cf35341738e38803300647aa49a98f6e26a259ac6431a7a2cd275ac10f20213ac643e83d08c23024c13e86109d5b41ec83a84291f393aae30d8e6c9d4f38c417591e09d0300ec7404e938a021592748c15526dd20c641883509d1740dc17590b89d13197420f4e7f9cfe43147d88429219539fe73f8435084e3eaa73fcfa9085e42f23d3c7a70f46188a73ac6b506a139b630f87aa9cd3148c2ab4e6782d606fa1d9c3b3016a111a731c825105e0d42723c7cd0fba0d42721c63f0dc5381e15f8e069c7f221c9d54e3ba5fe156a71cd21d1ece402c21390149a9b3f3c71c8d4d1fa138e621384291fa91fce37187f30c4538d60e481d504c938c6833906a9c4b184c1554c1f8cc6307a6d2cda50b8d38861558f3f0346099270ec01d1ea5386629b8350845b216c42987e0844308b4110826493c3278493b41ad835a099270ac27322a938463cc85609c1f14e420e4e078c5639b2701c72f0271377600b8ddc9bff39fc6f9c1cd03be099223bc6ab08ed37be17186e09bcf3cfc1324de3829e0082247c48f14b5321641285e098d34efc469869498c72154430873a9413081413246999a8e0dfc32b868c891f) (ReplayFast.packedGroup 6 0x22c43b688a722763ab48918cff21e52ac66978d0b11aa2e024dcc2b1053622c43b688a720663ab48068cff1fb10b0e43989b919720b0c67449b99ede22c43b688a71d5a465467f914a916333f411d8cd28f332e5c6c388d51a350ce66a78b8711aa344a172c5e30b9e029c37891bd22c244d490d8339205905ce9f193350322069c3f186671cf650a407889b901e605cc1e4827b1b5e150c20e914d09fe000408284e10bc61c2cb1f82ef27320efc23a8bf10b3e162c17288b1179254a43cc8023133a2cfc71c8d4d2b1622b4459926b127625a44e8911c9163138429188b12c8a1e624dcd33527c626e2535d2251562480c5a640a78bc6029a4dcc92d2a2a4e6439c85e30fc6154c0d3827b0cce36bc0c894291cf6453407884ff14d2173c3c38887077e11d46dc8bf120ee50bc64b82e50de22f543cc492d85fa06423f1c671034d199e0f181a787421f7c0c8887f077e0a04b1f866714d2069c2f180010e16041439b93992a2a4eac37386f722524f8c99a82ef1cf630749658db9173a167c2c582e50fae178c1c187e309c215044588d2f053634946748d0b10de3122458c99d1c722cfc6a68bd50d4218b436489b1137249ac49c89691b7644723f1c555292a14f496787991c7239fc59f8d4d17aa00ac350958b116218b44dc86c88f330a6c6748bb31a15167ea5885ca82ab05541f440a7814e16742cf8b988ccf1f7c0d3812f00ce1294242887f0ba60e0c0c88a69077e199c9d58035011e17240f38ad70f32539413787e319a633f45cc80ef02ce24b23f1c86f0b4247cc5ba479995be21bc2f3899114d615043cc87e90fc529ae4378af11cae47cc5354af1963e4f5458447e3924621bc3cc83a90fc655048f98cf48fc70cfc57e8aff15f22af46088af08f3321bc3cc954123e6063c6724799961a2bdc5858af309f62c1a333c87f032229a40d392350d46129424285e307061af436987290dae487cb0b879928160d44a9387e30fae2d0c17287fb0cce58bc07685411ece029a5a1cb4315bf2cac67e8adf17312d0e7858d9304de2b020d3cb430fbe069a5a1c7df03221ce436b940e95af2c746ae88e7171529a61e48190924f04bc0938264912b249c1a847c590fe2d0a3dfc7df0741069e44a8138832306440008bae8323060c0d386d100020c8c42e8857032209ec6d78a688da358fc23a43b1a7560e9216dc6fd225109d679a8864847b0ec41a541a791a6078c0c8c191034e08f437e827521b603cc14083cd1ec509d63688191094e09d416d855b051e0a4455980170c2e41fa11ec6d1094e09d40c882db0f7e1f14096823d2afa196c5ae82a928161ecc56b85de96bb004c7dd80608f8b1efc0d38e7b047a196c14087c514af018415447bf8da2129c13a819110f20b6c3df8eeb0ab51efe36884a7094a09d40d3819105b608f44768281078604c4079855b0aba4d9455993d12bc908f60c88879047a1cda368ca57034f064443c827505b6069c25380e123a22d7436891ff1ad615643628ab28da3547425388790e7a1cec92286d11045069e0d38129825604a20d3c27505b60a043df8b651ad6069a5b2c1910f8a21e45d39421026a2d925d3c2db032221e413a9235078620ec1408a5d0f8a00045598c7d18f22b8c61f8c7118c23d6463a47bf83220f0c16d82750f8a26943df886123fe35ac1c092b9210d1efe43c873d190a1cea0c8c1910f7e1cac98c86fb00020c8c42e885714d329a463047bfa6324f8c09c41a78dfa47fc093855b03561efc62a419197623b1413a82db0322129c39987c5174e3d7c32d941d034e53727afc55b0f522acc0d58351076223140cb4ba79d8a06443998c9307060b6c1408275094e12942428bb1000204c4079936518fa31e463f88df2c562e9a5d8cec517621f1409a4bb19d8a09d4033866905b600040c88485094a129c399923518fa318463c8c7115c60e5c1379459175631d43c78bb08323263c762827503213b16a0b847497632acc1a885e5876220ea13ac8f305b5069e13a801b01e6069c2f2813094d34e1c1478a6913390b6e16d887f19261f7c43f8bb106463b125d8c87f05023d7c2528001270e4f8c98c963f02622d0c5d8899d18c13d9e8ee8cf70b8b15dc2e24f5f90fe367c3ef8c929b3f58fc39c4a5d9b46367c52e8dae9eb321cc137895a9e87063c0e083bd118d3c36ad992aa8d77216c35d44dd82aa13720fdc1fb1e193cf66eb92f927193ce66eb80b71e1907ce0f98df29e6316541534f298cba2092000c2e3282e0002793d141086a3f22663c2590176068a2fac02d0bea331a791c63b0f053c7e0d1802104ca055c1c04f0f96922b3c5ff88e717f13c2e43793d8835b17240d645999e4e35d46b1859917253c1e3a6878285b7221c16d429b97e60a6c65c47a58f4a199a781c6fd23fd3b068d78d0fa1460d5c8b546ff98162b445e994e9180d064631986fe800300040c8873896d72dac21b843323bd330e42a962096d73fe42188ffc8efb185c62a43a585220a3c309877c83230b8c6618190825304a41d28b6b0b91297602d83a485370a6c67449ad8c461e9c2ee837a8cfb1adc1a841919a1e000600088f305c64cbc00087ad094a013c171870b020a4e1ca8b8a5d1e060a4414786130c4a190c0098023007e0aac20f93a128f229bc76d92df200a3b0433e89ad115224e403e82b921f2)) (q (ReplayFast.packedGroup 6 0x47041ab916e8c4b301c56893b517a50e063cf933d0701129e04888f302af1894a3e862505a62a44048855d094617c4a95848500ce477457b8d67180635946a8839305924f94253415382ae054a312d3350c4922c69e08c9307920efc42a88b08c4b13841698a910d2a02440978105006a4c64b21940f011e0b8c31286150b922bfc57b919120ba42a48df83f9126224ec49a893d116626d494f89f123461fb48dc4af795ee413c6048675181530e63588454960b0e145824c3187220e1c5ee4bb9a13646141ab916694130f641df8a0895932ee41ca8ac8930309dc4c0478b93ca1e2a608c3cb0646398a4f2c9e50e991ac63588e749303086c4c04beb97e630242498c0697d3124c6914be582ce06fa57fcaff005e00b481a47bfa25a1efa46ec32919a62bd466688dd16dd2ef65938bb39afa36144738b9497631f5c9944ba781221a54599c7df18d10b4e0489235006a0b4a367cd5916650c564bb8c56833306643678314974b01649b087051dad2e760278d969713220c52ec79f14b92c360278b0c96fb28ac593849916492dce233957f1cdd2d065a094d696bb2d748e0835921512d969f5936316a52d7615b8b55a10a0d648834b4380b6191259fd0a309e646ba169cf0105a52cce62d8d28961b296c5d7833318f5256e5f48be512b62efa585cb0b056e4f22585d08521f213ac87f4b03831a27a255bc50b174a19ec5aa4a7994f22c0a55ac32b177929ee55a8329066629ea55acab7064e338a53ccab506520ccc53c4ab599c20c9c55a4b03988e30ca57fd0570056427257ec3270666333a57bcbf31a5a19dc6954adf8c8a156c3d4924695bb2e5433b8b968c3f184ca7341218c3e048256bc67715452aae975866516052a46000809094d326ac93195668193554c064809d228529761cd8c66941b21fc6e5456f886615ba12bc62704ad028621980a089f3168c27c43f789d60fda1afc77106bd26ce02792de92ff0e54733495d87962832244c48912b924ae0168ee491bf013caab42ed809e0bb219ac04f0669234e01f88d2847b1d7411e48a185e23a023d3c26b26191c961d6861705de185461c82e08daf198c1a8445b850e116a369c2670e49188601486208cab1a8462544cd87aa26ca0f6c28903d9045e0278116894f21c49f844738c5e11ca252c2e91555111e280955e86e32a44603434b8ca61d1472742e5910e4f0a0dec0170e35064600a81bc826b24ac603400186e2129c000834a81c3302c3b68c0c80030dc400087df2781000622382e50322111c000830103221b5c349837101c204d425389a52a0e2972000c191088e0c040c884470dae1a4c32b8371094e1c9c44280e1026a2694295800106fe078c534444786e232d432a9470800300049e04381a48e3c7a1b8c97f14ba24a40c8838106020dc21d5c72b0e6632721b8c19107020bd4a0580d506e229741df844707561ce2223c28103220efc52e838105ea502c06780d301aa0dc40d1898f0c260eac1b88a5d18c62b721d5c12d0ab606ac55992eb099a237c223438195ae06441d586d314ba2b7c60e83710dae04e439891870db2129496692cb077e03cc3d383812b0e22841544ab1956234a21d5cadf183a39ec1d5837114ba54549cc8381110e0a049668af38b2a295a56fcadf03222bcc36b86d314ba0dc40f18e6895e72b7c52e83ab06e254540f1911a95bf0eac01a837114ba0644a70808f1d3e068c92395072a2a1e8c78b43ab875629741b88c1d0c72263e66c869287572b5c1b88a5d131e04d41d5498f83220f244c7819114ba538491a93ed094a3bf456f8a5d18a2249a4c7c98f134a0dc452e8af3026a541c9cd4af3931e064436b93912741263e1b889a514ba318c1c08f03131d25fe4798a5c86e329744798a5d12520dc2496d08b12fe33da469c5290c05162e2738e1d24110dc64968371094a40e21b8c58b06e2234a578c01b05512b7e46f820486e324b40c88887077e2b7c1b8872b10761df600b93ca86e324b40c88a5d06de221c14083bf15be4ae41b887370df21df473d8261210d1df6093877d281d2b7e09c94010e712b5e4948a5c92ff0acc4bf4a69a46a17923afc75f272a4ae2266c55b099a579252ec00111a524ae4958c0c94275814a3492ac93731d54a6648e19bba0a52458d4e1246a023c2ad85c925524e9410248a18ab6225442d8e248fc73ef489247bfa3ca2ccc8bd400183220f2c000459f9a5a342c697824319d10006000858b85f606420d3cbd9186230bc1218bea800300042538139034e0d2e4968738834f078c3df417382e62e1a000c1a703c604e4242819104f645346d1800106960efc6bf8d8119f2090c68b434b8a9222820f5c34914260d2a0d3ca6907421f7c43f8001034e1f8c73d892d0e6e4e6437b92cb01c62e742cf858b1aea360467c8b25172617540f582670b3623820d3c1a703211f8e53483a10fbe00041408a5d0fc615044968739090a22867788d288fc748d435187d70587173c16147bb90d61db43dd46679142352a172c1910602380a161cd811ac637ec5c941a7a8160bdc9d5400183220f2c9f1800082e72df45c4824316e5000633381a704f636bc0b987e311da19a42f18383032200043858105027250a473d914d090a1cbc07984ff26ca18e499a952326620f2414a83bf00460b9427085430f322ac477d82c31372) (q (ReplayFast.packedGroup 6 0x26049f1930927960bbc57c801715b213841f4879087f7013c16e887f07ba09dc34580010e164a1c24783cb077e0fec78783711ff6160c03a8a55149e239c51943fb809e0fec4c093e326120bbc317870715f212447868acc89771a2c25d872b10ca08f49e68bb8897745d48c1870b05224f8c17784ba96070aec5814acf96aa0ad45674b2d8d624b6225dc4bb0f652c0e1578f9f06b23f1a567cfef06b23e8a180c04f06011bfe82e84351f1915760548b2c89373f141828fd685bb0b742ad92ff07290c06855909305d240d216ec2dd0aba1f8c567849b160642d45b5855b25fe0c047188b43021e1bfa5a1c55d0fc62c160008a4896070b742ae87e3159e126c36c83c91e1d126e0008e3b09352b3e2ae87e300021c2c02790b522ea3f7487b9181148e2b3c0388b608abb0b7417e82dd0e5e1ff438380010aba12ec0278a5a897745d425d8fdc8abb0b7439787fd0e0e1cb4393800114b2013c8ba8fdd21ee15742ad802909c214941f98931111a4b24190917695f33e44158904295b30fec5768acd9f9a0ac487747b39fba415432a913e8cfb19f43d944bb886645ea247c0010e764a1c191848f22f5126e5668bad176a125451f42dd80020b7439c950108e90b764438af90e560b742ad83bf07960f74129957d0c721a4c44a849b0cb2389216ecaf90e56221c1ee8255250609dc000855d0ab6138406e82dd110e0f7412a9283000228947fc8fff1f2200b456c94791f990b76292804f1d620b7470c91751fba43dc8c18f7322ee12ec6294af9910e0f7413b80010e764a1c58183cb077e027c8bd91151ff60ac457c4b038646027c8bd4af986e22822563c02d158d2bb60168adf8d422b1a56dc0b308a92b66000870b05d21a845128ac71ff12b365128ba895934a841fa4ab384be331a539d11705820ad48784a2184aa3d1c11c476b81660992312c76b0c4a0e4c59446d584e209ac51043958daa0e523c0c8d5160d1de63bc87810c4529ae08e947301ce2f1250bc75901b128563ab84d694132f8c5a58c0d11aa301a502ca05055e0aec7df4a059fbe0ad487c49819ffe4464158918287f745d47fc82b12221017e02f83fa92f319e46514959971a030454c49458d6e20121bfd58706fd24b600084aa921f2ff41c48bd091bb196441240ff890203fca0e4707a69a33048bd46618bc2188a1bfd2ff08362854330837e863f1c1c080831e87730ee488682c1056a4122458c65b14091eae1a8865d0f5501ee014807a892300a40178fa6877341ac7c882b9208508161dc8204880f01cc1368490879f0f3c20347678ece23a21cac39515b20e245654395872a30c23eec06128391ddea0e801d0eed1e3e3c7838507222be2390c72107220e4c58c47cd809e1b0c38f47c38dde335a3ddcac907220e4c57647218e422ff23c7cacf070e2f42372d29118111b561c883931609186628a87c28bdb144c2e74223844610822c5c61326ed12362468618845f05b40b58ac084474c8c32e4129845e088c132408981120bec044812901210e060fe858c85a720842f042c38e2242aa0d6c22b043e09920d4c86114e5061630993ac82af2dbc1948b9481130224a708156825f0f3c0c24089a66a0222053cbd11b522ff2044ca91174e0222047ca6b169a13cc2c5408985a602240d6808f0bf2029c9e087d70ab20e843c387a9079620841c040a781120b4c2f88091246a128c0d6812f024e023c2428a91006a4c64a078e9f0c2e4f041df83c907960bbc1a78d8d1d461a8c0d483a10a8a3a4449680a6835323cc4bc40a79abe33246a882f319e502260d6855d01221b540d682d30aba48d4a7095fb0aaa02440978127011e121454893bf11060e0c01a93191ea2022417781a907960f2495485c927d628240f385791b1a0b0c05385ec8c4b1dac56841ad8dca152c0d64335921e0cd20d6c6e5012206b49df45838b062b520d6c08f01221b943eb87cd0fba0b4ca7092350a8204bc09388f3035a22c41c180ed090a2a4403384a90f1e529c3dd83c9177a237431245ed977a17b41948ccc8bdb2ef443a832916de2bd40b385ec916330441e683c31ead1eee19192d51c8e36ac241478faa4e4fac5a98ba51b12285a2c1c58315711b9637282d3012204bc98c803511611c861ca8ace8dcb0b4c048812f011e1214548806707060e84a709235006a4c64a07952b1ea23a7c1e586170b924be456f8ab3248e128c2f883c90f1e21847a98af70d461b94668870998160ca46c146e58dca2d2c6008c052b022b42372c6e50e122bd41948b268e13063c4ac894513ba1eec6ae46e59ade0ca466546a39a562fcc1948cb88c8b2eb4636867718d5160e56688d515b5129e5e98c0d16960d7c5f1438186460d42047d4e1011e055e91a86a30e422602047d3350702023a0aad09d09c64292044c2d3025e049c54880352632503c32282ef1d3e4aa42e480890e120552047c15701224efc253808f02ae0b4c048858319ee47742f885550a6a249c11186e48b072c7c3ef838305a62a446018d651a46160c33c84a30a8a2d0ca90919a8b07300c6798d651ac62c0c69141558b060552047c08f0703024436a8156811f2a445d382d3246a055c2a58091025e049c54884a9006a4c64a07808f1d3e185c02b8381069a4efc169854b090a2a44033838307920f2c1df8ab1177a189433c89f1a152) (ReplayFast.packedGroup 6 0x2adc13d80012a56503c98c94010c2e0bbc64d84a927d6569c79e854f0796170c2e58af7064a46e21c2c20507260e145bd4205840a47bc85b833986ae4712102c33902e6081433341a7834e2f84554826b12b6235460a8bdf179a13ec612435d8c8a0d744bc4ab783c63102192caf7156e31bc1928d8298df31bc1948cd31956090c6594c6f9b0a33ec1218d18956f03845e19163060a44e219ccab7067219e433d8db51a3e23546d84339834e2b2446a88a717dd08165f083390cee31ba0acc159040931062a6859384f616160008c40840b02dc2c08592816b375c0a980b504090b86401936305c21ffc2c24cef9cf64b3427f4ce9877e28220ffc20f0b5d07ee0ff81fa977f470c8b88357215507d60fa923b1d5630e2522cbed177e0cac5224ce78572470236ad4f90daa2e4a672d159013641ca671d0052b51338681a906106ae414a490cae318fa31344908c7899b315dc52e45898b12161a66bc4ef09c646da665c21b02fd075e0eb808896072c0c8de4cc78fd23c2a660c63b1e0d32d615c90fe995f3e3415c904096f72dec6828ce711aa3422651c5d30bae17646c74b0b9616114a64bc7d5275d321637e90da8ac718ac2b146d7854e44a499186d6941f46c427491bc862b20cc18a45638052158a422c04f141d0f9e62f83e68c33053430c470385de51e22f2c8530bc910563818414859f2114167468791061a1a35dc8610d75282e13d8f3884c718d4505425184a2098a2b1c64f0ac531d624b8cae974f455c4ce46eb87c2340a2f2c85d0bc90ee601483b88dd31ba437588e89607429c1ab916c903b0e5c40e4ab38a062e9a440c0c120a905d60be817500411fe68ba9055227e3f748c28b0322f51e8e559837c8dab09bc36a476b8ff21dac353478d8c061e340cf888086f718743d1837a98e33bd418d453b8a1214ea05dc1f5017531a615c908480bb490c5a9805c967f2cfc8d44c67a5f208e21a4d1b1214e13b48de41bd875e06f41a44c63802e316eaf3861d2bd9089e113821b0b91315e24b8d2287cf570c1f34c559a4614fc6924c3583c602225a6d19f28c63fba567c8af105d1bfe37f905694f71f945674a55a01e406421390028f4b29ec5e68c350656295218bc7a5169a10c4219903082034fac18b40fda8a203f4080841c98a742fc86a84351f592a069f491b8862f0c5cac386131501314629f94a8989704540898f9298930e7c34a4c47a01a043c83a4be197fe2f845fc4c3199ee33bc7d74b5789ea462a5a2c2b3057e3f1a554cb4515522d5a2f3c31725d5097612e85e6956b2ad45ed4c11802a0a525fec77117fd2f662f8808e97a30a6c57b91028a771d5c29d4bcf8a964cc25e2c4d719ed2ef6141914c977746348ca84e5231d2ed69f5958d16a52ea69db84e727ed245648a8c9f029605340cb432f865e03dcb054ba78a62136a18bd3eb2b0e3b8ca098316974b227c6e14b6b9f463f6c1ab8fee96ab3c04a144b4da01a10dc908405da5d60a94894805d09052c0e3188b02968703ec7b24a7393f248dc69547a5a446480421a9020882b10543d247b98f7229cc794857910b12c2e00a8bba9047195c411453b9eda15dc29d8ad89607026c2b74af9803a57b256cc75726e12b26a798c3495172c4c5fb80731515258642a89608bdf07e42c34203840617ba4b0c85b10c222523fcc6ad12c117be6648a9919e6359c6b285ef18051ad635a92e28d932b243644595854e16543fc82a7054a13fc2ca801b003a376a00cc0191b4d0466000811895ab3f8490290dd09d24312567d2ef1a0e47e42179210959b0f041114a7384b63ca2255ccf1095529762998350949f292424a8c06947b2a7c0608b92941f09c48034455802a55f422a4a0d88de0982169c2d3071909fe13f943c83a30b940e84a05801e099413080fb0041260600b834e8d97475c36547b38836107430d95e08e0f151420e45838a6622fa0e8d3c103a10ee621a8e06870f000416ec1190e6d074650682fd05ba21fc1dc8a0d07920efc1e58b8903a21f14a8a87390e6e1f8424286f704021c1c2c183868e0f07443f182dd141a0f2c5c480010e0d160e15d82af057a3f0a1dcc2dd10fe297450682fd05ba1f140e8887f2a2a1f8439b86f70402006439c8485141a0b8c38583bf0792024c3d98387140a442c1778ac3299a29cc1dc87530d422c2c56343878b0626041c38bd7179e4f545ef47b3a2ea460c85a82ef15861eca506d41703a20b7443f951528f61f824c0cbd9070e2b522efc0190bbd251641087c68e0f2f4c5688a49180e30340c6915b17e5006637b86f9003112ee20a855487770eec4a2448f9696030452441d185ba21fc52e81d087f721fc506883a83a3074439382dd10fe0f7413b848e83a30b741fd878f10fe0f7413b87d30d161a2400087c909761c1c51e81d1090a1cac50685610b060e1c5ec8bcf168a23545ef41d180021cec9438323079607441df858300ea408498483591f591c1e9848b0289770b743e483fb0f1e21fc1ee82770fa61a2c3448001097612143958865141a158411e87070b0628f403a8fef06aa3f6a383d309159d12ee43f873b250e3e0c507849180264f2a1fdc2dd10fe0f7413b83fb0e4e0b74247c7c91cc6283417e83d087f70b7443f83dd04ee1f4c34586890e161f2425d83fb090a1cac4328a0d0ac21fec1e88a09009e)))) (q (q (ReplayFast.packedGroup 6 0x52ca35bc167169d1236137848c8ac31adc48c85610ff607347454bbba66a18e4a00897c968b275c9fc4a31892e2e023f9c6ab0fe5286639686330a56178450c8692942f02140ea81c9142d26ee27a8d3a8ba318e42e8497d8d2a4e440e848df806607645b4452d92fa093cb01852c866f1f7c9cd40f181e20b8c17e82fb05de476c8329173229e1a8419b8ff7004a043cac588ad116649ac4dd8969181e237c88783030922476219bc0f105fa476c177914f0d420bec83291732802476419b88df221e26c4ad3926b146103c6078932f20c903c60c191d901e24c647fb40f1a70e472c315802d01e2471c1608435168a42c40db8eb522e52d169c391cb2c722f048ed449189225072078d63f186a3fdc0788b4523b24cd48e5842917752d160788c351fee10d45a240f1968a476c07893cd23b230d47fb8029178103c661a8ff723b62f348328bd123b2060ca91933505c6453c8b991cb0136043c0784bd1a2e6476c61a8ff72162009c1dc8b44979b30d47fb90b1004e476c3fe89ff23b2472c5e0c3b922e52eee5bd91ce975715d4ac64b7b8c7253ba5aac30517812d1699a91ca877310d43898627009e0ee430286c884a32b9402a801304a208942e44b03816e37fa506c22b141a06b257ccb451ddd2b3e21c80888cc318d43e985130cc2224a55bc02f005a40f24d7d2ff25d626ba3c6c7550f1a0672485c90b242d1986414881f0e9a1982558ca99092a358a54ac0012722283e04881d0941701d452449fb802e00748a98f7693ef319c8a9834e880f2c7c6b28d511ace2a642038c028e3700c4095871a83e707cc13249a5a3d60fe24cfcbbb19ae283a0cbcb431c69052e0a5819692f31f5ca684961aaa651a4065495b9b6e0f42496c6170c262be4af3404787ca011a493c0851ab523be2509286911f1f7c9c848698e5e48a2254c92d0951208614c94a6876721e438288210765209e124943687670ecc79a88268f7f039c377832b18e90ef6074934f077a22d209bc085011204da3b5c76b10ea527a3b5cc2d10e230ba372c085011204e2366c5032a7103ae01680eb28b91b161c894ec8d1f021404441278ca6049a341c63513ed046e925811a89571ce443f84aa8ccf0004a80466380360054046c089010a023232ec6331c221a3a322c65913f511ee23d848104be1daa31bc1850d1d18462f8892d2c15098e3e982628bd7005c00e808c8b973724a6188a2855b2d4c241825b04aa097c31b82ac882b10543fd45c3944a0d747f54599a48601742c1853c88fb018460f445b8dca2eba1f0d02723250eee0798f6286f33dac1bc43afa32a3fbc21a91c0873b08c448a406f80de464a1c2d653060a0cd447740f7850603dc2518136868f212c5d5432f8282054a13dcd870d86360a102c85d1b1650420fec5f123b907ce29a8e9083d704fc0a941cd8bba0eec1a841a1868e42720a9c3e1009a223a093c30500a611f206ac3e1060a014c22d40878c5a189c8e04085810e4c641e48084810f02142e18139010e049c0e480d4824f02140008e6b1cf60cba06ac08502e205dc06a8a9516a9035604280d516a903c6317862081a7197421040b59422552a042c671010a021e17d839c810b07cc9a880010d2a02140f9839d01e209ec2a981a1010e07640a98c9b039a22bc36783cb077e1e1c0f58ea70409021e09c80858ce207cc9a880d3024e02140cf81f301e209ec2a981cd25461a0c2e580b5157502160f99351010a12141ce83cb077e2ac2042c1f326a203c4069947d024e0764043808500021a5424281f3073a0f2c6f995ff0f0e0efc1d781fd0b320e143c38b030fca03b45ea40d383e64d440f9839d01e209ec00084a9133e161407b80d30c2109e613c8bc283e70e7c0f94325a15231a47d141f3873a07cc07883cb0b7d07ce1ce82fb000203c40f1813904f616148ae960b0a8e076caac81f3039e17ac6e98695073a0bbc1cc83cb077e33bc19245eb83c60e7417d8e7a854b1a8415244dda42640cc2149220834f423489784eb223d054e043827b02a603d4780842b2a4e31640d34153810a1a0c0a982ab2486187433184dd0a79054e078827b2546172c0a98a0b1eb90e7698c839c89bb03c413d868309b9172e36292a2873b4cbc1ce459380021a521cec27b073a15442c2439d8b264f042c98547027217c40ed827b026203dc07a80f100024e1ca3d8b9d03e747740f942f39052207c64e427998022f4c1798c0483e7348c6a88d651abe12246b341cda5fe0e742a941798fee516a091c9610a7903c607883c90b9607340bc8123035a03c20bcc0f102f209ec00081f31936269413c8dd3115e1b3c2a78695173a2bdc8d541f38b96049c0f980f08b9703c462085c381aa4cba27dc5eb09f64844316920e89f7189c314921286f346fc81782b1226d0d1e85484351f450a9631686cd25424a620fdd295133903c69f1854d01e1069e1bc837d0cc64ee2078cc4103f62adc0e68dd301e2324c42a95a7284503c60fd8c41039a374c000854f0d2a150c0788085156e4cd413d82a507960efc5678927115e324c43484fb0d9e1efc0d340f19882021c04281fb156e4cd413d80010a86153c0e68df3159e374c4938ced1926215442985c301e2508c780960f068e0f422e1c2a5173a13ee34a8cdd17a107ee2a681fa86bb0d7474a41fb9cf6096412d868303f6) (q (ReplayFast.packedGroup 6 0x8240128e4b0846271c310886d1262041c9358c0f0dde1c8c4e4824f027a01243404233846a050a06fc0ad046e0bd406f41c5838a09420c0c5f71052173a0a6c5cf2bf60b9a0a5c03904661b240c0814d0296570a364c2330072285a128c25129751aee27884be87cb0f945ea46458c5e4ab2053c87b014d183644288ee81f703ec482459f844a2e0a2c1c77724d910e62c18a2e85a720ac16944238c5e1b221a5c0850c1908ee1c8883c80bf196402f40a78fee3242029c439047658fc02984750df630ac21183cb110e4eac381933505ca4f8c39c83830ce21c2c254854d2b9e029c5d3834a814f108c1e582e52c7e014c23a86fb0e7212a42a695cf12520b6c05386710de22be21a5c6f10695108eb1f805308ea0b949f1888715d251ec99a83830df61be411d828f0026108c5d393ab0e161c0c1a587390ce212a42a68a031589029e99a823b2c7e014c23a86fb0b3e30ac2a682e50ce224a432282e30796029cae78a7a8c8b08ecb1f805308ea1bec615888705ca0e0c5748ba717e5167eb1f80530233046423a447385d243b21f4c2b9195e43b457690f8814f2eb41e583bf014d0d2e7f7834b20c108eeb1f805308ea151c08c405380a605ce1e5818280a719c4443892900021cec242872b166a18e4a00829505224c2447093352a46005c1df83c911624b5c2cf817300a629fc6188a2f0a8e08ea0b9c7e5155203c4080816d17ae0cfc5f340538b3e24a439d872b2a4622c431c829105c60a540118013266a221c470930928024f8c3388b352c7e1c2c0b9864500a601dc56283e919c20ac482643e9821e0d2e8a591950caa470a029cc4107be0fa41a580f102023f1c7ec901720663fbc145813f12d2026c029889886970f7c31884731f463ecc7d58fa51f423e7c193834a88e70d5c27a8fcb15da3fd21f4cf891f1e0d5c7ce417392521cec3959523116218e414882e3052a008c99a888711c24c24a0093e30ce22cd4b1f870b02e6338419383e90562305c6208f8909ea3e721f4d03f208e4114239904a82e74cd444389290e761cac31c93090ce22cd4a00952311620a442cf82e3052a005c0b9810f00ee2cdc61891dd145e33641f44173a66a58fc44389290e761cac31c88e1261219c459a93e32802548c45882910b3e4b5c1e483bf05c60a540118017100a2dac1938cc91f5e28bc1f486bb06a205cc66285771bf52016620870b11da55f4349865914962db44028ac71f5e15dc8ee86f1064e3f64239901a8b3f24a439d872b2a4622c496b863905220f241df82e3052a008c0099335110e2384984940127c619c459a84852c7e000438584e10a8623b4abe86932a7a292c4028d890a9a08ec2cf8a0900ee305c5b68ac718833f7c7f88c4706ae3ea25b6cb6d1f660d5c8194ac7958e57043508fd2982f3e4c7cd95c11f2d08ee2cf8a0914da2a8c53e823b153d2cde6328d411a7e33ac1df82431a191ceeb1f88870e761be4338947094f3000404f4a45891e2eba17bc00105ee4fac23f4a3f90e221b46a745118a22526a4ffc2e3282d27f67f58111235523fe7d884311f51227e6918cc91aca2a646b48c7328da3452447c4952a5a04723d2c7a514f2090c522482380560fd449d88c301d600340b743b9925a503a19bc4670c210406b1f90eb266a432419b88231f6a04041dc90908203208c7da888f02020ac4856488fa66a4324b1f90eb10463ed433590e90c720cdc2149389219d040699a90c92c7e43ac4118fb50cd643a431c804b020218bc77c90ad021e4bcc81e466b809600a4317851d086a0ae4327893116c23be4621866b11d61c3c13689d51b85040684b888f21224cd486488231f6a00a4b1f90eb0c5e42b402782b1060a227c867810113fa40f404d8c0f021e23fa4fed0ad009e0bec61f489f88524de444f89c6911f208c7da963f21d64cd48648337077342b41dc85d121d11d8621a862b182d189e0048ef8866f1c2c4118fb5066e43ac856804f13fe40f4012810f111e43a439c86270ec2433c1dc90c913fa284c868488f8e160cdc87590ad009e27fc81e88231f6a0094087933521922cdc84b8001111e0bbc51f4c179df20024310488f8c7242b44118fb505620aec848888f21752cde3178f0c93ff1ff4856833721d6208c7da90e913fe0ee48644337a15a2cdc4118fb505620afc15d909121d242ec32d8336966f2cdc149903c966f0bf44118fb500022cdc87490ad009e043c9c3937d21912cde000872f215a43640278113147d2ade1cc95269047208c856940121d203b48678427156d208e85688230646013ca008b3718d651dc23a4b37904642b4a0090e90e2651dc875482390462ade1ff90c89047208c17d8ab6904742b4a0090e905fa43ac389862b009e1b2435082ef212d016602c808c81733174afe848310b602e220ac41511291a363198c170d1a208c59b4c3d82224a02612cc872aea015402b8220983f0f349a9432d8ab216c42ad425f84be0df41964c15a936156a5efd20b205610a490c4bd585165672118c231156b0bec06e4a43956a290a1dcc02907711096a1380a9015638d421241818a2a06022b3c02d0acd1aa631993f30d521a325e8cc3d0c6a1d4c774413781ea04da47ecd611a2a33cc47e8d5e979b44148769041125643e25e0d169213a0d5c8ca46a98fb21f243544b4f829a332a1e2c14f078a) (ReplayFast.packedGroup 6 0x95cb1f8fec84af3fac2228fef2a5200ec657947b05c6008c9dd8325266a3f7c3158dbb126224ec49a926b116626d41778fc9125623ec56f8c0f2b16032c12b8269041e1fa49a080e7252511167f593351fbe1d8c222832509ea126c00b803b195e58fc7f685550e821d143a18fdb1fce0d3c1d188fb1b9e3f222aacfeb0ec61114192849b007632bc7dc93351fbe13d41ef864f1b7624c42078fc905de0a441ab87251fb5126e147849b0aa70bec7c6449b9f723fac14a863f1fda0a3c99a8fdf09ea0f7c3278dbb1262126c207855289370a3c14a863f1fda4cd47ef8dbb126215547f387451fb64ae417783a311f63f22222cfb91fd60adc3f193351fbe10ac9de803f2c72126c7f684dd195e36ec49884450aab3fac7dc864f008e154e1778fc889bb0bec9de449b9fbe13a4222cfe7085b076c366442b9fde339c88343e5925a0a5207fc6fb29ae03fa1f1c63916f619642e88a7713d610ac9c8924325d61ccc29b93b30ac2219202fc6fb00be2d9a1ebc95918e50f1e35d93dd08890ee68d5864d232d0e168e1835921550dc61dc837119d20ee41b8860d18020efc1c28bf286e3014c0bd88870002121494383712782526c3ef95cd2656038408043b9877e1ce42428a0909422fcc60083858bb230345f187e9169607a4504800114922f0c07383d704d24f04029838315a205ec03a8f4311ae30140c68bd30736302c070853f10d61b4c60143358cce12ca197cb1f02da2ae2179c3e3013a20620eec62b2911075e0008a0e83971d4c6e041298be2144c5cf861108da04a42a9855513d61f4c3e887d7124e0744ab4861d2baa1cda094c61108de11b419b85f10a2614c429c8537039604a46d241cb85e657fa0a9c5f10a26154c2aa8611124e1bec3e341278a6256ba06ad05f022246b2061d529002e5a2a03ec51312f1008601082ef277a0a4486380c3263d00860108c35201500869f19073004a019c8ac828919ca008410381eb241e049c8909193057e043c03e913125d60dbc71c91f72392054c09f8149218e481c01f924c80fb07ac90781272242464c15f93e320e6043c012806719ca008418181cb03ae01f453b8e3880fb464c087802501aa01f20ebc3351149072e9f5920f23260afc582806722b20a24a08831b100a329c0eb90c7007e379409d8abb0395075e0b68167149a288c2a684b0824f4f8c83981eb2326483c15c864f00964564087838481871c941ab91c8804307ac90793e320e6008486393bd007e4c2417182ef03ae464c98f915919ca402c0878025018622b4475896d12c6448449691c903b64e04366920b240e13941f2953b009a149455591f6804330d401091c9024e0bbc1488357263d049e8058021239204fc14593e320e600ac0f5920f22b233948c9804f057e043c06188ad11d6258c890812706064bac0e5ce391131049e907919322b223ac4b1912124d6013c01582d10c1e1a0406ac04d157647da010d3e320e607ac010931905221c948ac8ce52326013c1974021a7c641cc01581eb241e0b8c177919322b233941978035281e0ee404480ed0c2e44840e581dd23ee4be432782b304ca035409385c9027647ec0598020865f0a24015920f20160afc08780c3115a23ac4b1912102b64bdc9038e39065e47da0f5d40127964cd43fe81830026005c01182e303d610b480590732a46464c8ac8ce5021e030c45688eb078e472462d91210e7620aa1e3d335085a126c9098357078d126e0c186390faa0f2c4768784885b50043fe842d1f360f1c0f5818305c64f2c01180130c723fb4a918fd7013617943ea84dd2aa6159c456860124d60b44181941d09351796a0087fd085a3e6ca918fd701360f1c0f5818305c640cc31884f50acd137627084eb0f121d4c812442d8fbe18e49c8842d0fbe2dec0f587fd266a500426e85e5020a1bcc82f8111235a1a5447083cd00a610f2379c10f022a412c34a88e105620f345a445e58fbe1a541c68001107a061226ec7df1d3210a47b7838d000241e4893810f030a0ac41e68a32885b1f7c5bd93cb00461ff499a86392802548c47f84dc83d707ac1e3d3cd085907ae0c193cb0046005c3fe93350c7250045bd87df0bca548c26e932b078e4e440c187fd266a50040f58f9b24b241cc828904b20f20ac439d842911e222a40b3959283d7083c815921917be457c89991bb23aa0a2404d82b1021e07aa26ed0332106488426e91652386043c026939122760ac4379873a8bcb23fc2f24115821e045483e48ff83061f7c34a800100a60f2c07088efab0a53c22f2c7df2796005ca0083571fea179434a8a4b28e12386399872b16690f1eb4583c7216522660a991f6907b0f3451c482b96f647da402cb0514a11f96191941117391dde15c8d7885e300ec17894fa8e77013432982b12ca51c0e21a82b916c1004605f806900211b265648bfe8bef2a8456b8a48887b55dc51c443798a64074629843711fd10b699a842d186a3ecc5bd90cd08521f7c31c86952722423c00090ab0562291c087903b25ea425496b8b54885b2dec3ef8c35218e0a4c7d486390d2a4e44000872f211210b485f909d18960ac4523442d887a17dc21693351f5117de99a90bc887b4cd485f42f5804a10f2173c1e3184904be042803f025d0946377830a841721c46e34209810a12ca09ec09b0c5e15bc1ef86a10416))) (q (ReplayFast.packedGroup 6 0x28ec541886d29f21fa40f4816716ee2a6419294bf11b629f4193c33d16a10c962d0854b153d0c1e15b81571b2a1bf417b938a856f055c58694171c7d08160dc820510f21cdc36c9416840b06e4157820505670f2c586420590ee055c0428b1501120f2c1e68281259a23cc1dd82051dad0abe02783cb18f906e61e5832282af0adc1e581b902ae00045528cd3064e3032134c8d5077e2c220dcc1b902ae000415b83c904d20abc5248a3b0722239a157c157056e0f2440382af2c7e0dc2157c2af037209a40b3886f07220c9ca878cb884d3055c02982b28373055c02981b9055e09a4159c30715a10abe15b83c916de0c9c5a54269837209a419293c107360e0c15b83bf02ce0acc6558cb306be0aba159c26d064e2f4c5f1836717e506e6134832527820e6c1c18157056e0efc1e48053000229245368a2b147629f454188ef29f2059c0dc4269864a055c15b83c9100e014c0008625056621ac3b6826914560cae51d94f902ce0ac4acc853f153509a6159876d10d6055c0298625064a0adc1e4880704d20c1c193807304da2dbc65e89a7056109a63b6886b0c4a201c5a58ad102f609a415ec2b12b320af2192c15700020c92194c53f05610c9654f8c07064e3332183c15700a6000457a832714550ade0ab8001009e268a159c15700022a8c605832719a1055e0ab82b315422bf460442b38566055c536833317850ace0ab832b065229220abcb9d02ae02145ce82b707960acc1838339064a301c62285a1181623cc1df8bd319522f8a192c39106520c9219ccccd188a168466888f3077e32ac6548cb2864b0f2c1038bb2860f0c9466942b3973a4d441c182b30d4602141e582b70672334c6678bc30cf20c1c2a58cd08673021415b8b9d26a20e0c15986a307960c942a58af7060e1c22192cd8506523032183c16704ce21ac3b69599038601e415ec53f18090ace5ce82bd07960aca15ecb9d02af0f240ab42bb911236fa0abc15716950ade5938af506522b42158c207012608bc15842b3840e02141df822f056633246b2832918050ac637882b08567021404982b302021bc49df88f307061dc42538d850652334a159c78710c64efc4798c9707060a9c03684a6845f081c0b3822f163d0ac63c38100855f152c664429d8796037212bce73029905867398467027612a435a8e0f0a6e17e464e413b88ce1eca028c53100a103b6254833509050036002808903b2003409d8005006a022407682950c2e4be404286dc827754ac00240ed80da2d745dc406d800a02240f1806c80f70d8c967406d800a00d403680892a56503c30b808d00aa01ec8f781d91be642dc97c833880f701b40028089055e44e40ec8df3211a4be4800406d800a02240f1800500da0acc15e90430112021417d820c80db0014b2182b3057a0014076804f001a4464889871300da30a4877406d8d4201b4888802d084e108a036c3ff0009003661a8005800a013c036800d005a01ec09d8161056658fc1bc871315be3edc17793bd28f60a447cf8af90e4a1c5a0d3c05307410586002813b1f8601ec006806d2c7e0de46dd893124d625a47ea82ef277a51ec1488725202504ee03d806d001a00b4002804f057e043c158816115f251ecb1f813a82c3001415f82b100da003403d810f02c24234027802d2c7e44dc6dd893b1166562cb0290f122560bbc9b183ad20010586016804f2c724ef409dd1371b7624ec459958b05de43c203dc06d000a01ec15d82bf05621f8c09d908d007e4eec57c84e9085a44ba09dc3ef02be13d40d3855515f101ee036800500f63f0c15787e302763ec427a84eb15f21554811413b807e4eec57c84e9085a408a03dc06d000a0af415987e300f63e7c01f93bb15f213a42168fc080f713d42758af90aaa3f02036c00500da0afc1589335223d01b6002806d05664cd47df406da66a4022006c00d000a01b415993e31f1501b69f18f98801b00149f19346800b001400693e320b9003605e80051d8e3b248818257266a4cfc24d963f237e00349de832500f6451c4d9806c80f70a449de947b000a1c944f8406d9b7624ec45980291256562c03b813c801b36ec49a89b5127622cc498926b0c5e012c1438ec71d9200a41ef82e305de451c4cd88fb0d42303c56f80cb0d020e8c3f48307053a21b409d926f11d21d243a0834f22dd001612b9335267e126c15c89d9126224ec93588b3001a0c949de963927760b8c882842b27c632bc17785e521da2f341f480050eca266c47d8c0f0e1e0434729939e801b095c15c800d27c64102006c4450856095c99a933f0936276449d88b3115624c421a862b057258fc882800d00d60d5c87a806d02820adc6e792b90f5e43b2036c02907be1794340816105210036b1f9105001a1794148806d06ae01ec87a80090e4a11cc310406d80520f7c03683570d0243d40b0c72521d90036014800d001603140b0807a888b095c99a933f0936276449d88b312620ae4321947b267232bc22290ff02821796171802907be0bbc876868100d6562a222c257088a15543f14567841e208a2aac7531d25126e2708257088a1f8c2aa832509ea13ac215849b056d155612b84450fc600fc9dd842b09d210b415b444585820ad488142b7996a46ca12bcfb91fd60adc3f193351fbe11147f793bb064a095c27084eb1fce126e3a9856484af) (q (ReplayFast.packedGroup 6 0x20bc20d873503ee4c8a047c54704e6526c047825b08de20ba047c547293604ec2fc854d079a09cc04782651c1e003c0cd846d145e161c566408fa93617e42a383cd03ee07e4047841b26461cd2047d45704b209cca4d85f90a8e0f340fb81f90446016c0f283830a9a004c1fe88590aa20ca4ae5808f121a23f2194d49b0bf2151c1e681f703f2088c20c846d28ae0964139805b03ca0e0c2a6801307fa21644f585510652188c78385dd011e37bc47e432b87923c4a194d49b08da515c2fc8547079a07dc0fc822300b6154430b9321121a1eaa193c8850e6d020e237805b0105070603a826d132a265c46588bb0382092410e43258cd20032186c22f171908161028cc8860f018476b4205810a022410242f7809e1b0c20042d98bf6383a16bc34905ae4294272810085af0d2427384f3236d0b163e985010d050af643c82b78fee1782159c7df03ad0abe476889284cf013462142438ede040210ec26d2889085e7f681b72155065e0b88177043a065a108cbef0cea2fb20bdc85b097905a653c86ce82af014c624413592ba26ca089c26f04ce2e4a04fce410cea124c1a3408384e6379a036c04f00da027c041817b02ae021458683c9077e0f2c13e83dd10aa085c0b4813504220e4c121876d0226446c95c82fd2a56500417782fb266a234c8f891ef02024544836879123c619dc0158ade850717ac1a7421792922822108c083013e055c042827d07ba215458683cb077e01b40b481350486044c88d88d31219055e04f81570112084458687e50fce4b32108c2ef042205ec0ab93eb09510846044817b0106027c03687ad02ae0f241df83cb25ca0bbc9f592330c4a28247fd81350eda0afc8f493af23c905ee9e0808382f602240ab8083040b4f8c966408380da1eb40bd80830706027c58683bf02d2081455085f7145621c41e581350eda1fa41088a9f07920caa108c87112160c3438a9440840b027c0418b0d02f60e0c1998b2700e609b4650809f164e01b43d6880710d61db465e8d6f040a0f241948b94840b201c59383c9176505ee041809f00da02141cc8b0d077e0f2c0898135048605a668c8333150504d655283331b09044e67d833314f9020e036804f175e020c1e58399077e30345e9824317c5020e568806d013e3024438804f175e0e0c3d6808307960f240708b4b02f6099c15e4083809e2ebc0ab83bf0112020c52480f5079630ec97284851411020e03687ad180e013c5d783bf17c6027c6048871010626544c989d7139a044c1e68c0d01c21fa418687131029044e603809f1812020c4c992e9132a232c568826f169605ec0f4821117c9027e089804f175e0f245a5806d0f5a014c04f8c070796303431288a68227221c0ab811307ba09549d982ef02ae221c08983dd04aa4a0c09a86690532000413b93b32aaa014c044809f00da1eb40278a5b0f762b8c63c8073269a485c4ca88f5058904d60ab888702260f7412a928305324ecc029809f0dfa01b43d6804f27561cf417786af090a18fc4ae95a312421fcc31e4113910e055c37e811327561cf417b94168227014c44381570dfa01b43d6873f03064f2c14683bf0742005c41d898e813f53d40ab406d82d204d4027806d154a31fc6068333042e3612036c1130ce205a40368157009e081437e868b0d1253d404f8283042e2ebc5718a2518f231341c5958285071bf4970868716f1085e089816902ae1bf4036868b0d12085c23f93eb294e0b6434392431da21fec5da421785fa52e204fc485013e4fac3438b40840b044c3388169026a2c3419c83bf07920c941998b951a3253e4193416982262ccc036413580da04d434780010226055c1e593bf259a0c8c3f287cb152e219a09ac11300da055c15986fd04e9044e1578c0b00da164c6c3804f18fa055c55183331b0653d44438053077e0f246bf8c4f1a362e5c36a886f0f32121408989ed258901b60ab804f040a01b463e8c0b1b0e04d455183331b061bf4a298e3f29ea0efc1e484850d7a35fc68d8b85172d04d6036804f18fa055c042808905f64b32036c205056e0da41838169040a0adc09a836900da0214044815701ea0a0c07b854b177a561c1e7943f019e0b5c5f88311042e2b04587822f1cfd085e00082171702348c6958d2f04ce21b41df83651a15085e00081570606013c03c8e7f1a9a2954534855f0b9a059c5ca8b99171a19e42cb902882d3081415b813506d201b4042808902ae03d40278ae316be085c14180f70a9604c4630958718e60f3ca1f81691cfd0da6042808902ae03d466f8367a65e39aa183c2b7010a02240ab8217060e0da416b4307856e021404492cd02ad0b5e61b8156842f02140ab804f18fe2b8c5af8c7925ca4b3424280bd042d04d615b81350a962fcc042808902ae013c5d78bbd050603d461d8b4b15a2300c1e7943f02d239fc2a280fc826b0adc1838c0d010a02240ab80f5009e2ebc61d8b4b180e16840008c0910da504416b82cb17c604d438a8b5a860f0adc042808906d2055a15bc157056e0c1c60683390dfa4e2c242815729ea0d7e1e48ce886732924604867107920efc4368ad116962f8c1368c8f06ca301c2a58c02860f0adc183867107920efc19283331b0a2c9c5ca8d1904da0c9e19385a30b4235942a58d7c864f19c45938167297e236c1938cfa864b19c45508aa51456) (ReplayFast.packedGroup 6 0x79602281e110260794aac810f0bae174c7828e450a62591c6b680a71ae5079640985d90baa174caac8e4502a208a42d58985111a24f40f295f11e1107960a881e5056d08a601f881083cb01342ec85d72be6104c78c86531ce217443958733087101160878045266a3c720acc09d0bb21754ad58378808b0784318810f008a3cdc0f28f690a62003c7a682cf068e13842778e6126e23dd46d6861d2ac215e40ea8824801f14c4233841d194605642fd800e83cb043c0228f3703c218c427482cf09823d3444b8337126e25947ba404583c218c4087838b1efa01142148dfd0d1e08a47b484e9059e13047a6889703ca24dc4b28f750be2287c259833510ca1ccc2f094708453043c02284291bfa1a3c0f0863106e23dd42f884fd075a13d473081d911be566c0198619045217221d6c5d50ba60b3c6cd85751e990dc608781e10baa174c4b284ef126e26242d38207041e237c7304045821e00b40f086310bb217542eb85d301020fc47a68f6906e23dd44b284ef126224dc446898903da10342d38dfd008a083c347959b1cc10dc62ea85d306e10e2e01681e10c62043c2ea85d3084e0ab404083f109de3d347b48f7506e317c42ba8d44869f099c98a43238baa174c2ba85f11ae90bd628a875715b233647b6410fa66a043c16cc06d1d5d0ade59d8de0821f0adc0f0863105ea0b3c277810f057701b4761410f83c218c415b82f5059e13a4040810f05fa175c2e982bb1ca239542f88d6d06e214c472e84271c910aee2ec85d5056e0bd404e844312aa22cc0f08631059e13a401682bb1be2399402782d92aca37b410388de860b01b473242bb83c218c415b82f5059e13a404082fd057601b41b892b50e523b2475f853b084e3aca17ac293021e58e470242bb8e6220b437042b7864637dc0f082fd0526386c99a8f09021e393415d8f450a2a0ada15dc5d50ba625942778931126e22344b689890982169c7a0820705763c940f688df1bd10aee19c84ef12ca24c44b684c11e82201c3528dc0821f0c8c087806d1d6d043e0f0829305fa0c8c99a8369069e18a41a485d70ba60d1c08784e109da13cc7888f150be24ad441c87290e6217147578351009e14cc64a410f86d2043c4a88f20821f0d241b4834f0c520d1c4c483791e2a043c4aa8d2105763a3a087c629068e26241bc8f15021e0aee31f961c821f2404314834713120de478a86690bb2174c74792b500023abc02789ab05ea0c1473895971bc2043c15d8a5e86f317542e995b886d301b4706434f86920d3c1b88e2a869f0da41a78f4906e31cbc31988690c3e214423b436989ea13cc78c8f150c661cbc34686a90f922144731434f869e18c4167434f9e321cbc319886910a21aac2e08591299d0d267008df71cb618c41a3c4f5059d0ca60368e3c86470bf414981e10646380419493351cb50ca61948807067220e471443298d5a390a191c2fd05260c8c31f8328867317542e9896509de47b2194c6ad10d21b7c3718e0d1d920ca46ec8339266a3aba19cc0010d5a21a47648435183d0ca600087310e521ab42eb85d3243e079475786a72c222dcc3fb84a11d6622542138d4286470bf4356863f0646013c2ec85d70ba61b7c371873105ea1fdc44a8c810942325217ac5d90baa174c64184a119310b6604e8f210f9e0bd2167cf211296377a0e7c895082a15ec3fd85770cca073a15dc00127f616c4553413b8a6204ea15bc8391c9a08d4aa842ad884e3674133d2b71c65088e27784f51cb107de0d782072c9902de2db8467016602dc16c84a883eb57c492f864483e300b498a4059806a01620f6c5d90bae0134214840c83cb02cc58141e180da3b520e7d5e5055906ee03a821d287606ea0cfc6ef01ce1afc36085d3101e3d6c98b802513224bb4491931d04a21294aa9804b2a4a22b40f682ce83374b34898418b8e5e1a3c31986ad2aba12b4259846b08d221ec581865d056e1a9a090c3350e6e12ca047d335079204840cd84a1010a09cc2a685470bf2062c081808f28ae15441e6878717b207940cf83c103c24b6430d81ce833f067c48687591ced0796a2b8121010a09cc2a685470bf2062c08183cd0aa21e1c5ec819b094217c404782390782078457781f5118a2fea0f0cb53113d073e96c8e6d1659066e090808500a612b2081c859142a11c425686fd0205062e09085f90be2515c2a3854d04e602140fc818b033607940e781e10eb207c451783c913f507c62c3846b0b11079609082730bf20f720cdc85d1ce632da090c2bb02421534a3e8053011e151c2a883cd03361e1c3788a0129360f046938d2b1a46349469783c918c2342c573858f096e28fc0f88570824304840cdc0530aa21a52090c2bb011e15340f28121009e0f24630412180a6023ca2b85470aa215340d78121173e50e44a18d2b1a4634946938d2d279212dc3398677231a3f9c13391988243014ca2b85470a9a0f340cd84db09b2135c00b801d0c3a04841fe8f85177e27c47a78ec08337023ca2b854d03360796aac8942833755643bf41039d1a040c26c408f84e6151c0cd808f0be60f342da800f1599066e04785470b6a0f342f994570aa207dc111805b033624340fa419ba8ae0964139808f0be6151c1e685b503ee088c02d81e50706004c9b685f10336096c2a687b90aa2110448685bf18922bdc56a88fc8337))))) (q (q (q (ReplayFast.packedGroup 6 0x5647a640cf89ce130a056c6ab1066144c3e38f2280b307e413b823880af1ab441a896680ab109c022c2670a4d00de99a8036807703640e381d30eb100de02281e1006e016401d80551c263c5427982311c89015601d8059006e01140f084ef044608c4713403b80aa016401b803b0052033c11880370076015401481e100ae04b40a6896d01be130408781e1025e02b40368ece825f0c140878f751ec207fc09d8f44825b00ec02a802903c218c449883f881bf043c0f08f2f015a3cda02bc10f03c239640568e608077016401b8045021e07842ea85d31c263c7478a881312d63c240578057130a00ea02bc0451c2607840878f1d006e3c544b58f09015e204c02c85d50ba6015c01dc5a9040e00ec06c40579316273c0f0896d09823c444468305021e3c7401b8f1512d63c2402a805702763c1202bc5d90bae0134af984131e32191c303895f0f5a51c202ac059006e0c14022810f03c217542e980571c263c7478a8de1102601544b58f09015e2dcc1f38f05040e16a44c2888d056e565c738405580ae378401b8f15008a384c02c81e109e6139472280551e21015e02c803703c2037c09684ef09d2088c6fa8f6100ab566c46f805700aa167a096c0df00b200dc0968df5025e08c472c412f821e00dc7ba830503c200bc0ff8f45015e2dcc79782ad28023dc2096c0df021e0784096802f015a37f408781e1005e02b402c812f28023df2097c03103c200bc056810f055a3cdc02d808b03c60d6477f412d80b2037c118832881bf078402c8037008a043c7178e271b9a13bc2d28f3b019e2614017888d2b2e382415b8d3880b3016406f80450d1e373206fc0df0609016602c8085006e0114087814b1c263c7478a8e45007204b40b0812f1e2105860f08813060a17542e984c112e2261c2d48207122904be04286cc825b00dc02c814b060a01147098e45024a04b4270812e8297021402281e10296058427784e90446389c7b080390d990586014830503c2033c0ff812d024a02b47a281611e5e10a40f692b71b3902b631880ac8297043c730810f060a01147178ecf009e07847ba84ef007204940968067010a17542eb814b1ed22da42818219187607cc64584d11911052e0f0810f1eea13bc01486312bbe130202cc1e106b201640008037021e07840a58f1d1e2a3bb42798eaf03263c643ef85928327175c2e98713057e30b460c853f1841053621481ed256e26ea0a5c02703c2057c1118631021e17541fc8931111a25b40f684cb02963cdc7b48eff1d9e14c46d98e830696158c7be414b83c218c41fc893713120c140ff8f3b1ec23d140078f2e80b3057c01b830503c20164111802f019e037e095806d1bb1033e0f08631008a043c7178e27015b269479d4059860a0114709812b1bc100de0c98237032600ec01b83050326052c72281e10baa016427e8f11099625c44a780df1d1e348478482fb2809016601b8305032617c40f0810f1e3a18b42e7880700b2021406e80d905c602bc0568f091d1e25cc690893d1362088202cc3050be2171c2e787f7100e00dc0c981e1021e3c7431685d90baa0164784869f029a025400d8449070224f44d880cf01ba0b8c110d6070d8d033e2eb85d3025a278c0678eaf0a6a013c64a414d860a17c42e78d1d0325016618281930be2095a01bc193060a052c0c980370076016201bc19305b20aec18285f103c2053401b8de9085210d47928f490cb218e41f18b7b03a21a4201bc2290bae174c69b81ff006e35b44a684f5127e374472a81ed0f41053616c8305057618442f8810f03c217547308f4d1bfa10a421a8f371efa11bc2368659123208841738085029a13f47b484cb12e2253c69082f11d410b9e08781e10baa317ca9f8f69099625c44a78d2111423a8216cc3050256562461282e703be371215dc3050be2174c6944229805200bc6e84193808a384c0c98e05008a043c717802f03c213d40ff8e1b060a17542f883371c2e08a471184cb07e225bc214893f1b9a0adc34795971c1108a62ea85d309fa15d46cd41ffad3634da0c9c045021e38bc18281e10baa064c71184e9098225bcb4b893f1c36065c6e681ed066e385a0cbc23503b24e9a0c9c5090325016605782fb2581011602281e1021e37e402c8df1032e38a440983391cb607fc728850d273907fe40983391cb6174c27981ff131226dcadf8e0b05de4e1a0cbc04503c2043c6fc80591be213f40cb82292ab2396a114c0591be213f405e83ef06922ab41ab8e1e832f01140f0810f1bf201646f884fd1ca2064e0a88b6280b3016472d85a519aa38a202cc02d006d01160f0804503ca00b401b82bb03c201140c981e5005a18b41fc893713123cec498888d032e003c1918f2f03da0adc6fa80591cf9065e016862d07f224dc4c48f3b059e174c0cb8f4483cb4cd416c419789fa17c46b1419389c20784022862d017a064c11481e5032e0d1c788874309da39141b884c91db2053c5b143718be212a42ea85d308d611a42be8d811aea38d46cc814c868f17641918f0924c2013c7574197845207940f080450c5a1764016803709ea0aec19181971c9a49840278e3c857701b475f42b78bb2175c646419783ca065c11a803f16d1065e2f884a909c205440cb803f030d07960f282ba84531dc40f041e589c2078427784e509e6079478892671ca9) (q (ReplayFast.packedGroup 6 0x169c4c2898d131249ac44688c3116624dc0f682b71b76377c1f986010bfe104c004800b28ba03140b7804f023e22e445a88b711964bb449189031d0a0c2c1a983a905aa0bb2022c08100b202cc18281e506d2396402280d91e5e01547b880b9111a062c4988dbb1ee9036618280070bf2016401b846700b64a54b1792b30e0e3a243a6853f093a1fdc3c14045816639640408059060a07941b480371bea01142aa8f61098625bc44b893f126e07b46dd8f2f016e3dd2022cdf5016639640408059060a079477b80d91ee210d44ec804508ba3cbc50e8e7c81b300dc32181e507de1f4c4be408183ca020427884eb1ec200dc0038555278102e601b82b7166239f2040c0b303ca39642718e550172392405680811cb9035e44682b7166238da05cc059001e0c12056c1e50c560da4016842704ce0fd2040c0370166079472c84e31caa1d4c2708b5880b302b4059830506d2079401b85d50ba601647a28e4d041e13c406f85a7131224dc25f8dbb1e923d3439788350589016605680b3060a0da40f2802d006e3c844a8898900b207fc06c80810fa61cbc41a8636810307941b482cf0c5602cc7b883791cb9016618280070bf60da40568f21127a24c405981e5006e138406b8e5909c6395402c8e5d0c5614740408dd1084e01447244059815a001c182803704c602e441a943900b2151c07d40d789c202b4003830503ca00dc2ea84f109d63d8406b8f7104c602e41e694390a8e3bcc5c840d7860a001c2fd80ad03ca00dc315851d174637d42138f2f00a314c4b17846f00a102e63a985f90c6a098c3e9934b0fee05e43f88533075502b609d80078baa174c0038d7480b302cc0f283691c9a39843178080800f01641828037025217642e98d5700b2001c1828037109a09041258843015a141c2bb8d630b9e060405c8f2b066a35fc0428a71164902e62e985d714ba35b2056c0b90bb2174c6ab85d71ada0164003830506d2317465680ad096502e62e98d290bb2355c2eb8d6d00da0164003830506d200dc001884f108615d42bd846908ce579467c87c71afe02b46be84b30cea38b404289c3168a2c92056c5d3006e000451e8c79079617b202cc0070ba62e4c059836900da3b0c1078e3c800f02cc2ea85d3000e01646ba4007806e02e441986ed006e02e431d8007060a16e420583150e62249437d810f015a073a05cc305006e01b405c81291d6502e606b85b90b76102c2e98d631a5202e4036812d060a00dc1318ec8817302cc18281e507de00dc73083ed09a6049c1318f37084e3df2059c0b9025e048c09080b3060a05340a594032602054c04980850669054e12d85d90ba6355c01b87531b82120a0a5c1210ba604bc6b1815f006e1d8c42482470482210c6c0814b006e02e43a9812f029a01b409085d30bb2355c0a89371024602cc0af80030482092c126941503f2054c42e8b2502b232b454f81bb1a51056601b81cb017105360978121029a08d42e741539c2a05dc5a1414d8172048c2bc81210ba617646ab8037025e02cc182882926020bd42388e35012502e60978123024202cc0af8305006e17642e9840b1aae358c0a680b9103e163412d812918ba120a05cc15f0166048409185d3025e358c0a685d91aae102c18280370b9e04a405c414d8ba600dc3b18849048e0904421961b0bde36040a5c2131725048e2ea85d31aea048601b851b02460c14090808f016600dc2f885472b1e586c0af80370ec6212412382411086175c6af84f7042635ca091c1210a8e1fd2090c0370a3604842ea8d270bae048c69241218166057c18280370bb2175c07d814b094604846a9414b860a057c07d80b3006e175c0a581211641052e182815f01f601b40018241049609340dd85d71536048e05980370243024c98085450f0d03ee03680030bb21754120824b049a355459184a303762a72059c14b025e02cc18280fb08ce3a1c090806d0946057c01b80030482092c12685d702460f343c385451a4a2c840dd8a9a8247052c09780b3060a03ec2338e870126048603680370ec6000c427884d1086175c2a385511a4a35bc6b886751dba38b207dc0b3025e17642eb80fb0126151c6a940fb806e04bc05983cd011e25dc58540b38bb2174c6ab840b01660c1401b85d50ba611a4235846701f604846d095e51a010486205815f006e1d8c42682410496210c2e98cf92bca4a8c2bf85810f8e38d41c18d7f2a062c9207dc30508d611a401b80fb1b4215fc2c0815f006e1d8c12088430ba61f1c71a8d7f13aa2c9207dc30508ce11a40a6840b02be00dc3b182411086174c06b80fb0896054c091853d0c6a21543ce8d7f13aa2c94042812082a7052c2e9806d025e102c18281e507de00dc12c8253034a176c0c48263133a34a20a6c0370a3600dc41a8305006e1ab431d8a630db5052e18285f1006e0c140a5846b0a3e15f471a8bb682970c14254813b8be20c12097c51b006d02ce01b8305025e00dc406923d0276143c0a5801501661e340a1414b9b421d540a7923d26e21d7c3d481ab029611a423588bf04ca17e40ea87d12749052e2548453082e1ac209dc5d90baa200c3fa8d5508ce5792097d23d0a3e25041198015143e04a4af28152825b0da40f2802d084e0d3a087c8330a261cb439387d31981036606c8e6081bf17542e98f451c9a56ec7a040d99eea) (ReplayFast.packedGroup 6 0x14c0568ac1024e044a056c1130f2a2e04036838f015a2e5433a89e719b6309c14c8a3b13b6271409d8b6f01ea0c74a5386e71e5a38b209dcb8102260e3c0568b950f2a19d461389d312364bb44fa8b4a815b044c1c7818d025e2e4c1ea806d000228ec6e4826d0b96231c19e92ed027621044358b9929ea0f2c5b78b5f01ce0c2405682cb059a079ca608b7e8277044c0008a3b1b92233445d838f031a04bc5c9806d0cfe19a4a7a8b6f01ce4fec10e848b171504be08985e310e637ac0978a3b00022e52089c13b1476044c0428ac08227054c5ca814d02262e5c1cd8b75031a0e0c5a589e9170104ee089814d02a62e5443a8b97093204ea089cb9702a62e540a58b97028e05340a98b950bc6055456081132896265c45d899511962d2c039841104921b120aac671172d054e0a9815505ca2b020aac1af02a62d2c0aa8001012201b41c88fdc82ab000451d807300a62b020a9cb9707362dd41cf8ac1031a000451d8b4b00e60e0c0a6827100da53b446388cd1196246c45d899517021254a82821d269e20fc0738b8b06da20845b7414d972e2e4c0a685511582000451d8b8100ea09b4036854b0a8a2e3c0c7815302aa2e2c0ac87df27c2075c4f580fe82b301b40008a3b0aa22b041368b8100ea15145c7818f02aa4fec5c5415589160ef20a9c001147601b424284a1077a2e2a0a6cb9717262e545a5855115820e442a58b8d02d601b45c0867900f20b2447b81be829728c40a3d3bf147504ee1c1839f07362b045ba8b4b00e647ca097c06d1726044c04f412782362e045ca8085147601b409393c1172609c404f412797022e540428a3b00da0e646248b7516961e5403b812713be23e416382990019049e33a8c2682370e4c5a540ed81123faa06dd1ab05823f9202bd52b00ad02369e080530411015e046808904fa0f7442a808526320efc02b94232236508430e828280af02240299319077e09f41ee887d0ce2021408d80ed2802049c5dc89f100ae036c48741278f4a290a046c08904fa0f7442b8195006a023208dc085037903b6a00940f0b16003206dc27d07ba21f442b88550e164f043b580850cea1b245298c2f01da54144ca897501b6150c60d907725b612d41ae83c909f2142a06dc675185e294c385876b2a0a265c45d899512f609c44a48c2301b610142178c13023e038c7c040ed810a19d49e08c2f0e1609f41ee887d0d9225243b592430806021433a8a5304e2281c3859505132a26444c9897b12ae4ba406d88090a86304c60d94a725b616745e5835d0f860efc0cf89990421036e611942b17b900f6214909e8073046c6524007852600f46ca887f00021f14a8a87370dee1bec00387e1040250fc0a581d10276436a003c03d052636543e28001000e317c154800d007221fc39b86fb0fae0b74308854b168e3632069c6b7065d001e1e48006807b1f7c0a38126800f00047898007052621fc10680d30fae1f7c574803d01b6152c8fa87370df21bf4154899d03fa00345fb40db8526034c054c0010fbe12aa01ec03d287e4dac06d854b015203b2069c001000e21fc069814d007a50fc28b80db0a9604bc3f0414d8002083478981d1190a21fc149873701a70004106915310fe1a2434589530e5621943e481d11002034c1fd800f04be4eca0a5c4a9012206440478cb0828f001c395855d12a61a2c14987c510fe21943e487fb00762ed4241825b04aa1c6c3ee81d0827b21fc000854505b9034e42d817b0cf9003e15385831359002e3f0822d0f3e3cc2003c00110fe001c93381c50016003c11282191b72217406981d113d6561c29c88e281a70a4c43f87df0e6d003e00380010849002e3cd80d30016317a003c007052621fc000854b0a82153c19a89eb0e6e254c159400785260004a1f8007003e0074ae1800f252a21fc00e80d306a2005c79f87c5079a1cdc48c868b0fbe54fc3fd81d102ba07342f34007827a50fc43f8001252a034c1a88007028e1a2434593650fbe54f448c81d10b3215842f3414790fe04f494a82930e6d04f6000813b8656317a069c85b0f3a034a097c8612af615742548cc280770d443fd8c38807300e401d8c9e825b03ec0b14115879a0a7206ac11501a904ae113817e82534cb48d74127a78212a2091c7d30c6a23b4169878482430ccc24c887300e60e5c087c82729bd03ee1e5875505d5037e10790a28007000caee40d9800604f206bc0030a59033e0018696818b000c26640b9800649ba05bc003102d02ce001824e815b000c44e40ab80062682041d0ab09e246ea040d17b21460ee47f291972a8e15ac0a34063a7d63a7202dc40f212501665d48155276d015e5ed8389186501565588d22808b1bf41bd912903a100de28095ae8063087c5064007800e003a001c003158600da007c12b001e00c476f8cb1011e020c254400f80b6321a005c063003a00e410c82251409001e05480ab1bfd000e18280070be2020402c830506d2079401b85d50ba60114001800b041e169c4c2898912da24dc0678dbb097e003c05b80571e65003e02c83051e6e003c7b4400b860a016405981e5006e1d8c7248a1d016e036471b8e611ba219ac72e86350fa64f9a001c36903ca01640598305006e02b40018e5d00ae39846dd80d71261000e1b481e5005a000c42788490bb217541238241049609342eb85d3041e))) (q (ReplayFast.packedGroup 6 0x3e0c47686952afa4dec4df870b0aee468450c91ad0d3e108c17192fc81171f4c1c682af197e0af434a40818056011402484e1006e007400b815109aa428c040957d293a462ca1a84f5235e2f443304045806e1df40224081806e1f4c04040458092138401584db006e01f49b7875b11da029443287df21ce011200ec6590a6254fc20d801d26de185c3ad88ed146e219201bc04909c200ac01b853109b602fc85180810aaa06048bd4037817e46ac015807d1fca02042aa8037058245ea040d0a3009246bc0458b56806f02fc03e8fe52356465c217802b0aaa190c04085252a6600da05fc02b007e10b49dd917b017e05ec01540bfa77646bc8d5807d0c5200fc015804909c23f948cb89a90a4a14a49b840498056012418c80da809301249e690a2809300ac03e8fe501be06bc0db917b00921f7c05f86590a62106c2ad86952736183205fc07d1fca037c0db917b009206bc0af802b266a02fc31c93391f0613f409c8a8a809301f48d593350091037e01580df0a021d4c32193350f121f4c06d40df805601f40458049235618e406f807d1fca009c8d7808b01f624c44468049235618e40158f83232e0d5c8b5810909b62c4c292854925924e4487e410980fa057c0458049235646bc01584fd031202fe3fe80be81f700ac03e918b009236748d58f830c72037e6d98b7b03a24e22045c319005701f404584e101be46bc28b8643009246ac3e9897d01be00ac8d740df8ec6022c270807d266a01248d5817f214601f402493cd235502fe8d490a301be0652045c0bf235e469c03e808b214600fc07d918b09d201249e591aa81f7022c93390a2811702fc045955902fd022e05f91af234e13b404540bfa34e02fc9dd8191214500ae99690a30c864ce40c7802a817f02fc851852101b61f4c59e878681b701f402491aa817f469c03e8fe5004e050404587d327c2552c3aa916b06a645ec56194d3031e064a045c07d23565564024407d986a01f4a9591ae80fb01f40c490a280fb076404440338066022c0ec801d006604aa024cfe5231619a403e90a3009245ac05f917b01b603ec9dd91ae81f727644998891126e26f421a8108817f00fc8c589d9127622ac21a866900520f9487e800d033e012c1b1807f296606bc1e08568809301f48518fe5009245ec09490a323162764b1c91ad0e8a00fc49b89bd126225b40ed842d10be469c8d4953b12be14943d68c14809301f48518fe50cd2036c8c589d908ba0a2c498926b086a00a41ef8eb906aa46bcb32963902f22b0c17191ad228a416c3b0892b0caa23ec60780bf021a041c128834103d2222c4848049016501f60af807d22d606941a9917a80fb057c8c58fe513b224ec455807d22f611746bb90fd232e27ac1ac91af0eaa03ec0b18541299901f68c5807d13b224c44b6888d086a19a401491af0376465c1dc804d2a8e260c0ad91a709961d0c0d58287051243f415191448357050422c896d08121bac04a843f08ae46820adc669259e056c1b190fd001a2e8203ec64300fa06aa0d2d0a323163f944ec893112da19a48408d0f034902de32580b68377276449d88ab126225b44758383005219a41ef833d25ee06ec87e800d234e0a1c0cf804b0a0a05042658d7b1136222c03f80e704da07ba0ddd2cf25ee0d8c6e190fc834b462c8d781a50a2606ae561818f032906968d78555234e18ac2b28741098a1494aec8555234e06940d783f71586063a0d2c7d72936155a0bdcab322d646bc1aa917a821300fc3db926906aa05ec8b581092351067e5d289d8832b00ac99a963f235e46a482d918b12ca24d44da89371312057c7608b3f235a56fc409809f228a16b42d783cd1b9e157c29184608057416c01587d70aaa469c0a095d92352139c5cf8193a352190c82d918b2c7e46b44e8892b013e24c48a283cd0c161e148d084792b19064627595592315063e0af80df2bb246a20bfd1a7235e06240a0817f1fca462c01783df030618e45bd93391f06465c82d89bb009a24c434082ef2289062e31c93e682ff30d48bd812302fd06261ac917a83030d4c8b5417f86b246ba0bdc813235a0bf4a3a417985de599206fc0df20b505bea7888ef14162b420b1d0a306b20d4c8d78bc922d500ee3ec87c90075058624b8d8282bb2194349415980d61a020aac25b1441054e27f81f90dad05369708abd15960f24002414b8ce20222099c3dd25c204ca0a3c06d2135001605886710112060c002413b828e490c09d8b64828f051c1e68594827701741e1813b27d6051e15384ff076e3cc209dc6b9146a0ed4183412f87364f8c0cd411b89ea464208bd1c30f6e46fa018c9190061044e0f482cd20c502b646488cd25d222ec08b409f8226046c0568001147604ec560826d013e2e3c5a58073165e100c0c787ad170204bc3f5867b17262e2c3048e8710d615642de8b988277014c0564127880a122c4a340ad82262d2c5ca809f171e02b451d8bc7024e2b02056c1130f5a2d2c56e8085158201b40568b808237046c089409f9702044c3d6806d013e28ec0008085172a2b0433a8b4b015b1a5403c80ec813f044c08d80ad16ea2e04089806d02762e4c4398271092a541404f81c1172a24a4560413b820a2e0409d8ac100ea04ec560806d012214fc5c6809302d63e8a09dc285015a2dd408983991b8a049a056c0ad1582) (q (ReplayFast.packedGroup 6 0xf2418680931f4502ee036801d100e4a7425993c10f0e1bc405d4075951601d403c8077145901d6526807515a5034e21a82b900fd02a660480a907360004a7a80910fbe152c2a287d701a6024c0808153148a0f2c9fd81770332121413c41998e72506c21b417797fa2fda0a9c54b0126034c0008177012205bc7c440a981520f24a0b40a982a630240548db682a7302413b887f29ea4f041e6839b0332526c22f8545090a0f040a98c090002024403681a31f7209e414d41a3981200040b741998002152c03690e3012205bc63b8fa281f7168407d4195a1863faa056c0730476059c056405783b2015a0c3c7df110e0f640c381690089061e37d92870642061c295847b16ce156c2bf82fe82fb05f402f41938dde08120c3c6572735053e0a78519167205c40c3419187ca004c631418fa94a537a0c4c76f1a59060602493be82ff40d483084f520ad046e8e0811b215105de14980070e7105c60ed817102ee0724139821b04ca02145a1806d011e36dc070417d98f6296c6308c3f0f7e31f20aac47d02a905ee014870282eb02242e14163952a1a520adc2e912c105560cc8af282a3293c5f94137a66a0742097c0c115421b0c552412b84f631f2093d0df0e22437207dc8451b7a09147bd899281eb1b6453240bd95ee022434a80bd009205ba05ec06d1fd502ee74c91c080c321bca82405f82522c9407d8b2b00be2c9c036813715c61b0c07a8a2b024e2bd40978061017a247c9f58b1c80c304bc09b8ae302522c9407d8b2b00be2c9c07a8a2b281a027c13b86c302a22c243f493d7047e4b6c58f84cf0b1e07e4095812715ea2df4370823902aa05f413280bb02ea068c0308afb063e39e205dc129164a04dc57180f51456017c59380fb1656054458492db163e1b0c3f493d70b1e503404f812715ea0554097823f017610ec22683d3163904be09b8ae302522c9407d8b2b00be2c9c07a8a2b281a027c361815116121fa49eb858f047e07e413b9363282a216c429885d0cfa04ba0a8c13715c604a459280fb1656017c59380f5145650340a84127826e2b8c0948b2501f62cac02f8b2701ea28aca06809f16fa056a07ac13702c6027c09380f50d1e0d9a093c163013e049c09b8ae301f62cac02f8b2715ea056e4f9815a82c703ec595805f164e04dc5718129164a049c13585a10d860bdc4238d92826f049c1e4809f02522c9407d82691655049e0948b2500be049c5934129961e4f04024813702522c7c02f8b2701f62cac43683c9013e0efca7c8365161104de07d8b2b02522c7c0b1809f0b462b8c02f8b270d860a1409b89c1139a1dc4231413780be2c9c568867901f62cac361886d00da1f3438e8485092e1bbc515813715e9058e02f8b2715a219e407d8b2b15c61b0c0948b1f10da01b43b8816313821f3438e8485092e1bbc515931b15e9058e07d8b2b00be2c9c4e6881b0fd2056e1e08b0882a30f0404f4129a78204a402f8b2700da2b440b786791d3203b2094c05f164e05442518b1d00da152c594848902510546022805f164e125c515814d911204d60248c92825314fc5904113813e024c089412789262c3a07dcad101f60f2c093839b0009049e1e58ae300be4f8c5938b290cee505c0c1813481f74f0443e805f00da324c5be80de80bf017c1e5818315c6221c568941701f6003202fcb2b0002049c592805f025202440b7814d0ee2152c58f414d80da3fba094c05f16560004594876d00da02440b78fee80bf049c59293c1024e2c943eb805f0f0d049e5958127040e09dc1e483c115c62c24094858f047e07e49f1812fa77a08e2095c60313ed04a63f48001145609c4a57876d165204a419f814c82530004515827110de17a44c88923198e1af43f4806d07520e9c12282cd05d2097457a84851d2d049e0008a2b04e22cac04f94e50f4e26444c9892325d2049c57183bf16120faca848357273d049e3d3899325d221bc0008a2b00da030410a8245111e2c3a02fcb0f15a22ca433d800102de0244a7a8af5050a28ac29f8b21024e2c7437d84a128aa1444094832d2afa017c3f68adb11ba1202094c06d2101044e1178146821327f482e4105809e397a07dc2e30761038625880e081e701b4254816900390386919801c81bf12cc00e40db83f6420205fc6fd0df21bec5788bf081174bb44918112810301b47ee407d93fe3ac2024c04905f60124347800107960a0437292cd0b0a128c444807d0c8627945e7878a80fb0124140868f0b0a1b942518001266a39ec96683cb00fa01b474c899d075e4bac513800d01c101f603680011d320a043478001259a4b2c0798bf3001a33bc154812f06de184c9848af713e10126997941703064c6499a82810002041409c8e7b259a1614251804900fa01b45758021237e3fb47708183277a51ec14883a503fa184c006826119c501f6024931905021614966813903064cd403693bd28f60a3c14883a503fa029c00b8617001a2fdc2de8c5080934c640c1933500920a0498c8585026203cc09c84a3083e184c148404980da2672022c06d003900de0d487a2805700fc216401d805600dc873802b0092138401b8081011646bc8c584f5214600fc024918b0056138401b8081011646bc27a90a3008a00742a486cc803b01248c5802b09c200dc040808b235e13bc8d484f5214601f47f28029003a) (ReplayFast.packedGroup 6 0x30209cd63f02710086b1f8020837b58fc30641bbac7e07aa038d63f2731003e32d800e802301c400841738d2a05ca0d6c06d14d506ae2788566827b58fc09e40fd81fa2d9201ecfa3007a42720d3c06d0199060686b81812151066610089b8831f58fc81c418185860072093c12721a5037e00381a6819b033406f4033819a00ca0bec0cd02f9038606680e0825f03340974103819a040a0bac0cd066905ce066817482df03345394167819a123a0a7c0cd26a5050e066816e82630334a7c4129819a27e206ec0cd01b904960668a48823f0334536411d819a2a1a08ac0cd154503ee06684ac81ef033455240e383320152060c87f09710246b1f832680af1a3c02b809080fb0bbc0a7405783c6015a03ac03f01ed01661ef93cf03e100061e580012c7e01f4091887915d238fc0298075079a299437c86f70ef2024c9c3864309720a5c3a9801516e20c0441b8059061902b698c93870c86569406d4001ac7e01f4091887915d2014c0008091144a0f3453286f90dee1de4049833b1f4501f6b1f817314ca1bec9cc92bf0c22367a03ac001022900e6b1f8386800f0114071806d000e128402994f527820e0c1cd803915122fd469a8b11026209b4039811f1172232ca0c897f1a6614fc6984039800e4f041cd838301c6014c036812902de34b4543826d269e22e4465941912fe315200cd47b2385001e02980390706221c9e380750072006403e800707222b82003c09f00ea006403e803901c6001c1c88a28800f01d400c807d01c6024401c806d008a030407d8b17030201cc0038f8c80fb038c5238b4917f203ec5d6401980720e0c022963f00322ffc390879f0286177c71f89af1b21006601c804500fa2c6c1c1963f0e42050c00c407d872200e203ac03900a60f241e583bf17c201d403e8391163501f61c88b1711aa2afa03ac391160d00e601c83c901c6060c0d5403980a600e41cd806d01c6024403a807d07962d447ee964d077e10f40a381670f022c6a03ec039008a038c03e8a59015a2d7a03ec39b000e01f45a8810f8e4a0a42056c03907360114003806d01c602b44408a24815b00e41cd80e30122020203ac09100da2fe454793a9162d00e66948039170e014c0718a3904e201b421e80ad157d00e6029805f00a600e4696807504d601b4056807307963c3a056d217132e22ec0c7407581c6049201cc0e300a6221cb1f803914522a4c90b89951326232c48b92e917ca2a140b3836b0ae60d8403a8a8d0ec61aca01cc053021e030401c805f00da01cc605921710e6265c45d811d04924d0c6884039818201b401c8c0b015a2c62087c06d01c629645708c6d144a21cc08741ab910e58fc16e41a9ac7e545206fca7301bd012602484b2834b033455a41a3a20a441c4099100833b46fc8e08813237100c64ce80312101007e17d80cd003e0372057c3592385007e0668ac305f608c49c392f1033a01b430b822b046e47740d1801f015e1d6402a85230a6a137c93c8853278d068e17d80cd1d79067608a80cda7c603320cdc7470e9602aa066c68f0199064e01680ba83032fe458b83971a91036604d862f01b203aa0a7c725052d05360278ee6823358fc9e0811882731bec23a4135ac7e3a5a020c041029d04c607380e9197504961e58a8481c7012402240d1805a19b2066c0490271022e22784510c2a3042042c37f2af10126140868f009204c40718c1d1cf622bc966813503020534242808500da017c0668c0b180e2ebc0688bc3242e0f0c1e6899117c6022c04f40cd826a053424283cb06bd012602480cc81a3021402f806d00023024603845b091a3002066c193019a04940d680d10302053404287da8327066c042819283371a3c0cd806d19da0674b1f93350002068485582fb15d5066e042839c826b067400682810d1e012409a885527c6307473d92cd03360df452b83a50c2618741df89810529067631c8281029a1a3c99c8584833305ac02f419380be059c04f40f781ee06720bbd25b11b24e7a05cc7b10f6a1edc05c41719772056e1ac83552131054e57586750255054638288b082973cd429741438e5609d209dc62d02b504860a58fa281ef05c40a140f5886630f2076c3cd292902ee32781dc80c305440008bea80ab300c691805500ee01e454c808500bd015605d8671180603b407b800100da02ec02a801d066a001c6b18a9904e2348c044805f1f1a018408f824901ea35a41c8954081eb00041e6827501ea0f5a030c001153222e445d88cb132e286c0308cf3076635a207bcd631a4601b46b28493003a12cc04282051602017a076c0bb180603b4044815281db154405dc0bb00a602ec0368c031ace348c0008a9900ee19ec0768183079204ea02ac00100a902ee05d81770176359407b8085024103de05d8d650326022407b8135080d04ee04f83cb056103de07b812198ae2a6205dc0bb00be0224090806d253a300c0a68a9900e61a547f540bb824201b494e8085011e02ec6b483cb27c60f5c34a905c824301b400e8c031aca4a740908085095e064c13e80bb07ba35a41cc83cb040604eca5341939806221c6b2929d033222240908085017621f46b441219ac6359c036805f024209bc7a5819315310666443888902ef35945f48d62817701b400e80bb1532300c338814b00be01cc25981538ce201b414292e1000a)))) (q (q (ReplayFast.packedGroup 6 0x49ac4de88910072460c160848703ba550c34291050c0a181c3258649233a019401b91c3009a45c403a8de30076138404a91490ee621b402881110ca2033c3f482d480a301d4270901103ee17d2026c037238600e41aa91828077004401f807c806f00648df8027232600e48c18487220a147449988910582550c8ce801109ba417c012801b03ba1814498926b2cca0b8c3b080d502f20044b3282e30c86137482f803f2292026c168935506060e8cabc8085101a119c01b4039802200e49dd91c28073009c00c91bf232614744998891126e26f449d88b3126225b4770801109ba417c012801b0eee44149de819105c645c43a2802b236a13a4aeb877305de217c8a491bb0b36554a00cc0010cd2004401d81bb2306174488282b5007200648ce40438a96033201dd2550021006e00d9193004f499c008401b8002019c00883ef086a3dbc8df8019824637548e181bb0ba218e401f818b2306351c1aa917100ea51842a783c48023003c00881bb237d004602193351dc2015c037866923260f7c00790ab1fda009c5d1893111d600441f0801922e20644882800d050e012c05d8dc30a0a001ca8883630606039c82f81b50076025c062888b0146452200cd0ab00220d5c8e14011a66a3b8402b806f232642ac5d18931111a010c1ef800f1fda009c008832500d62b0c0c8905f01aa45c4145813f11161a0404e9149234a55c400d40118ec64cd4770805700de464c8558ba3127622ac49888eb00860f7c00783831fda009c7668011220a0a1c02580bb02f6370c282800701a621c41b187950606039c82f81b1036a00ec3de8097111627748a480a3016500460078763266a3b8402b806f232642ac5d180431fda064456191710032417c06a828b027e0b8c00881ab2bb246ea008c93b116624c44468043266a464c1ef90ab00ae3fb4013806900221a044458b9b2292469450e801a8087010c9f1905e8087003c02b9335008606448b88ee100de464c8558ba3127622cc026809b22920d5c1778018809b42ac02b8fed004e031c17183570031010e99a8ee100ae01bc33491931fda441400692808077050409f803a801f4cd48559183001e015c037804c807745c496791b4801f000402b8fed2306003c16082b5237e1744882400fa156015c7f69183036e009c0219193007624c449d893312da22ac448959300fe46740258359220a470c3218123237e36cc4f591b50a4a13aca9d84c522e2181c007935a809b46fc09180ae8087010c3208384807700048c990ab005e4a648e18123237e3b8428e84bf07ea3fb4270808309d610c421391b5003a4674ab585f12c1601440ef84ba807300048df804d232610a40148ecd00ce048c8e1863118863be41fa826d1262223447581bb2306085c0d984dd20be04440838d2b0ba21c7c88289c9050e4b24150879701ad006e04e91a513c24672003c64f020e0434088802500960a1c76680671dc2464c03783df03ba271c5b08c4310e224c44758dc3053e0634a6289c31392247405988a3028a0262000cacf266a006c43f806d00021f7c09e80711d761bec00387351339006e01d81830076006c006803900da06f4ac3899d000d006e6cf848500e206a4b1f806d27c62ebc00d8c07037a02442b68bf3148230045e1808914c1006e60581251b3e121465288871322265ca98813925da22ec5e181ad180204140b383c117c5001e6cf848500362fcc003800d05b60174096403b8792027c000805300be01b4171838300364f8cb1f870b02864cd47f68fe31f1a3f7c953869f005a07d45098423091603a40854001959e04dc9e080f30036000402e401b959e022c09b801b0076119c09a92ea807702a400d80ff00761214003808b011a1e3c040403b8152006c07f93350cb6022c56786fb017e49b407c803b0d16036c046839481b701b47b940bf8116000201dc03b12f902a609c801a8117006c09c812301161ccc99a87df28e24f2c9e685e1002a11546c4806d143e15fc0e2408b80a6006c0de818681032b3c0a180808037006c05f86d1003602fc0999277092222c4ab98375110e1ac200dc08b1c42006c00a828d17e2114c30d87ff02ba1b4200dc133052a1854229801b2796014c0368151266a00340798d9f090a1c2c04880db0152037a0a8d40f0c2a198c2294133a4ee4cd456781d1017e04b431c93cd0cb622c449780f3110a09fc0a88162825b3aec44280f28233462421a8fe281df06645e4408981de0ba4044840300ae2672044c6f5260a4e4c184400f8f5a04b2000d3c1011201240ba80010da24cd40298a9103a2371412a83bf17761b4432d88870f3e1c145a8868b0d0e1d74638800e81134f04022848502de063c0b4400180da4f040668001023100e64438038800306240008133011204da099c053031100060c493c101e61bec44380010266014c129816106ee0d44198895a82c34a8c0b0418980da4f04066416196a2156a039c8710cee0e5c3d6870b00da01cc40e81c3119a233c4e289dd0f82212c08a820a8243125c0df411380da044c049812107410086010851d237d04560c4876f02c204520e2c99f00a907062a58054837f19d443881bf1396277ca5641bf917a234410e82491d0906e699a90808297053418084f514dd03064a280c10ef61dd43f787d703724f0407040c18eea1dec774814b2c7e) (q (ReplayFast.packedGroup 6 0x86006918121ee064c82a401f8e32012a00ac4652c7e013c003804300ba00540278ea500610056b1f82e31d96048c3218297002a4e1c021801f009e00843c28447265234f43a08035028e45d4758918122fa45fc1e382e105be018c8bc40358c86010c1718ecb00421e143a78751009e001c091805d015a0f6c1a8401fac7e00d41c1801e806b00dc01a8080806f0c0401b804f006a056c0804081809e057c1ac803880430b8ca3d93350041019e9e080188043008402782e3155e005a010c04f000e19c4010801100a90086046804f00ce020401084f500ae3f7a033c0670103013c01f808080cf023402780870d7a046c8ee8cf7029605fc5d5805f009e019c6e7816b213a0684850909907be271c34f828b0e8a24c449c88e5127a193c32695f1210a427c22c9586811b013c78d803f0071020627093812a72267a032c5bd01c5010e1718043006b0b8ca3d4005879a0f24002402d80ca00d2014c06d079a4f041e4963f000e00149e0808f00e9008e045963f000e00740468023266a4642011d63f000e00743178023005a025c9f180950052020204bc01d2c7e001c3888080805b58fc17182fb005a020204acfeb20ba03d4881402d800e18bc00e808b0e22065482e89fd0c4e15ba011d63f000e022c00e800d00464c5449d88b301221c440ca802905f641744cd82ef228d00a60c8963f003a48e40038711277a51ec0c083572381008e011802d0052154c14740918116020a046c7110105022e0dc8123279a022699a8030810b027c0b6805480c75634031400180020452041c0011a5502060008c0880ff0004095407d800205f203dc00118f501d600080bc80e30004493406f800205ca035c001016901a60008af680cb0004575405d80022b9a029c0010d29014600080fa809b0004667404b8e22001a024cfef10263fa2019c001008658fc024804f000e011c9e0800504f62bac019800115d609ec1c193e3009e361407b8153092e06fc02f808f02ae027c097905c8067013c3b6803928ae00cc9c38183075d0126036804318fe0004021963f000e011c9e08005025631ec3b6818302a64702002c0010736001422d40478002069a021c3cd277a03749c3806d00020334b1f80310072010c0fe85f100aa14fc2a5852306260f340539645029e3382021d63f002e00c4000801d000e34ac02b811d0e22042201ec2e901b1005e000803d2796005c02185d1014a2e241a6404380024f2c00b818314224f6a020d09d1f4640d402082ef212501060f88935136a24ec459893124d618b43b280d12bde554c065810d11b500f6a008669006200e45e081710ffa548c1ef8631030606ec57f8ce105c607c4498893b126a49ac45989b5007a3e8c84c90930caa0a2c3a2876501a257bcaa980cb13361ba40868176807b0d5c7ed8ea901b244f2018c039006200f401d8170807b00c4a0080390076010401e83591ee5010600085d10c72062c6ea8699047a4b3c4328cf70082007400081c102510106000846d01f500ee0008e988063000401c8057034242044ce8359216a58fc00384fb00622bfc37f803b006e06440208fdf2282464487c814d00960a2402188ad136256fc54085f101c2116419b8007019204640b282f28087193c47580471b8601ec8c640418dfe58fc1ef9299126224ec45980411fd626cc88191470096554c0b2868080834a6449883df000e10d47938fb91db60a2415286a10c9e1d9a01dc03903420d5c4f88bc1086a3f6a018c057034a4ce4309803080734cd401c802f00ae0eba017c02f006b58fc003402f80820cf401a9335232a00e48e0862b02024f8c8a586a10d7a4654017906114de00ec04d8e4b084603ac3f4820f2a1249049a04041806a452c1449335232a00e48e0862b020200bc078963f000e1a8402082e305f6418401d809b1c96108c1a180eb10da1c3402c820f016d010601a914b020258fc00386a1266a465401c91c10c5600bc9f1906114de00ec04d8e4b074603ac403820707a100ee8ca802f20c223ec0b684a4806b040401b80f106a604fc01a9184806f0bbc0874035859600d499a9195007247043158101005e0f7cb1f8c29000e3fbc0209107050e012c5d18b6101764a0462189310e1a1c3c136816b11d6222c0cf850501ca299c4838308806b4cd48ca8039238218ac080802f001a00d407893e32c7e0d4c09f9061000e46140f8893124d600dc7f7803b00830bbca3c80b1061e0c441b9403b800e41840f8893107be29bc8a5815901a100d601c800d23824cd48ca8191230a007cb1f82c120c2001c7f781f1006a569c498807d060649ac8844039830600e417e800680734cd431c94010072060c171933920c23fbc33491951da6040406c82ef229500e60009389169900de0c895a718520c0c607914b06ae44f2013c0010091008602b8fa2803718bc95289d08033000406640118002010a003c00700ae3fb2003c0112776006c8b880270f5a004401f80192386045c3a2918303b600ac8da814924ce464c010800709d224c49de9309122225b41d0849f06c6157c1a283a3169e0f2c1ed83d92642055200dc01100ea00dc8c181910082001e00c800d220a004426e905f237e006c8c98ee1000e4a0201bc0270032004428d8116804f004426e905f004a00fc00c91bf00363b3401391931dc2147449889371266) (ReplayFast.packedGroup 5 0x102013c2fb00ae3b1c177919120ba42a47f5803d228d005e00b84a880170c0c0054017a7d6005a012c0310035002e441800a80474f04023401b8046001400d402380da0184013401b80ea4f0200cc3cb11060efc1ee800d04a6095417780190636197c3808f550c8654a400980ef1d160aaa00cc8832262002c0618b50802f011c08f804d178601b40028cd10cee005c02f8cb9000a2f0c036807700a64f040068ab71fd5005e026811f072e048465c400fa66a005a004c147001e45fc82a913f28be131c09d400380da0064033802b265a499c26e80030012057c00d80052c7e001c0008d2f01061afc3868a3f00460c4c8de4023ac7e015c00380491dc20e0c409880b232a418476991b706c219ac48981a30156066c0c8864b00b20a2c078401b80ae00cc03380230bf6076c933803f133a00a40498ae5118214fc237841c8007015c01a848500663fac00491b91d8e00540af84dd24ce41748c88025006e0e0cb1f932d0056001c0ce91c12366267c4e8801b0d961d0c49889370d3a1a6c4b689bd12be21c400187230f26270ca9d891706b500de9dd8033006a499c8c080092372464426e905d090a47042778965126e24d44de89b52c72001c02a8009006646e4763801509c2140c28d91b3238227bc3a1895f1d361a7434d80b8806b00cc26e905d13fa022c08e4009806600642f88197004600d48c0808b2c7e001c00e851509ba556482e919113fa002201ac0190be20074b1f801f0121002626e905d00ae3fac00a862f0ade002405083911df100ce00c803b278100c603c805e804f009c00e4005850a22241ee839f0062050c2a5839f2c7e0e0c0368007000a038c0894031850a4b82000c0010be258fc43d80310a8e00042fd8037006a0f341e183cb0732014407e8594806300cc1e5806d006100ce1e68033012603040214037806e030401a803301da010e05380c10066000443d828500aa01b42a2810305ad00de0008051006e0f2c00a94a700f900de01a83cb02ae00540068bae806b21ec9684033879601b401980c10a9a00c2019c3cb006500c600a806e80030a140189069079a024c04f813110f617f403285b300aa015c01b8001006a01b404540018246040402a8545000100de83483cd0126027c098887b0bfa019402f85b300aa015c01b854500864cd421b4043810634b408e807317e500de02a809f266a10dc01acd271a4a0be41e18d0a806321ec2fe85b320d2015cb1f83cd0aa2151ca2b933500aa01b4018806b11da2f12018c055006200d404282431a5900d618b800180020112018c055013e50e4018816d086d00c602a8083010a349c69284b7024d))) (q (ReplayFast.packedGroup 3 0x440c210899d2a21005e00793bb0012014c00580571fd64cd4b1f8007004a009a008c3cb121a0614155400f805601b4004805305c6015c17782fd000e4cd4005919123823fac8a386a11fe6201c189400b80d2002600481230ce200243eb801900350026001806d0056020cb1f8007266a00cc013801f003a01c4b1f806d000e4cd4004803300564f8c013802f0106006c006866f03222f0467083df03e20bbc49880111a461da427a805a801300ac036802f2c7e001c3d682e3001e4cd402b93e305de00a457f87f922ea002401085f10016005a015c00300da0222008c06d002100a617d82e3266a00bc57f835906aa) (q (ReplayFast.packedGroup 2 0x1a00bc3830045004e444804680230a140234005800a011a000c001008d003600a800c80130024016400f801201fa006c00900f5002e63f800980da003c004805300ae4eeca948013002e002c008800c8017005c0d7800900a64cd4005919100ae3fac007952900264eec1e5890d030a1e1c15584e10a86) (ReplayFast.packedGroup 1 0x300020054005400380da008c0068017000a000402380110026000c003876d00722ec42fe848510621b9c53a8008800f0004b1f8005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38349 : (runProg 6 (evenMask 217) (s38349,get4 s38349 0) p38349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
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
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h88 h90 h94 h96 h100 h102 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3165 127),Z6839,(R u1 Z3 1)⟩,⟨(R u79 Z659 79),(R Z4201 u84 84),Z7753,(R u79 Z659 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2510 49),Z6027,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z166,(R u127 Z3296 127),Z7035,Z166⟩,⟨(R u96 (R u79 Z792 79) 96),Z4836,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2028,Z5391,Z2028,Z2028⟩,⟨Z2670,Z6284,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z346 79),Z3525,(R Z7316 u88 88),(R u79 Z346 79)⟩,⟨(R u94 Z1122 94),Z4986,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2165 108),Z5643,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z2847 127),Z6491,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z507,Z3733,(R Z7509 u88 88),Z507⟩,⟨(R Z1393 u95 95),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2339,(R (R Z5813 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3008,Z6707,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u94 Z3210 94),Z6868,(R (R u65 Z34 65) u81 81)⟩,⟨Z706,Z4733,Z7796,Z706⟩,⟨(R Z1815 u100 100),(R Z5300 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2537 113),Z6076,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3351,(R Z7087 u88 88),(R u1 Z207 1)⟩,⟨Z941,(R (R Z4873 u38 38) u102 102),Z941,Z941⟩,⟨Z2064,Z5414,Z2064,Z2064⟩,⟨(R u49 Z2707 49),Z6343,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z379,Z3579,Z7360,Z379⟩,⟨Z1183,(R (R Z5023 u38 38) u102 102),Z1183,Z1183⟩,⟨Z2182,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2182,Z2182⟩,⟨Z2883,Z6567,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z545 79),Z3767,(R Z7539 u88 88),(R u79 Z545 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5174,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2364,Z5846,Z2364,Z2364⟩,⟨(R u127 Z3056 127),Z6733,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3234 63),(R Z6918 u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z730 15),(R Z4769 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z5320,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z261,Z3417,Z7131,Z261⟩,⟨Z990,(R (R Z4912 u38 38) u102 102),Z990,Z990⟩,⟨Z2104,(R Z5469 u100 100),Z2104,Z2104⟩,⟨Z2764,(R Z6380 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z415 1),Z3645,(R Z7401 u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1241 26),(R Z5057 u84 84),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2271 108),(R Z5773 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2912,Z6607,Z2912,Z2912⟩⟩,⟨⟨(R Z590 u44 44),Z3827,(R Z7565 u88 88),(R Z590 u44 44)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5212 u84 84) u100 100),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2390,Z5918,Z2390,Z2390⟩,⟨(R Z3096 u44 44),Z6773,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3257 127),(R Z6958 u88 88),(R u65 Z128 65)⟩,⟨(R u79 Z753 79),Z4796,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,(R (R (R Z5373 u38 38) u100 100) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2634 113),Z6163,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3462,Z7162,(R Z299 u102 102)⟩,⟨(R Z1074 u81 81),(R Z4942 u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R Z2803 u102 102),Z6436,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z460,Z3689,Z7485,Z460⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),Z5081,(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨Z2300,(R (R Z5797 u38 38) u102 102),Z2300,Z2300⟩,⟨Z2961,Z6659,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z610 108),Z3866,Z7650,(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5248 u84 84) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5991,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3119,(R Z6797 u88 88),Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3183,Z6845,(R u1 Z8 1)⟩,⟨Z676,Z4297,Z7758,Z676⟩,⟨Z1783,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2516 49),Z6039,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R Z188 u84 84),(R u127 (R u96 Z3300 96) 127),Z7058,(R Z188 u84 84)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4860 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2036,Z5397,Z2036,Z2036⟩,⟨Z2678,Z6292,Z2678,Z2678⟩⟩,⟨⟨Z356,Z3542,Z7325,Z356⟩,⟨Z1153,(R (R Z4993 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2169,Z5652,Z2169,Z2169⟩,⟨Z2855,Z6539,Z2855,Z2855⟩⟩,⟨⟨(R Z511 u90 90),Z3746,(R Z7523 u88 88),(R Z511 u90 90)⟩,⟨(R u26 Z1398 26),(R Z5156 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2344,Z5818,Z2344,Z2344⟩,⟨(R Z3015 u90 90),Z6713,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3215,Z6878,(R u1 Z39 1)⟩,⟨Z710,(R Z4741 u100 100),Z7850,Z710⟩,⟨Z1822,(R Z5304 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2543 49),Z6088,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3357,(R Z7092 u88 88),(R u65 Z221 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4880,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5433 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2727 113),(R Z6349 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z390,Z3595,Z7369,Z390⟩,⟨Z1189,(R (R Z5027 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2204,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2204,Z2204⟩,⟨Z2888,Z6576,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z556 79),Z3793,(R Z7548 u88 88),(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R Z5195 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2371,Z5853,Z2371,Z2371⟩,⟨(R u127 Z3063 127),Z6738,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3239 63),Z6929,(R u1 Z90 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z5326,Z1897,Z1897⟩,⟨(R u49 Z2595 49),Z6135,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3433,Z7136,(R Z272 u38 38)⟩,⟨(R Z996 u18 18),(R Z4921 u84 84),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2109,(R (R Z5474 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2776 u38 38),(R Z6391 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3656,(R Z7409 u88 88),(R u1 Z426 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5063 u84 84) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2278 108),(R Z5784 u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u49 Z2927 49),Z6619,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3831,Z7595,(R u108 Z595 108)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5219 u84 84),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2397,Z5942,Z2397,Z2397⟩,⟨(R u108 Z3105 108),(R Z6779 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨Z146,Z3264,Z6975,Z146⟩,⟨(R u15 Z760 15),Z4801,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2006,(R Z5378 u100 100),Z2006,Z2006⟩,⟨Z2647,Z6236,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3467,Z7171,(R u15 Z309 15)⟩,⟨Z1086,Z4948,Z1086,Z1086⟩,⟨Z2144,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2144,Z2144⟩,⟨(R u63 Z2808 63),Z6447,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z472,Z3694,(R Z7491 u88 88),Z472⟩,⟨Z1363,Z5087,Z1363,Z1363⟩,⟨Z2304,(R (R Z5801 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u26 Z2975 26),Z6667,(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u15 Z621 15),Z3875,Z7672,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5252 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u44 44),Z5999,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6802 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3191,Z6849,(R u1 Z18 1)⟩,⟨(R Z692 u30 30),(R (R Z4593 u38 38) u102 102),Z7767,(R Z692 u30 30)⟩,⟨Z1789,(R Z5288 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3320,Z7067,(R (R Z192 u84 84) u100 100)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R Z4865 u100 100),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨Z2040,Z5401,Z2040,Z2040⟩,⟨(R (R Z2696 u84 84) u100 100),Z6312,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z366,Z3553,Z7333,Z366⟩,⟨Z1168,(R Z5013 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2173 108),(R Z5669 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2871,Z6547,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z524 15),Z3758,(R Z7528 u88 88),(R u15 Z524 15)⟩,⟨(R u26 Z1408 26),(R (R Z5160 u38 38) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2349,Z5828,Z2349,Z2349⟩,⟨(R u63 Z3019 63),Z6719,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u94 Z3219 94),Z6882,(R u65 Z62 65)⟩,⟨(R u94 Z714 94),Z4749,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1830,(R Z5309 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2549 49),Z6096,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3378,Z7106,(R u65 Z232 65)⟩,⟨Z976,Z4888,Z976,Z976⟩,⟨(R Z2081 u100 100),(R Z5444 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6364 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3632,Z7387,(R Z400 u88 88)⟩,⟨Z1198,Z5037,Z1198,Z1198⟩,⟨(R u108 Z2217 108),(R Z5761 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2899,Z6588,Z2899,Z2899⟩⟩,⟨⟨Z567,Z3810,(R Z7553 u88 88),Z567⟩,⟨(R u94 Z1480 94),(R Z5200 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2375,Z5869,Z2375,Z2375⟩,⟨Z3075,Z6745,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3247 63),Z6944,(R u1 Z103 1)⟩,⟨(R u79 Z742 79),(R Z4781 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5348,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2609 49),Z6143,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z284,Z3439,Z7151,Z284⟩,⟨Z1046,(R (R (R Z4928 u38 38) u84 84) u102 102),Z1046,Z1046⟩,⟨Z2121,(R (R Z5479 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2781,(R Z6396 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3666,Z7433,(R u65 Z441 65)⟩,⟨(R Z1287 u81 81),(R Z5067 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2287 108),(R (R Z5789 u38 38) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u113 Z2943 113),Z6627,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z602,Z3854,Z7616,Z602⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R Z5237 u84 84) u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨(R u108 Z3109 108),Z6784,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨Z152,(R u63 Z3269 63),Z6998,Z152⟩,⟨(R u15 Z767 15),Z4806,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2013,(R (R Z5382 u38 38) u102 102),Z2013,Z2013⟩,⟨Z2656,Z6255,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z328 79),Z3505,Z7304,(R u79 Z328 79)⟩,⟨(R u82 Z1108 82),Z4953,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2154,(R Z5614 u100 100),Z2154,Z2154⟩,⟨(R u63 Z2820 63),Z6459,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z486,Z3701,(R Z7499 u88 88),Z486⟩,⟨Z1370,Z5101,Z1370,Z1370⟩,⟨Z2318,(R (R Z5805 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u26 Z2984 26),Z6691,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z634 15),Z3881,Z7687,(R u15 Z634 15)⟩,⟨(R Z1733 u38 38),(R Z5257 u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u108 Z2491 108),Z6007,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3140 63),Z6808,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3201 u30 30),Z6860,(R u65 Z23 65)⟩,⟨Z702,(R (R Z4608 u38 38) u102 102),Z7792,Z702⟩,⟨Z1810,(R Z5295 u84 84),Z1810,Z1810⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3325,(R Z7082 u88 88),(R u1 Z199 1)⟩,⟨Z917,(R (R Z4869 u38 38) u102 102),Z917,Z917⟩,⟨Z2050,Z5408,Z2050,Z2050⟩,⟨Z2700,Z6328,Z2700,Z2700⟩⟩,⟨⟨Z375,Z3570,Z7341,Z375⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5019 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2177 108),(R (R Z5677 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2878,Z6559,Z2878,Z2878⟩⟩,⟨⟨Z536,Z3762,(R Z7533 u88 88),Z536⟩,⟨(R u96 Z1426 96),(R (R Z5164 u38 38) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2355,Z5841,Z2355,Z2355⟩,⟨(R u127 Z3045 127),Z6728,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 Z3223 94),Z6898,(R u65 Z66 65)⟩,⟨Z719,(R Z4758 u100 100),Z719,Z719⟩,⟨(R Z1843 u44 44),Z5314,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6108,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3394,Z7116,(R u65 Z239 65)⟩,⟨Z980,(R Z4904 u84 84),Z980,Z980⟩,⟨Z2086,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2086,Z2086⟩,⟨(R u113 Z2745 113),(R Z6373 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3639,Z7396,(R Z405 u88 88)⟩,⟨Z1205,Z5050,Z1205,Z1205⟩,⟨(R u108 Z2224 108),(R Z5769 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2908 u88 88),Z6596,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z586,Z3816,(R Z7561 u88 88),Z586⟩,⟨Z1490,(R Z5206 u84 84),Z1490,Z1490⟩,⟨Z2381,Z5878,Z2381,Z2381⟩,⟨(R Z3092 u44 44),(R Z6765 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3251 127),(R Z6950 u88 88),(R u65 Z117 65)⟩,⟨(R u79 Z747 79),(R Z4789 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R (R Z5354 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2623 113),Z6155,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3455,Z7157,(R Z295 u102 102)⟩,⟨Z1053,(R Z4935 u84 84),Z1053,Z1053⟩,⟨Z2131,Z5499,Z2131,Z2131⟩,⟨Z2794,Z6411,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z450 65),Z3683,Z7451,(R u65 Z450 65)⟩,⟨(R u26 Z1304 26),(R Z5072 u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5793 u38 38) u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u113 Z2953 113),Z6640,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z606 108),Z3861,Z7631,(R u108 Z606 108)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5243 u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u108 Z3114 108),Z6792,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨Z161,(R u127 Z3292 127),Z7007,Z161⟩,⟨(R u79 Z788 79),Z4811,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2022,(R (R Z5386 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2666,Z6268,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z340 79),Z3515,(R Z7310 u88 88),(R u79 Z340 79)⟩,⟨Z1112,(R Z4981 u100 100),Z1112,Z1112⟩,⟨(R Z2159 u44 44),(R (R Z5621 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z2837 127),Z6480,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z498,Z3716,(R Z7504 u88 88),Z498⟩,⟨(R Z1388 u95 95),Z5124,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2328,(R (R Z5809 u38 38) u102 102),Z2328,Z2328⟩,⟨Z2997,Z6699,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),Z3886,Z7740,(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),(R (R Z5273 u84 84) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u108 Z2497 108),Z6019,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3154 127),Z6819,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3166 127),Z6840,(R u1 Z4 1)⟩,⟨(R u79 Z660 79),(R Z4203 u84 84),Z7755,(R u79 Z660 79)⟩,⟨Z1765,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2511 49),Z6028,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z167,(R u127 (R u96 Z3297 96) 127),Z7036,Z167⟩,⟨(R u79 Z793 79),(R (R Z4840 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,Z5392,Z2029,Z2029⟩,⟨Z2671,Z6287,Z2671,Z2671⟩⟩,⟨⟨Z349,Z3528,(R Z7317 u88 88),Z349⟩,⟨Z1129,Z4988,Z1129,Z1129⟩,⟨(R u108 Z2166 108),Z5647,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z2849 127),Z6492,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z508 u90 90),Z3739,(R Z7510 u88 88),(R Z508 u90 90)⟩,⟨Z1394,(R Z5152 u100 100),Z1394,Z1394⟩,⟨Z2340,(R (R Z5814 u38 38) u102 102),Z2340,Z2340⟩,⟨Z3012,Z6708,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z6871,Z35⟩,⟨(R u94 Z707 94),(R Z4734 u84 84),Z7831,(R u94 Z707 94)⟩,⟨Z1817,(R Z5301 u84 84),Z1817,Z1817⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6079,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3352,(R Z7088 u88 88),(R u1 Z211 1)⟩,⟨Z960,(R (R Z4874 u38 38) u102 102),Z960,Z960⟩,⟨Z2065,Z5415,Z2065,Z2065⟩,⟨(R u49 Z2712 49),Z6344,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z380,Z3589,Z7361,Z380⟩,⟨Z1185,(R (R Z5024 u38 38) u102 102),Z1185,Z1185⟩,⟨Z2187,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2187,Z2187⟩,⟨Z2884,Z6568,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z550 79),Z3769,(R Z7543 u88 88),(R u79 Z550 79)⟩,⟨Z1447,Z5178,Z1447,Z1447⟩,⟨Z2367,Z5847,Z2367,Z2367⟩,⟨(R u127 Z3057 127),(R Z6734 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u63 Z3235 63),Z6920,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z731 15),(R Z4771 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z5323,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6124,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z268,Z3420,Z7133,Z268⟩,⟨(R Z992 u18 18),Z4916,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z2105,(R Z5470 u100 100),Z2105,Z2105⟩,⟨Z2768,(R Z6387 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z421 1),Z3651,(R Z7403 u88 88),(R u1 Z421 1)⟩,⟨(R u26 Z1242 26),(R Z5058 u84 84),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2272 108),(R Z5775 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3828,(R Z7566 u88 88),(R Z591 u44 44)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2393,Z5922,Z2393,Z2393⟩,⟨(R Z3097 u44 44),Z6776,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3258 127),Z6968,(R u65 Z129 65)⟩,⟨(R u79 Z755 79),Z4797,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,(R Z5374 u100 100),Z2002,Z2002⟩,⟨(R u113 Z2635 113),Z6164,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3463,Z7167,Z300⟩,⟨Z1076,(R (R Z4943 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2141,Z5507,Z2141,Z2141⟩,⟨(R Z2804 u102 102),Z6439,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u26 Z462 26),Z3690,Z7487,(R u26 Z462 26)⟩,⟨Z1341,Z5083,Z1341,Z1341⟩,⟨Z2301,(R (R Z5798 u38 38) u102 102),Z2301,Z2301⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z611 108),Z3868,Z7651,(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z5992,Z2454,Z2454⟩,⟨Z3124,(R Z6798 u88 88),Z3124,Z3124⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3185,Z6846,(R u1 Z9 1)⟩,⟨Z682,(R (R (R Z4553 u38 38) u100 100) u102 102),Z7764,Z682⟩,⟨Z1786,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2517 49),Z6040,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3317,Z7062,(R Z189 u100 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4861 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2037,Z5398,Z2037,Z2037⟩,⟨Z2684,(R Z6296 u88 88),Z2684,Z2684⟩⟩,⟨⟨Z359,Z3545,Z7328,Z359⟩,⟨Z1154,Z4994,Z1154,Z1154⟩,⟨Z2170,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2170,Z2170⟩,⟨Z2859,Z6540,Z2859,Z2859⟩⟩,⟨⟨Z512,Z3747,(R Z7524 u88 88),Z512⟩,⟨Z1402,(R (R Z5157 u38 38) u102 102),Z1402,Z1402⟩,⟨Z2345,Z5819,Z2345,Z2345⟩,⟨(R Z3016 u90 90),Z6715,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u94 Z3216 94),Z6879,(R u1 Z40 1)⟩,⟨(R u94 Z711 94),(R (R Z4742 u38 38) u102 102),Z7852,(R u94 Z711 94)⟩,⟨Z1824,(R Z5306 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2544 49),Z6091,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3359,(R Z7093 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4885,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5434 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R Z6352 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z392,Z3596,Z7374,Z392⟩,⟨Z1192,(R (R Z5028 u38 38) u102 102),Z1192,Z1192⟩,⟨(R Z2210 u44 44),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2891,Z6579,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z557 79),Z3794,(R Z7549 u88 88),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R Z5196 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2372 u38 38),Z5863,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3068,Z6739,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3241 63),Z6930,(R u1 Z91 1)⟩,⟨(R u15 Z737 15),(R Z4776 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R Z5342 u100 100),Z1911,Z1911⟩,⟨(R u49 Z2596 49),Z6136,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3434,Z7142,(R Z273 u38 38)⟩,⟨Z1023,(R Z4924 u84 84),Z1023,Z1023⟩,⟨Z2110,(R (R Z5475 u38 38) u102 102),Z2110,Z2110⟩,⟨(R Z2777 u38 38),(R Z6392 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3661,(R Z7410 u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5064 u38 38) u84 84) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 Z2280 108),(R Z5785 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u49 Z2929 49),Z6620,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z599,Z3832,Z7596,Z599⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5220 u84 84),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R Z2398 u102 102),Z5946,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3106,Z6780,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z147,(R u63 Z3265 63),Z6979,Z147⟩,⟨(R u15 Z762 15),(R Z4803 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2007,(R Z5379 u100 100),Z2007,Z2007⟩,⟨Z2652,(R Z6240 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u15 Z315 15),Z3498,Z7172,(R u15 Z315 15)⟩,⟨Z1092,Z4949,Z1092,Z1092⟩,⟨Z2145,(R Z5610 u100 100),Z2145,Z2145⟩,⟨(R u63 Z2811 63),Z6448,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u26 Z475 26),Z3696,(R Z7494 u88 88),(R u26 Z475 26)⟩,⟨Z1364,Z5090,Z1364,Z1364⟩,⟨Z2312,(R (R Z5802 u38 38) u102 102),Z2312,Z2312⟩,⟨Z2977,Z6668,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),Z3878,Z7677,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u44 44),Z6000,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6803 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3194,Z6853,(R u65 Z19 65)⟩,⟨(R Z694 u30 30),(R (R Z4597 u38 38) u102 102),Z7768,(R Z694 u30 30)⟩,⟨Z1791,(R Z5290 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2525 113),Z6063,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3321,(R Z7068 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z4866 u100 100),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z2047,Z5402,Z2047,Z2047⟩,⟨(R (R Z2697 u84 84) u100 100),Z6316,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z369,Z3563,Z7334,Z369⟩,⟨Z1171,(R Z5014 u100 100),Z1171,Z1171⟩,⟨(R u108 Z2174 108),(R Z5670 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2872,Z6548,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z525 15),Z3759,(R Z7529 u88 88),(R u15 Z525 15)⟩,⟨(R u26 Z1409 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2351,Z5831,Z2351,Z2351⟩,⟨(R u63 Z3024 63),Z6721,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3220,Z6883,(R u65 Z63 65)⟩,⟨Z715,(R Z4751 u84 84),Z715,Z715⟩,⟨Z1831,(R Z5310 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2568 113),Z6099,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3380,Z7108,(R u65 Z233 65)⟩,⟨Z977,Z4895,Z977,Z977⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5445 u38 38) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R Z6367 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z401,Z3633,Z7393,Z401⟩,⟨Z1201,Z5038,Z1201,Z1201⟩,⟨(R u108 Z2218 108),(R Z5762 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2902,Z6591,Z2902,Z2902⟩⟩,⟨⟨Z573,Z3811,(R Z7554 u88 88),Z573⟩,⟨(R u94 Z1481 94),(R Z5201 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨Z3082,Z6746,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3248 127),(R Z6946 u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z743 79),(R Z4782 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5350,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),Z6144,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z285,Z3451,Z7152,Z285⟩,⟨Z1048,(R Z4930 u84 84),Z1048,Z1048⟩,⟨Z2122,(R (R Z5480 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2783,(R Z6397 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),Z3668,Z7444,(R u65 Z446 65)⟩,⟨(R u26 Z1291 26),(R Z5069 u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5790 u38 38) u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z603,Z3858,Z7617,Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u108 Z3111 108),Z6785,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z3270 63),Z6999,Z158⟩,⟨(R u79 Z785 79),Z4808,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2015,(R (R Z5383 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2658,Z6256,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z331 79),Z3506,Z7306,(R u79 Z331 79)⟩,⟨(R u82 Z1109 82),Z4954,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2155,(R (R Z5618 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u63 Z2821 63),Z6460,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z489,Z3703,(R Z7500 u88 88),Z489⟩,⟨Z1375,(R Z5117 u100 100),Z1375,Z1375⟩,⟨Z2319,(R (R Z5806 u38 38) u102 102),Z2319,Z2319⟩,⟨Z2986,Z6692,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z645 79),Z3882,Z7734,(R u79 Z645 79)⟩,⟨(R Z1734 u38 38),(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2492 108),Z6008,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3151 127),Z6815,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3202 u30 30),Z6862,(R u65 Z24 65)⟩,⟨(R u94 Z703 94),(R (R Z4609 u38 38) u102 102),Z7793,(R u94 Z703 94)⟩,⟨(R Z1812 u100 100),(R Z5296 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3326,(R Z7083 u88 88),(R u1 Z200 1)⟩,⟨Z922,(R (R Z4870 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2051 u38 38),Z5411,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2701 49),Z6336,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z376,Z3572,Z7356,Z376⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5020 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2178 108),(R (R Z5678 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2880,Z6560,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z539 79),Z3763,(R Z7536 u88 88),(R u79 Z539 79)⟩,⟨(R u96 Z1427 96),Z5166,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2358,Z5843,Z2358,Z2358⟩,⟨(R u127 Z3049 127),Z6729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3224,Z6899,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z727 15),(R (R Z4759 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5315,Z1871,Z1871⟩,⟨(R u113 Z2572 113),Z6112,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z244,Z3395,Z7117,Z244⟩,⟨Z987,Z4905,Z987,Z987⟩,⟨Z2089,(R Z5465 u100 100),Z2089,Z2089⟩,⟨Z2750,(R Z6375 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z406,Z3641,Z7397,Z406⟩,⟨(R Z1207 u32 32),Z5052,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2229,(R Z5770 u100 100),Z2229,Z2229⟩,⟨(R Z2909 u88 88),Z6599,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z587 u44 44),Z3817,(R Z7562 u88 88),(R Z587 u44 44)⟩,⟨Z1491,(R Z5207 u84 84),Z1491,Z1491⟩,⟨Z2384,Z5882,Z2384,Z2384⟩,⟨Z3093,Z6766,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3253 127),(R Z6952 u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z748 79),(R (R Z4790 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,Z5359,Z1978,Z1978⟩,⟨(R u113 Z2624 113),Z6156,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3456,Z7159,(R Z296 u102 102)⟩,⟨Z1057,(R Z4936 u84 84),Z1057,Z1057⟩,⟨Z2133,Z5503,Z2133,Z2133⟩,⟨(R Z2800 u102 102),Z6412,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3684,Z7458,(R u65 Z452 65)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),Z5073,(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R u26 (R Z1309 u18 18) 26) u30 30)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5794 u38 38) u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u113 Z2955 113),Z6644,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z607 108),Z3862,Z7632,(R u108 Z607 108)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5244 u84 84),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5976 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3115,(R Z6793 u88 88),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z163,(R u127 Z3293 127),Z7008,Z163⟩,⟨(R u79 Z789 79),Z4812,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2024,(R (R Z5387 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2667,Z6272,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z341 79),Z3517,(R Z7311 u88 88),(R u79 Z341 79)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z4982 u38 38) u102 102),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R Z2162 u44 44),(R (R Z5622 u38 38) u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z2840 127),Z6483,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z500,Z3719,(R Z7505 u88 88),Z500⟩,⟨(R Z1389 u95 95),Z5125,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2329,(R (R Z5810 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),Z4037,Z7746,(R u79 Z656 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5274 u84 84) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u108 Z2498 108),Z6020,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3162 127),Z6822,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3175,Z6841,(R u1 Z5 1)⟩,⟨Z669,(R Z4225 u84 84),Z7756,Z669⟩,⟨Z1770,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2514 49),Z6031,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z172,(R u127 Z3298 127),(R Z7054 u88 88),Z172⟩,⟨(R u96 (R u79 Z794 79) 96),Z4842,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2030,Z5393,Z2030,Z2030⟩,⟨Z2672,Z6288,Z2672,Z2672⟩⟩,⟨⟨Z353,Z3536,(R Z7318 u88 88),Z353⟩,⟨Z1130,Z4989,Z1130,Z1130⟩,⟨Z2167,Z5648,Z2167,Z2167⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z509 u90 90),Z3742,(R Z7511 u88 88),(R Z509 u90 90)⟩,⟨(R u26 Z1396 26),(R Z5154 u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2342,(R (R Z5815 u38 38) u102 102),Z2342,Z2342⟩,⟨(R Z3013 u90 90),Z6711,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u94 Z3212 94),Z6872,(R u1 Z36 1)⟩,⟨Z708,Z4735,Z7839,Z708⟩,⟨Z1819,(R Z5302 u84 84),Z1819,Z1819⟩,⟨Z2541,Z6080,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z212 1),Z3353,(R Z7089 u88 88),(R u1 Z212 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4875 u38 38) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2066,Z5416,Z2066,Z2066⟩,⟨(R u49 Z2717 49),Z6347,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z383,Z3591,Z7367,Z383⟩,⟨Z1186,(R (R Z5025 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2189,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2189,Z2189⟩,⟨Z2885,Z6571,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z551 79),Z3773,(R Z7544 u88 88),(R u79 Z551 79)⟩,⟨(R Z1468 u30 30),Z5190,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2369 u38 38),Z5848,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3237 63),Z6922,Z88⟩,⟨(R u15 Z732 15),(R Z4772 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),Z5324,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6131,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3424,Z7134,(R Z269 u38 38)⟩,⟨(R Z994 u18 18),Z4917,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2107,(R Z5472 u100 100),Z2107,Z2107⟩,⟨(R Z2774 u38 38),(R Z6388 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z423 1),Z3652,(R Z7404 u88 88),(R u1 Z423 1)⟩,⟨Z1261,(R Z5060 u84 84),Z1261,Z1261⟩,⟨(R u108 Z2274 108),(R Z5779 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u49 Z2921 49),Z6615,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z593,Z3829,Z7575,Z593⟩,⟨(R u94 Z1534 94),(R Z5214 u84 84),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2395 u102 102),Z5930,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3099,Z6777,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3260 127),Z6970,(R u65 Z130 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4798,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2003,(R Z5375 u100 100),Z2003,Z2003⟩,⟨(R u113 Z2636 113),Z6167,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3464,Z7169,(R u15 Z302 15)⟩,⟨Z1079,Z4945,Z1079,Z1079⟩,⟨Z2142,Z5592,Z2142,Z2142⟩,⟨(R Z2805 u102 102),Z6440,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u26 Z465 26),Z3691,Z7488,(R u26 Z465 26)⟩,⟨Z1356,Z5085,Z1356,Z1356⟩,⟨Z2302,(R (R Z5799 u38 38) u102 102),Z2302,Z2302⟩,⟨Z2966,Z6663,Z2966,Z2966⟩⟩,⟨⟨Z612,Z3873,Z7670,Z612⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5250 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2469,Z5995,Z2469,Z2469⟩,⟨(R u63 Z3125 63),(R Z6799 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3188,Z6847,(R u1 Z12 1)⟩,⟨Z686,(R Z4573 u100 100),Z7765,Z686⟩,⟨Z1787,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1787,Z1787⟩,⟨(R u49 Z2518 49),(R Z6047 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3318,Z7065,(R (R Z190 u84 84) u100 100)⟩,⟨(R u82 Z909 82),(R Z4863 u100 100),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z2038,Z5399,Z2038,Z2038⟩,⟨(R Z2694 u100 100),Z6304,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z364,Z3546,Z7329,Z364⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z2171,(R Z5665 u100 100),Z2171,Z2171⟩,⟨Z2860,Z6543,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z518 15),Z3749,(R Z7525 u88 88),(R u15 Z518 15)⟩,⟨Z1403,(R (R Z5158 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2347,Z5823,Z2347,Z2347⟩,⟨(R Z3017 u90 90),(R Z6717 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3217,Z6880,(R u1 Z42 1)⟩,⟨Z712,Z4744,Z712,Z712⟩,⟨Z1825,(R Z5307 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2546 49),Z6092,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3372,(R Z7094 u88 88),(R u65 Z226 65)⟩,⟨(R Z969 u81 81),Z4886,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5439,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),(R Z6356 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z394,Z3613,Z7380,Z394⟩,⟨Z1194,Z5029,Z1194,Z1194⟩,⟨(R Z2212 u44 44),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2896,Z6580,Z2896,Z2896⟩⟩,⟨⟨Z562,Z3799,(R Z7550 u88 88),Z562⟩,⟨(R u94 Z1478 94),(R (R Z5198 u84 84) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2373 u38 38),Z5864,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3071,Z6741,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3242 63),Z6931,(R u1 Z92 1)⟩,⟨(R u15 Z739 15),(R Z4777 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,(R (R Z5343 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2597 49),Z6139,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z275,Z3436,Z7143,Z275⟩,⟨Z1025,(R Z4925 u84 84),Z1025,Z1025⟩,⟨Z2113,(R (R Z5477 u38 38) u102 102),Z2113,Z2113⟩,⟨(R Z2778 u38 38),(R Z6393 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3663,Z7421,(R u65 Z437 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5065 u84 84),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2281 108),(R Z5787 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u49 Z2932 49),Z6623,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z600 108),Z3847,Z7603,(R u108 Z600 108)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5221 u84 84),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R Z2399 u102 102),Z5955,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u108 Z3107 108),Z6781,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z149,(R u63 Z3266 63),Z6981,Z149⟩,⟨(R u15 Z763 15),(R (R Z4804 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2009,(R Z5380 u100 100),Z2009,Z2009⟩,⟨Z2653,Z6244,Z2653,Z2653⟩⟩,⟨⟨(R u15 Z318 15),Z3500,(R Z7293 u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1098 u18 18) u30 30),Z4950,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2146,(R Z5612 u100 100),Z2146,Z2146⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u26 Z478 26),Z3697,(R Z7497 u88 88),(R u26 Z478 26)⟩,⟨Z1366,(R Z5092 u100 100),Z1366,Z1366⟩,⟨Z2313,(R (R Z5803 u38 38) u102 102),Z2313,Z2313⟩,⟨(R u26 Z2978 26),Z6671,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z630 15),Z3879,Z7685,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,Z6003,Z2478,Z2478⟩,⟨(R u63 Z3138 63),(R Z6804 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3199 u30 30),Z6854,(R u65 Z20 65)⟩,⟨(R Z695 u30 30),(R (R Z4601 u38 38) u102 102),Z7779,(R Z695 u30 30)⟩,⟨Z1808,(R Z5291 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z194,Z3323,Z7080,Z194⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z4867 u100 100),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z2048,Z5404,Z2048,Z2048⟩,⟨(R (R Z2698 u84 84) u100 100),Z6320,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z372,Z3564,Z7336,Z372⟩,⟨Z1174,(R Z5016 u100 100),Z1174,Z1174⟩,⟨(R u108 Z2175 108),(R (R Z5673 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2875,Z6555,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z529 15),Z3760,(R Z7530 u88 88),(R u15 Z529 15)⟩,⟨(R u26 Z1410 26),(R (R Z5162 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2352,Z5833,Z2352,Z2352⟩,⟨(R u63 Z3025 63),Z6722,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u94 Z3221 94),(R Z6887 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u94 Z716 94),Z4752,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1834,(R Z5311 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2569 113),Z6100,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3392,Z7112,(R u65 Z237 65)⟩,⟨Z978,Z4901,Z978,Z978⟩,⟨Z2083,Z5450,Z2083,Z2083⟩,⟨(R u113 Z2743 113),(R Z6368 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3635,Z7394,(R Z403 u88 88)⟩,⟨(R Z1203 u32 32),Z5041,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2219 108),(R Z5766 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2906,Z6592,Z2906,Z2906⟩⟩,⟨⟨Z576,Z3813,(R Z7555 u88 88),Z576⟩,⟨(R u94 Z1482 94),(R Z5204 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2378,Z5872,Z2378,Z2378⟩,⟨Z3084,Z6747,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3249 127),(R Z6947 u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z744 79),(R Z4783 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5351,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2621 113),Z6147,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z287,Z3452,Z7155,Z287⟩,⟨Z1049,(R Z4933 u84 84),Z1049,Z1049⟩,⟨Z2125,Z5484,Z2125,Z2125⟩,⟨Z2790,(R Z6399 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3670,Z7445,(R u65 Z447 65)⟩,⟨(R u26 Z1292 26),(R Z5070 u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5791 u38 38) u102 102),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u113 Z2947 113),Z6631,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z604 108),Z3859,Z7628,(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5239 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5968,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3112,Z6790,Z3112,Z3112⟩⟩⟩,⟨⟨⟨Z159,(R u63 Z3272 63),Z7000,Z159⟩,⟨(R u79 Z786 79),Z4809,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R (R Z5384 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2664,Z6260,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z334 79),Z3510,(R Z7307 u88 88),(R u79 Z334 79)⟩,⟨(R u94 Z1110 94),(R (R Z4957 u38 38) u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2156,(R (R Z5619 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u63 Z2826 63),Z6472,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z492,Z3710,(R Z7502 u88 88),Z492⟩,⟨Z1376,(R (R Z5118 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2326,(R (R Z5807 u38 38) u102 102),Z2326,Z2326⟩,⟨Z2992,Z6695,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),Z3883,Z7738,(R u79 Z646 79)⟩,⟨(R Z1735 u38 38),(R (R Z5269 u84 84) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2493 108),Z6015,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3152 127),Z6816,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3203 u30 30),Z6866,(R u65 Z25 65)⟩,⟨Z704,(R (R Z4617 u38 38) u102 102),Z7794,Z704⟩,⟨(R Z1813 u100 100),(R Z5297 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3327,(R Z7085 u88 88),(R u1 Z201 1)⟩,⟨Z924,(R (R Z4871 u38 38) u102 102),Z924,Z924⟩,⟨(R Z2052 u38 38),Z5412,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2705 49),Z6339,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z377,Z3575,Z7358,Z377⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5021 u38 38) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2180,Z5702,Z2180,Z2180⟩,⟨Z2881,Z6563,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z543 79),Z3764,(R Z7537 u88 88),(R u79 Z543 79)⟩,⟨Z1430,Z5167,Z1430,Z1430⟩,⟨Z2360,Z5844,Z2360,Z2360⟩,⟨(R u127 Z3050 127),Z6730,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3232 63),Z6900,(R u65 Z68 65)⟩,⟨(R u15 Z728 15),Z4765,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,(R Z5317 u100 100),Z1885,Z1885⟩,⟨(R u113 Z2573 113),(R Z6115 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z247,Z3399,Z7128,Z247⟩,⟨Z988,Z4908,Z988,Z988⟩,⟨Z2095,(R Z5466 u100 100),Z2095,Z2095⟩,⟨Z2753,(R Z6376 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3642,(R Z7398 u88 88),(R u1 Z408 1)⟩,⟨Z1235,Z5053,Z1235,Z1235⟩,⟨Z2241,(R Z5771 u100 100),Z2241,Z2241⟩,⟨(R Z2910 u88 88),Z6600,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z588 u44 44),Z3823,(R Z7563 u88 88),(R Z588 u44 44)⟩,⟨(R Z1499 u95 95),(R Z5209 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2386,Z5890,Z2386,Z2386⟩,⟨(R Z3094 u44 44),Z6767,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3254 127),(R Z6956 u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z750 79),Z4791,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,Z5361,Z1989,Z1989⟩,⟨(R u113 Z2632 113),Z6159,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3458,Z7160,(R Z297 u102 102)⟩,⟨(R Z1071 u81 81),Z4937,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2134,Z5504,Z2134,Z2134⟩,⟨Z2801,Z6416,Z2801,Z2801⟩⟩,⟨⟨Z455,Z3686,Z7460,Z455⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),Z5075,(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z5795 u38 38) u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u113 Z2956 113),Z6647,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z608,Z3863,Z7646,Z608⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5245 u84 84),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5980,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u108 Z3116 108),(R Z6794 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨Z164,(R u127 (R u96 Z3294 96) 127),Z7020,Z164⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4829 u38 38) u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2025,(R (R Z5388 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2668,Z6279,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z343 79),Z3519,(R Z7313 u88 88),(R u79 Z343 79)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z4983,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u108 Z2163 108),(R (R Z5624 u38 38) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z2841 127),Z6484,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z503,Z3722,(R Z7506 u88 88),Z503⟩,⟨(R Z1390 u95 95),(R Z5128 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,(R (R Z5811 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3003,Z6703,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z657 79),Z4039,Z7751,(R u79 Z657 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5275 u84 84) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2504,Z6023,Z2504,Z2504⟩,⟨(R u127 Z3163 127),Z6826,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3177,Z6842,(R u1 Z7 1)⟩,⟨Z671,(R Z4247 u84 84),Z7757,Z671⟩,⟨Z1771,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1771,Z1771⟩,⟨(R u49 Z2515 49),Z6032,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z178,(R u127 (R u96 Z3299 96) 127),Z7055,Z178⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2035,Z5395,Z2035,Z2035⟩,⟨Z2673,Z6291,Z2673,Z2673⟩⟩,⟨⟨Z354,Z3539,(R Z7319 u88 88),Z354⟩,⟨Z1142,(R Z4992 u100 100),Z1142,Z1142⟩,⟨Z2168,Z5650,Z2168,Z2168⟩,⟨(R u127 Z2852 127),Z6536,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3745,(R Z7522 u88 88),(R Z510 u90 90)⟩,⟨(R u26 Z1397 26),(R Z5155 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2343,(R (R Z5816 u38 38) u102 102),Z2343,Z2343⟩,⟨(R Z3014 u90 90),Z6712,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u94 Z3213 94),Z6873,(R u1 Z37 1)⟩,⟨(R u94 Z709 94),Z4738,Z7841,(R u94 Z709 94)⟩,⟨Z1821,(R Z5303 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z6087,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3355,(R Z7091 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z4876,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2076,Z5417,Z2076,Z2076⟩,⟨(R u49 Z2719 49),Z6348,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z386,Z3593,Z7368,Z386⟩,⟨Z1188,(R (R Z5026 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2203,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2203,Z2203⟩,⟨Z2886,Z6572,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z555 79),Z3774,(R Z7546 u88 88),(R u79 Z555 79)⟩,⟨(R Z1469 u30 30),(R Z5193 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2370 u38 38),Z5850,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3062 127),Z6736,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3238 63),Z6924,(R u1 Z89 1)⟩,⟨(R u15 Z734 15),(R (R Z4774 u84 84) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z5325,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2594,Z6132,Z2594,Z2594⟩⟩,⟨⟨(R Z270 u38 38),Z3432,Z7135,(R Z270 u38 38)⟩,⟨Z995,Z4920,Z995,Z995⟩,⟨Z2108,(R (R Z5473 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2775,(R Z6389 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z424 1),Z3654,(R Z7408 u88 88),(R u1 Z424 1)⟩,⟨Z1273,(R Z5061 u84 84),Z1273,Z1273⟩,⟨(R u108 Z2275 108),(R Z5781 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u49 Z2926 49),Z6616,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z594,Z3830,Z7577,Z594⟩,⟨(R u94 Z1535 94),(R Z5218 u84 84),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2396 u102 102),Z5938,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u108 Z3100 108),Z6778,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨Z141,(R u127 (R Z3263 u95 95) 127),Z6972,Z141⟩,⟨(R u15 Z759 15),Z4800,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,(R Z5377 u100 100),Z2004,Z2004⟩,⟨Z2645,Z6168,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3465,Z7170,(R u15 Z308 15)⟩,⟨Z1080,Z4947,Z1080,Z1080⟩,⟨Z2143,Z5596,Z2143,Z2143⟩,⟨Z2806,Z6444,Z2806,Z2806⟩⟩,⟨⟨(R u26 Z471 26),Z3692,(R Z7489 u88 88),(R u26 Z471 26)⟩,⟨Z1362,Z5086,Z1362,Z1362⟩,⟨Z2303,(R (R Z5800 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u26 Z2972 26),Z6664,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z618,Z3874,Z7671,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5251 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u44 44),Z5996,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6800 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3189,Z6848,(R u1 Z15 1)⟩,⟨Z689,(R Z4581 u100 100),Z7766,Z689⟩,⟨Z1788,(R Z5285 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2519 49),(R Z6048 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3319,Z7066,(R (R Z191 u84 84) u100 100)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R Z4864 u100 100),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨Z2039,Z5400,Z2039,Z2039⟩,⟨(R Z2695 u84 84),Z6311,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z365,Z3547,Z7331,Z365⟩,⟨Z1167,(R (R (R Z5012 u38 38) u100 100) u102 102),Z1167,Z1167⟩,⟨Z2172,(R Z5668 u100 100),Z2172,Z2172⟩,⟨Z2870,Z6544,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z519 15),Z3756,(R Z7527 u88 88),(R u15 Z519 15)⟩,⟨Z1404,(R (R Z5159 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2348,Z5824,Z2348,Z2348⟩,⟨Z3018,Z6718,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u94 Z3218 94),Z6881,(R u1 Z44 1)⟩,⟨(R u94 Z713 94),Z4748,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1828,(R Z5308 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2547 49),Z6095,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3375,Z7100,(R u65 Z227 65)⟩,⟨Z975,Z4887,Z975,Z975⟩,⟨(R Z2080 u102 102),Z5442,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6363 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z397,Z3620,Z7385,Z397⟩,⟨Z1195,Z5031,Z1195,Z1195⟩,⟨(R Z2214 u44 44),(R (R (R Z5760 u38 38) u100 100) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2897,Z6587,Z2897,Z2897⟩⟩,⟨⟨Z565,Z3800,(R Z7551 u88 88),Z565⟩,⟨(R u94 Z1479 94),(R (R (R Z5199 u38 38) u84 84) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2374 u38 38),Z5866,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3073,Z6742,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3244 63),Z6933,(R u1 Z102 1)⟩,⟨(R u15 Z741 15),(R Z4780 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5345,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),Z6140,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z276,Z3437,Z7144,Z276⟩,⟨Z1038,(R (R Z4927 u84 84) u100 100),Z1038,Z1038⟩,⟨Z2115,(R (R Z5478 u38 38) u102 102),Z2115,Z2115⟩,⟨(R Z2779 u38 38),(R Z6395 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,Z7422,(R u65 Z440 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5066 u84 84),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 Z2284 108),(R Z5788 u100 100),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u113 Z2940 113),Z6624,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z601 108),Z3848,Z7604,(R u108 Z601 108)⟩,⟨(R u94 Z1546 94),(R Z5235 u84 84),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2400 u102 102),Z5956,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3108,Z6783,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z150,(R u63 Z3267 63),Z6992,Z150⟩,⟨(R u15 Z765 15),Z4805,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2010,(R Z5381 u100 100),Z2010,Z2010⟩,⟨Z2654,Z6248,Z2654,Z2654⟩⟩,⟨⟨(R u15 Z320 15),Z3501,Z7295,(R u15 Z320 15)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z4951,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z2153,(R Z5613 u100 100),Z2153,Z2153⟩,⟨(R u63 Z2815 63),Z6456,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z481,Z3699,(R Z7498 u88 88),Z481⟩,⟨Z1369,(R (R Z5093 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2314,(R (R Z5804 u38 38) u102 102),Z2314,Z2314⟩,⟨(R u26 Z2981 26),Z6672,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z633 15),Z3880,Z7686,(R u15 Z633 15)⟩,⟨Z1712,(R Z5256 u84 84),Z1712,Z1712⟩,⟨(R Z2479 u44 44),Z6004,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3139 63),(R Z6805 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3200 u30 30),Z6855,(R u65 Z21 65)⟩,⟨(R Z697 u30 30),(R (R Z4604 u38 38) u102 102),Z7781,(R Z697 u30 30)⟩,⟨Z1809,(R Z5292 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2527 113),Z6067,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3324,Z7081,(R u1 Z195 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z4868 u38 38) u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2049,Z5406,Z2049,Z2049⟩,⟨(R (R Z2699 u84 84) u100 100),Z6323,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z374,Z3566,Z7340,Z374⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5017 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2176 108),(R (R Z5676 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2877,Z6556,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z531 15),Z3761,(R Z7532 u88 88),(R u15 Z531 15)⟩,⟨Z1414,(R (R Z5163 u38 38) u102 102),Z1414,Z1414⟩,⟨Z2354,Z5834,Z2354,Z2354⟩,⟨(R u63 Z3037 63),Z6723,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 Z3222 94),Z6889,(R u65 Z65 65)⟩,⟨(R u94 Z717 94),Z4753,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1837,(R Z5312 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2570 113),Z6107,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3393,Z7115,(R u65 Z238 65)⟩,⟨Z979,Z4902,Z979,Z979⟩,⟨Z2084,Z5453,Z2084,Z2084⟩,⟨(R u113 Z2744 113),(R Z6371 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3637,Z7395,(R Z404 u88 88)⟩,⟨(R Z1204 u32 32),Z5047,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2223 108),(R Z5768 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2907 u88 88),Z6595,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z579,Z3814,(R Z7556 u88 88),Z579⟩,⟨(R u94 Z1483 94),(R Z5205 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2380,Z5874,Z2380,Z2380⟩,⟨Z3086,Z6764,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3250 127),(R Z6949 u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z746 79),Z4784,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,(R Z5353 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2622 113),Z6148,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z294,Z3454,Z7156,Z294⟩,⟨Z1051,(R Z4934 u84 84),Z1051,Z1051⟩,⟨Z2130,Z5487,Z2130,Z2130⟩,⟨Z2792,(R Z6400 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z449 65),Z3680,Z7450,(R u65 Z449 65)⟩,⟨(R u26 Z1298 26),(R Z5071 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2291 108),(R (R Z5792 u38 38) u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u113 Z2952 113),Z6639,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z605,Z3860,Z7630,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5240 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5972,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u108 Z3113 108),Z6791,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨Z160,(R u127 Z3291 127),Z7006,Z160⟩,⟨(R u96 (R u79 Z787 79) 96),Z4810,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2019,(R (R Z5385 u38 38) u102 102),Z2019,Z2019⟩,⟨Z2665,Z6264,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z335 79),Z3512,(R Z7308 u88 88),(R u79 Z335 79)⟩,⟨(R u94 Z1111 94),Z4979,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2157 u44 44),(R (R Z5620 u38 38) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z2834 127),Z6479,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z496,Z3713,(R Z7503 u88 88),Z496⟩,⟨Z1382,Z5120,Z1382,Z1382⟩,⟨Z2327,(R (R Z5808 u38 38) u102 102),Z2327,Z2327⟩,⟨Z2994,Z6696,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z647 79),Z3885,Z7739,(R u79 Z647 79)⟩,⟨Z1736,(R (R Z5270 u84 84) u100 100),Z1736,Z1736⟩,⟨Z2494,Z6016,Z2494,Z2494⟩,⟨(R u127 Z3153 127),Z6817,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3209,Z6867,(R u65 Z28 65)⟩,⟨(R u94 Z705 94),(R (R Z4620 u38 38) u102 102),Z7795,(R u94 Z705 94)⟩,⟨(R Z1814 u100 100),(R Z5299 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2534 113),Z6075,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3328,(R Z7086 u88 88),(R u1 Z206 1)⟩,⟨Z940,(R (R Z4872 u38 38) u102 102),Z940,Z940⟩,⟨(R Z2054 u38 38),Z5413,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2706 49),Z6340,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z378,Z3578,Z7359,Z378⟩,⟨(R Z1181 u95 95),(R (R Z5022 u38 38) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2181,Z5705,Z2181,Z2181⟩,⟨Z2882,Z6564,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z544 79),Z3765,(R Z7538 u88 88),(R u79 Z544 79)⟩,⟨(R u96 Z1439 96),Z5173,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2361,Z5845,Z2361,Z2361⟩,⟨(R u127 Z3051 127),Z6732,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u63 Z3233 63),Z6917,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z729 15),(R Z4768 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1886,(R (R Z5318 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6116 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z249,Z3412,Z7130,Z249⟩,⟨Z989,(R Z4911 u100 100),Z989,Z989⟩,⟨Z2096,(R Z5468 u100 100),Z2096,Z2096⟩,⟨Z2755,(R Z6379 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3644,(R Z7399 u88 88),(R u1 Z414 1)⟩,⟨(R u26 Z1236 26),Z5054,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2269 108),(R Z5772 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2911 u88 88),Z6603,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z589 u44 44),Z3826,(R Z7564 u88 88),(R Z589 u44 44)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5210 u84 84),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2387,Z5914,Z2387,Z2387⟩,⟨(R Z3095 u44 44),Z6769,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3255 127),(R Z6957 u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z751 79),Z4795,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,Z5362,Z1990,Z1990⟩,⟨(R u113 Z2633 113),Z6160,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3460,Z7161,(R Z298 u102 102)⟩,⟨(R Z1072 u81 81),Z4939,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2135,Z5505,Z2135,Z2135⟩,⟨(R Z2802 u102 102),Z6423,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z459,Z3688,Z7484,Z459⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5079 u38 38) u102 102),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2295,(R (R Z5796 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u113 Z2958 113),Z6648,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z609 108),Z3864,Z7649,(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5984,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u108 Z3117 108),(R Z6796 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z165,(R u127 Z3295 127),Z7034,Z165⟩,⟨(R u79 Z791 79),Z4831,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2027,(R (R Z5389 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2669,Z6280,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z344 79),Z3524,(R Z7314 u88 88),(R u79 Z344 79)⟩,⟨(R u82 Z1121 82),Z4985,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u108 Z2164 108),Z5627,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z2846 127),Z6487,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3724,(R Z7508 u88 88),(R Z506 u90 90)⟩,⟨(R Z1392 u95 95),(R (R Z5129 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2338,(R (R Z5812 u38 38) u102 102),Z2338,Z2338⟩,⟨Z3005,Z6704,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),Z4169,Z7752,(R u79 Z658 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5276 u84 84) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),Z6024,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3164 127),Z6827,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38349 ok38349)
