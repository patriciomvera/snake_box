import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s34533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 1062972119552196658) (lf 57349)) (node (lf 1826967) (lf 13087653934) (lf 1062939679261065252) (lf 1826967)) (node (lf 15101190289) (lf 954855490448949276) (lf 15101190289) (lf 15101190289)) (node (lf 16175194347) (lf 9150548936441364922432) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 3539287) (lf 1062960569982378058) (lf 5033287691)) (node (lf 11342758052) (lf 981902379597906006) (lf 129749620391984) (lf 11342758052)) (node (lf 1108007568553951382) (lf 1080959579355742254) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028053) (lf 76972189384712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422740499) (lf 3473791) (lf 990889780730806280) (lf 3422740499)) (node (lf 12550856883) (lf 6715398548333900709904) (lf 12550856883) (lf 12550856883)) (node (lf 1135030266232520916) (lf 1080966172666970156) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 14020102025499227619420) (lf 860277698713649172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268893333) (lf 954870333855924252) (lf 8117513225325939146764) (lf 10268893333)) (node (lf 1564735) (lf 85772107743256) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8265096203806836424750) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 860285396503117862) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3326265) (lf 129749620351032) (lf 1597575)) (node (lf 10805813393) (lf 1008913531129298998) (lf 1098968476817358884) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 95667980976156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 138552693194836) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740152582149) (lf 3539297) (lf 1062970471157170268) (lf 24740152582149)) (node (lf 8633913991695749628042) (lf 6420151563962208682000) (lf 1062947375842525234) (lf 8633913991695749628042)) (node (lf 2039961) (lf 963875884648546368) (lf 2039961) (lf 2039961)) (node (lf 16712130803) (lf 14965833736) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 878301992559493136) (lf 666609713886167052) (lf 15944596496403)) (node (lf 16443023509) (lf 8043600150440423374864) (lf 16443023509) (lf 16443023509)) (node (lf 70925010313249) (lf 15033172012) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131228) (lf 81370236370964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 1597608) (lf 765693305077186580) (lf 14698111123)) (node (lf 1597507) (lf 783709901133545496) (lf 1597507) (lf 1597507)) (node (lf 1621361843598311524) (lf 8265006136212335362102) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326217) (lf 1004418177033715754) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 122610311200836) (lf 4630683653)) (node (lf 1400995) (lf 1080969474624847936) (lf 1098971775351783466) (lf 1400995)) (node (lf 51132995625029) (lf 9298023790048298139676) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332435) (lf 8265105228598277226574) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973575) (lf 3285391) (lf 76969035268104) (lf 1140973575)) (node (lf 61026049777679) (lf 7084252365015470014480) (lf 1098999263142838328) (lf 61026049777679)) (node (lf 138003542139035) (lf 1135023665605214292) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259515496) (lf 860268902083624972) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525703317) (lf 1116999919636250640) (lf 8707601870102859120652) (lf 117108525703317)) (node (lf 1107989974220062870) (lf 8265006115321614434320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942115) (lf 1135024762163740716) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 1099000914557960212) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875768844) (lf 107214597963820) (lf 945837291111645204) (lf 10478164982626875768844)) (node (lf 12027664488512300269574) (lf 100065759117336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 9298239977124063477814) (lf 16040943787) (lf 16040943787)) (node (lf 3408153) (lf 12818366512) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 122610311200838) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 16107462768) (lf 97863514603568) (lf 10847144912193109418018)) (node (lf 121510330785941) (lf 100066832859180) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329415253) (lf 9298167939321234718810) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 3424633) (lf 990882084149297160) (lf 9346855575561)) (node (lf 35737416622097) (lf 1008898685172187152) (lf 1099008059235991622) (lf 35737416622097)) (node (lf 68725987057749) (lf 837769590141796396) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 122604942295052) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 1062926485121531916) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 9298113855443775946768) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8929278100447367282850) (lf 7896044228741662457902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 909832139095752740) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 131948911886371) (lf 1062930883168501780) (lf 221199)) (node (lf 1053955576127045770) (lf 8855364980474223640600) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 9150666026733141884986) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195173) (lf 134153237332016) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3178801) (lf 6375899192) (lf 90119)) (node (lf 1318945) (lf 981891932828155950) (lf 9002812838871671652388) (lf 1318945)) (node (lf 16175079569) (lf 1116985077034582044) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 9150593972437638709312) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3490139) (lf 990907373118521426) (lf 9597722763)) (node (lf 32438747504683) (lf 1008926176385433690) (lf 129749620408368) (lf 32438747504683)) (node (lf 1843415) (lf 12215189558) (lf 1843415) (lf 1843415)) (node (lf 139104664461525) (lf 105014366601224) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 107212852977692) (lf 115454224400392) (lf 5570453523)) (node (lf 133603213631667) (lf 7822203192758487072784) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135028616763703452) (lf 927847081589604396) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245805) (lf 1004396185324437524) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378259) (lf 1080971123422527516) (lf 1062926485121990668) (lf 1946378259)) (node (lf 516143) (lf 9297861658262689251352) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 8855419035764380090414) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 990896932522786854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3506491) (lf 134155384815672) (lf 1335443)) (node (lf 12953329817) (lf 12483584058) (lf 91264163119142) (lf 12953329817)) (node (lf 120410819158163) (lf 8855220867485170778140) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323209264) (lf 123159932829786) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 1098999268176199772) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 83572547584016) (lf 1062947375842918450) (lf 24741897609229)) (node (lf 51133398278171) (lf 1135012670488936512) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880279) (lf 115461539381256) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509573) (lf 864780748316999696) (lf 7748299120674179547148) (lf 46731190509573)) (node (lf 31339772796951) (lf 9297978747454954586128) (lf 31339772796951) (lf 31339772796951)) (node (lf 12987084341976450695200) (lf 963883575726948396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 945860935041040404) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 117659019796566) (lf 801722100888240148) (lf 1286173)) (node (lf 680003) (lf 10200907800) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 116560447045686) (lf 7449976939) (lf 7449976939)) (node (lf 3326221) (lf 122606955855914) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 129755190755396) (lf 11074183301)) (node (lf 1315106069726666786) (lf 13825761358) (lf 93465468141610) (lf 1315106069726666786)) (node (lf 46734814781461) (lf 119857237147676) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 8265105231896812109908) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 3457393) (lf 1098955282677071880) (lf 3154239495)) (node (lf 96218744414351) (lf 8264843985735028801552) (lf 990907372917112900) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 1135039058768003184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018101) (lf 738667311078342668) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295474325) (lf 92369916723224) (lf 765688905688498188) (lf 14295474325)) (node (lf 66524279136281) (lf 116557896908816) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1117015860944044076) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 105014366699556) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682637) (lf 105564055535660) (lf 945837291111743508) (lf 121506840682637)) (node (lf 1663051) (lf 102264782405656) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 9150449853951027707962) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375389) (lf 122609103093808) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3162451) (lf 129755190755398) (lf 9739988966106397196292)) (node (lf 96218610196615) (lf 16912449571) (lf 4698079280) (lf 96218610196615)) (node (lf 16443416725) (lf 113260972589100) (lf 16443416725) (lf 16443416725)) (node (lf 112434676557187077582389332) (lf 9298276037806919712880) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035244958226898321416) (lf 3187075) (lf 990885382684229640) (lf 10035244958226898321416)) (node (lf 62126769446957) (lf 783705503087034384) (lf 1098993765584797778) (lf 62126769446957)) (node (lf 12839492374438441861204) (lf 954863182198259756) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250203) (lf 909804096918732812) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 107213659275292) (lf 76970377805836) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 8265123208911926280208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 7822284274044454305838) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 1004418176631062564) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 136347495268387) (lf 765702100364902436) (lf 86441664369572614215221262)) (node (lf 61028197556295) (lf 8855419023669752184856) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554371817700) (lf 119859653066816) (lf 138554371817700) (lf 138554371817700)) (node (lf 3326245) (lf 97862910771250) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 111063492804664) (lf 1106053)) (node (lf 6509830173) (lf 878304194132918326) (lf 990882084149559332) (lf 6509830173)) (node (lf 63227757764691) (lf 864776894657429532) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040714415) (lf 119860592590926) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3277149) (lf 122609640210514) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1080987066810892384) (lf 115455700910128) (lf 90068884532266470469812234)) (node (lf 1761433) (lf 1135007172930797622) (lf 1761433) (lf 1761433)) (node (lf 2023543) (lf 105014769303560) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 990907372917112840) (lf 14161191059)) (node (lf 1466517) (lf 8855220860888101011472) (lf 1466517) (lf 1466517)) (node (lf 778331) (lf 1008911876090232876) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 860285395295158292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959644171) (lf 11275624492) (lf 738671705970737172) (lf 3959644171)) (node (lf 1564847) (lf 837761899868667928) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 9298239972726016966702) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 105014769352746) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3408193) (lf 111055641018431) (lf 872488965)) (node (lf 15101075617) (lf 1080971125435793466) (lf 9003074048749571244070) (lf 15101075617)) (node (lf 133605092909203) (lf 102265050841116) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 131956428636256) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 702640716170477700) (lf 3228009) (lf 129757338239080) (lf 702640716170477700)) (node (lf 59926672416805) (lf 8855121781696298680336) (lf 115454224400440) (lf 59926672416805)) (node (lf 67626072629275) (lf 15033761888) (lf 67626072629275) (lf 67626072629275)) (node (lf 9150697582724241866934) (lf 12818645000) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981044251920580612) (lf 927848735286345744) (lf 9002677717688710758412) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 8855274904083629555728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843361) (lf 963886874261880876) (lf 1843361) (lf 1843361)) (node (lf 909407) (lf 1004423673115541524) (lf 909407) (lf 909407))) (node (node (lf 51129505521685) (lf 123158389915744) (lf 909808493555744788) (lf 51129505521685)) (node (lf 1459212463387459588) (lf 981868287690637336) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960523) (lf 136351656640566) (lf 7449960523) (lf 7449960523)) (node (lf 3490065) (lf 105015306240048) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 134155384815684) (lf 1543577607)) (node (lf 11342749829) (lf 14228676692) (lf 990885383489945642) (lf 11342749829)) (node (lf 64327672045589) (lf 138548935098396) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 8855446078252865290324) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 3178869) (lf 945837291111350280) (lf 9731956871)) (node (lf 855780147877691534) (lf 92368640770064) (lf 1062970465587003460) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 864786790262095916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 76972189679628) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 107212584615960) (lf 765688909446594572) (lf 1677910023)) (node (lf 1405189058732695576) (lf 136349106503696) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990887) (lf 1135043453861691436) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 1004400584444756004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832345237) (lf 548908) (lf 1098959680724041748) (lf 14832345237)) (node (lf 12175328519692063694914) (lf 8855301930079440338968) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 131953878499386) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522845) (lf 120959097602096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188963496839159814) (lf 3293523) (lf 134155384815686) (lf 1188963496839159814)) (node (lf 6715398561535624495238) (lf 963883583041880142) (lf 6979780656) (lf 6715398561535624495238)) (node (lf 65426781003847) (lf 136350717116460) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798484) (lf 12818571332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956877) (lf 3416479) (lf 4698013704) (lf 9731956877)) (node (lf 11216124835161333678096) (lf 9664036880) (lf 1099008059235991656) (lf 11216124835161333678096)) (node (lf 139103322218715) (lf 1080963973643681836) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084829) (lf 1004423672578670604) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 1062926485121597452) (lf 13745439023113)) (node (lf 1532061) (lf 9150593946049359642640) (lf 1532061) (lf 1532061)) (node (lf 7315693605) (lf 9298023799943902789678) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 90166933577764) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 138546786959395) (lf 765702103586127908) (lf 1564833)) (node (lf 12322920488879339945998) (lf 9150666008041444212760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 138551351017536) (lf 7584211047) (lf 7584211047)) (node (lf 3309863) (lf 1004413779524010034) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 120959097602104) (lf 1597573)) (node (lf 4362346513) (lf 927848737836482614) (lf 1062939679261245476) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 1080949679992438812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946225) (lf 119860995244116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 3440993) (lf 1098993770618060882) (lf 13624500363)) (node (lf 837765199679471754) (lf 1135039060579942512) (lf 1098999263142838320) (lf 837765199679471754)) (node (lf 1745049) (lf 1080966176425508922) (lf 1745049) (lf 1745049)) (node (lf 7986896983) (lf 12818251784) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161240211) (lf 79169333854224) (lf 134148204068872) (lf 14161240211)) (node (lf 16443138197) (lf 7084369458605781860368) (lf 16443138197) (lf 16443138197)) (node (lf 1827035) (lf 13825065004) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 105013293121556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361547) (lf 107214598897718) (lf 8707601874500905631764) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 1008898685709058072) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 105565330604086) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 105014769516586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 115461539381316) (lf 1409392645)) (node (lf 352291) (lf 12885450816) (lf 945849385739485226) (lf 352291)) (node (lf 8929188018558074372242) (lf 8043645193033766928412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 138554572243056) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771370446980) (lf 3178861) (lf 1099008066416705644) (lf 85771370446980)) (node (lf 1433647) (lf 702640709660016656) (lf 134148203774008) (lf 1433647)) (node (lf 121510733439179) (lf 1080977171541786702) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440295481) (lf 129749620613128) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876947) (lf 1008895936393117712) (lf 738667309266403340) (lf 10268876947)) (node (lf 135801968320663) (lf 7600923328666862616592) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 1117009263874179116) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 1062954525352886292) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 107214061027372) (lf 1062930883168043028) (lf 85837127537679366701088780)) (node (lf 56630687948871) (lf 1134990677302935576) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 8855419040162426601526) (lf 16846266603) (lf 16846266603)) (node (lf 3277077) (lf 4563918896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3260747) (lf 115461539381318) (lf 4764852231)) (node (lf 30239724199943) (lf 14631067738) (lf 97861098684464) (lf 30239724199943)) (node (lf 14832804051) (lf 8855419025868775440412) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 9298276022413756923988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 3342709) (lf 801730896981164040) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 864783497096069136) (lf 1099008059235991620) (lf 8781505959233624260750)) (node (lf 53332555816989) (lf 1008901980485435436) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255266907) (lf 76972189745164) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 10200834072) (lf 76970377740300) (lf 5838921751)) (node (lf 67623924949019) (lf 8043735258429244735504) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925315) (lf 8264961095818015064110) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 122606552907812) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 123151745122339) (lf 9002956945263654748180) (lf 270359)) (node (lf 99740291233317385788735498) (lf 123155503644696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590572) (lf 8265123232001670463546) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473695) (lf 14966128688) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1812045835) (lf 3408215) (lf 1004423676739420234) (lf 1812045835)) (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 111055641018416) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 864786797241565230) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576213) (lf 122610311200831) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 3359103) (lf 6979715080) (lf 1543675923)) (node (lf 63225878437907) (lf 1008885487811002384) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766813) (lf 12482723884) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492573) (lf 1062926485121916940) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 31338296188937) (lf 864776894858919964) (lf 76972793823244) (lf 31338296188937)) (node (lf 2072769) (lf 9298275985030361579536) (lf 2072769) (lf 2072769)) (node (lf 16443613413) (lf 136351119769646) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 1098983323445657636) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 878304193596047406) (lf 90164517273636) (lf 1564827)) (node (lf 1071978770998050958) (lf 837761900137103388) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960495) (lf 8265096213702441074752) (lf 7449960495) (lf 7449960495)) (node (lf 3309867) (lf 1004423675128807474) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 1098983324385181746) (lf 90117)) (node (lf 1564815) (lf 927848737299611694) (lf 1098968476816900132) (lf 1564815)) (node (lf 1974497) (lf 981877088213221404) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 9298122889031309770816) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3359067) (lf 1062972121162809418) (lf 2885902347)) (node (lf 1384614) (lf 1008923977362178134) (lf 134148203774000) (lf 1384614)) (node (lf 15101255893) (lf 1116988376374771758) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 105013292728328) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570224147) (lf 3506559) (lf 1098976173398310920) (lf 5570224147)) (node (lf 12282388627) (lf 6862972500923845558288) (lf 12282388627) (lf 12282388627)) (node (lf 1008927827197329564) (lf 1116994970222805036) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025499227553884) (lf 1004392886789505044) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 9002956940865608237068) (lf 10805780629)) (node (lf 532543) (lf 8043483061248158040088) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 9150539919346505515054) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 105014500982822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3359035) (lf 129755190755384) (lf 1204363)) (node (lf 12953329821) (lf 1080971125167358006) (lf 9003074047650059616292) (lf 12953329821)) (node (lf 120410953392339) (lf 7822203199355556839452) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 119861129461846) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 24740957921293) (lf 3162467) (lf 1062970465587028060) (lf 24740957921293)) (node (lf 26941055131685) (lf 6715299469142098378768) (lf 1098976173398360114) (lf 26941055131685)) (node (lf 1117015867253227672) (lf 1008911880922333248) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130791) (lf 12818366472) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 837748699420712976) (lf 666609714423037964) (lf 46731190509587)) (node (lf 134152365310100) (lf 8264961079325340647440) (lf 134152365310100) (lf 134152365310100)) (node (lf 1585337444088922204) (lf 16107044908) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056891) (lf 122605479182356) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 113262785265742) (lf 765693307493105684) (lf 12550627467)) (node (lf 565315) (lf 819738698689380376) (lf 565315) (lf 565315)) (node (lf 1621361844068098150) (lf 8855301946572114755638) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178765) (lf 990896932791222314) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 12818645060) (lf 4630814725)) (node (lf 1466531) (lf 1080971125838446656) (lf 9002812842170206535722) (lf 1466531)) (node (lf 64327672045651) (lf 113260167282716) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 8265123242996786741326) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 3375473) (lf 76969572139016) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 85771570872336) (lf 129749620686904) (lf 91277957943850287122169870)) (node (lf 138003407855819) (lf 1080987067146436704) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 666609717040283660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876933) (lf 1134996725959720976) (lf 9002749775282748817420) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 8855301925681393827856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 1008926169741606956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 860278799299035172) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 102258474057763) (lf 990873288056438804) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 8855256894083166552088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 105565599039546) (lf 16846250187) (lf 16846250187)) (node (lf 3424537) (lf 14965850160) (lf 3424537) (lf 3424537)))) (node (node (node (lf 91269532598407) (lf 3457359) (lf 12818645062) (lf 91269532598407)) (node (lf 10847144907794593103878) (lf 16107724912) (lf 1062947375842476080) (lf 10847144907794593103878)) (node (lf 134704470319253) (lf 102265856147500) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867109) (lf 9150666044325327929434) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175854089) (lf 3449251) (lf 90166933094408) (lf 26939175854089)) (node (lf 62126769446959) (lf 1080956279210246160) (lf 9003002010946742485066) (lf 62126769446959)) (node (lf 53332555767837) (lf 864791188308672556) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 105012756267020) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 1080971123154092056) (lf 1098955282677366796) (lf 12282159251)) (node (lf 12550824107) (lf 8855401004873196158992) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 8264979110216524578862) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1004413778584485924) (lf 8657969249) (lf 8657969249))) (node (node (lf 516123) (lf 131952334995500) (lf 1098959680724336660) (lf 516123)) (node (lf 1053962173196812426) (lf 8855392002071987912728) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 113262583201856) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227941) (lf 134148203995184) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 14965833784) (lf 155655)) (node (lf 2214830105) (lf 1008913530592428078) (lf 90166933258276) (lf 2214830105)) (node (lf 131956429406352) (lf 1134999475544096796) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 9150666030031676768320) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3539291) (lf 1004423677276291154) (lf 10403029131)) (node (lf 32438747488267) (lf 1080983770423492698) (lf 134148203790384) (lf 32438747488267)) (node (lf 16711950551) (lf 1008906383364194358) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 90166329114632) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 1597475) (lf 120952453627912) (lf 10134659219)) (node (lf 133603213598867) (lf 7895990169053459496976) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232471708) (lf 954868679756480556) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180253) (lf 105013292957716) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 1116999920441557020) (lf 1098955282677825548) (lf 3959660571)) (node (lf 1581247) (lf 92369177640984) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 8855446057362144362542) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 105014501376038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3522875) (lf 12818366532) (lf 1597587)) (node (lf 15100813465) (lf 13087752250) (lf 91266444820518) (lf 15100813465)) (node (lf 133604958691475) (lf 7084369465202851627036) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161132188991536) (lf 131956025983066) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 1099000919389798492) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 7822104113566684741648) (lf 1098976173398753330) (lf 59926403964965)) (node (lf 67626206978123) (lf 13825802318) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880247) (lf 122609640030216) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 878307490117713936) (lf 8117234002149041668108) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 7084387473004291375120) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922144) (lf 1008919572671741996) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007727) (lf 945837291984273428) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 117660831776854) (lf 81367618945044) (lf 15944730714125)) (node (lf 1663171) (lf 927825091356885016) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 117659958689846) (lf 8255283307) (lf 8255283307)) (node (lf 3375377) (lf 1062972119015325738) (lf 3375377) (lf 3375377)))) (node (node (node (lf 90169886736517) (lf 3211591) (lf 129749620613188) (lf 90169886736517)) (node (lf 10773348923200854310916) (lf 13826023502) (lf 1062942977796014122) (lf 10773348923200854310916)) (node (lf 64327135158293) (lf 123155772080156) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 9298122900026426048596) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 3482023) (lf 738671705165299720) (lf 5301723143)) (node (lf 131403384971431) (lf 8855139796094808195088) (lf 115455700910148) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 1135043456814514296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754200477940) (lf 1004392886252634124) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7822122132367603810436) (lf 83565836787736) (lf 765688906225369100) (lf 7822122132367603810436)) (node (lf 66524816023577) (lf 117657408552976) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1135030259721961516) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 90166329212964) (lf 2023615) (lf 2023615))) (node (node (lf 14832378013) (lf 107215269134380) (lf 990873288056537108) (lf 14832378013)) (node (lf 58829979639883) (lf 8264979098121896673304) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 116560715481146) (lf 1941613) (lf 1941613)) (node (lf 3391773) (lf 115461539381296) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3195219) (lf 129749620613190) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 16913031292) (lf 111055640920112) (lf 127005338443943)) (node (lf 134705007206549) (lf 117659019165740) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250681444) (lf 122605479125012) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035244966473436872716) (lf 3219847) (lf 97859890708488) (lf 10035244966473436872716)) (node (lf 62125695672337) (lf 819734300642869264) (lf 9003074072938827055186) (lf 62125695672337)) (node (lf 12839366271999406669852) (lf 963870381587218476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 945832893937762316) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 89620667007004) (lf 76970512023564) (lf 14429905047)) (node (lf 1581243) (lf 9150566924451595370512) (lf 1581243) (lf 1581243)) (node (lf 7047258149) (lf 8265006131814288850990) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 990896932388569124) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 136350381572140) (lf 765702101170208804) (lf 1319067)) (node (lf 43435743043599) (lf 9298140881439586730008) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573168868) (lf 123158187999296) (lf 138554573168868) (lf 138554573168868)) (node (lf 3162407) (lf 122607492431922) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 122609103093816) (lf 1138821)) (node (lf 2214797329) (lf 878307492667850806) (lf 90166933356580) (lf 2214797329)) (node (lf 47834460741651) (lf 10469343260) (lf 47834460741651) (lf 47834460741651)) (node (lf 8855513644349823500462) (lf 123159127523406) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3318163) (lf 1062964973599031378) (lf 13624270987)) (node (lf 102816082649227) (lf 1080987068958376032) (lf 1098993765584617520) (lf 102816082649227)) (node (lf 1843413) (lf 864793394311331898) (lf 1843413) (lf 1843413)) (node (lf 8121147507) (lf 6375735304) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 1098993765584617480) (lf 12013723795)) (node (lf 2007219) (lf 9150368766067990708240) (lf 2007219) (lf 2007219)) (node (lf 778327) (lf 1080969471201902636) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 1004400583371014164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107127819) (lf 11274838060) (lf 738671707312914452) (lf 6107127819)) (node (lf 1581121) (lf 864783497632940056) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 7084387493895012302902) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 122606955397162) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 111063492804676) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 1135014320964337722) (lf 801734195516145706) (lf 8265006124671490523280)) (node (lf 133605361344659) (lf 105563585773596) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 136354475212896) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 3260777) (lf 134153237332072) (lf 702640716170477700)) (node (lf 59926672416781) (lf 9150269686876188377104) (lf 120952453627960) (lf 59926672416781)) (node (lf 104576584825608357357961242) (lf 16107503728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 6980100104) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 954870333050617872) (lf 6272631652368769122316) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 9150422809263519252496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 981901273039798316) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 105013293416468) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 131954482937968) (lf 945837291111579668) (lf 51129505521677)) (node (lf 1459221259480481796) (lf 1008889885857513496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 8855392018564662329398) (lf 8255266891) (lf 8255266891)) (node (lf 3522833) (lf 4228317232) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 111063492804678) (lf 2617319431)) (node (lf 15369314469) (lf 14362632278) (lf 9003001993354556440618) (lf 15369314469)) (node (lf 64327135043605) (lf 7896134290838605381660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 9150593983432754987092) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 3195253) (lf 1062930883167813640) (lf 11745239183)) (node (lf 1071961176664260774) (lf 783718703803252752) (lf 1098999263142838340) (lf 1071961176664260774)) (node (lf 1810525) (lf 11677319212) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 122604942131212) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 878297595049787416) (lf 8707628891700623392780) (lf 3691192343)) (node (lf 1531963) (lf 138548129792016) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 6863008546213539004462) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 105014366765092) (lf 2105473) (lf 2105473))) (node (node (lf 14832345229) (lf 1597484) (lf 1062930883168223252) (lf 14832345229)) (node (lf 12175256455500754599946) (lf 113259898847256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110016824881924623630630956) (lf 138550948364346) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359007) (lf 120952655151152) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188963496839159812) (lf 3391829) (lf 945866978798223434) (lf 1188963496839159812)) (node (lf 8486322024707362447522) (lf 981897981551394894) (lf 129749620293680) (lf 8486322024707362447522)) (node (lf 47834326425623) (lf 138549740404780) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566740) (lf 14965850175) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10805715085) (lf 3441021) (lf 111055640854536) (lf 10805715085)) (node (lf 1466419) (lf 927820693310373904) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 1116992771199516716) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 105012756545548) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31337759301641) (lf 878301993364799516) (lf 1098955282677432332) (lf 31337759301641)) (node (lf 2072763) (lf 9298167898639304491024) (lf 2072763) (lf 2072763)) (node (lf 7852564549) (lf 116559910174766) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 122606553202724) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 138549404860460) (lf 8707628904894762926116) (lf 1826977)) (node (lf 12322920488879339913230) (lf 92369446076444) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 7822347334334842257472) (lf 7584211023) (lf 7584211023)) (node (lf 3326247) (lf 945860937054306354) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 120952655151160) (lf 1138823)) (node (lf 6509830161) (lf 954870335600754742) (lf 8117513238520078680100) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 1116978477548273692) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856913457) (lf 123159530176596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 3473761) (lf 1099000918718709842) (lf 1155085)) (node (lf 1053944579064422562) (lf 5756068777307456864272) (lf 129749620686896) (lf 1053944579064422562)) (node (lf 16711852185) (lf 12886278208) (lf 16711852185) (lf 16711852185)) (node (lf 7986798679) (lf 14965735432) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161436819) (lf 107212047745040) (lf 1099008059235991560) (lf 14161436819)) (node (lf 1351829) (lf 100065222246416) (lf 1351829) (lf 1351829)) (node (lf 1827031) (lf 14227767340) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 81370236354580) (lf 16980549869) (lf 16980549869))) (node (node (lf 12550643867) (lf 107214867333178) (lf 9002749779680795328532) (lf 12550643867)) (node (lf 11806492703664705503264) (lf 1080956279747117080) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605860044900) (lf 7822284278442500816950) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 93464864260138) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 115455096930372) (lf 2483134469)) (node (lf 417827) (lf 13087801408) (lf 990885382684278826) (lf 417827)) (node (lf 8929206032956583854226) (lf 8265006121918684200988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 138555109113976) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798148) (lf 3244397) (lf 666609712007053320) (lf 85771571798148)) (node (lf 26941189349415) (lf 6420169578360718196752) (lf 129749620408376) (lf 26941189349415)) (node (lf 138003542139091) (lf 1008922876038611028) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122665) (lf 129757338238984) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312403) (lf 1008913528579162128) (lf 738667309400621068) (lf 10537312403)) (node (lf 855784546461073558) (lf 7822284257551779889168) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942183) (lf 1135023662652096556) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1062930883168428052) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875818004) (lf 100059182366755) (lf 1098959680723877908) (lf 10478164982626875818004)) (node (lf 47834057990151) (lf 6715398552731947221016) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 8855446061760190873654) (lf 15906726091) (lf 15906726091)) (node (lf 3293461) (lf 12818350128) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 115455096930374) (lf 4764917767)) (node (lf 56628540203047) (lf 14631329882) (lf 97861232902192) (lf 56628540203047)) (node (lf 16443416787) (lf 8855446047466539712540) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 8265123247394833252438) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 3252619) (lf 90164651393032) (lf 13892968591)) (node (lf 35737416622125) (lf 11275468816) (lf 990907372917112902) (lf 35737416622125)) (node (lf 68725718605909) (lf 1080959575597105196) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 122604942196748) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 10939990040) (lf 76970511958028) (lf 10268893331)) (node (lf 67623924883483) (lf 8265096187314162008080) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925283) (lf 8855256906177794457646) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 105014366879780) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 123156241842220) (lf 990873288862040084) (lf 270351)) (node (lf 129207314800843) (lf 131951596797976) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358828) (lf 8855419042361449857082) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490079) (lf 129755190755376) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885787659) (lf 3424599) (lf 111057654505546) (lf 2885787659)) (node (lf 11342758052) (lf 1008922871206674467) (lf 115454224400432) (lf 11342758052)) (node (lf 12618104422856248573974) (lf 11678318638) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549875) (lf 14966128703) (lf 16980549875) (lf 16980549875))) (node (node (lf 1812111379) (lf 3383707) (lf 129749620228104) (lf 1812111379)) (node (lf 11289920815357227327522) (lf 1080943082922672144) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 139103322218709) (lf 927843783054671916) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 1062972117002059788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330320810210796666888) (lf 10940022812) (lf 1098955282677530636) (lf 10330320810210796666888)) (node (lf 16980123805) (lf 756690509505986584) (lf 16980123805) (lf 16980123805)) (node (lf 15906676901) (lf 138550143057966) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 1099000915631702052) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826971) (lf 864786796906020910) (lf 90164651491364) (lf 1826971)) (node (lf 1843407) (lf 864783497901375516) (lf 1843407) (lf 1843407)) (node (lf 7449927727) (lf 8855392024062220468288) (lf 7449927727) (lf 7449927727)) (node (lf 3326251) (lf 105015306682418) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 1099000916571226162) (lf 155653)) (node (lf 1826959) (lf 954870335063883822) (lf 801730898323456036) (lf 1826959)) (node (lf 1843345) (lf 1008898685977493532) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 8855419045659984740416) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 3391835) (lf 1098989372571549770) (lf 5033385995)) (node (lf 1384612) (lf 1080981571400237142) (lf 120952453644336) (lf 1384612)) (node (lf 1761493) (lf 1135002774884286510) (lf 1761493) (lf 1761493)) (node (lf 16712114405) (lf 81370235961352) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422773267) (lf 3539327) (lf 4563861512) (lf 3422773267)) (node (lf 16308953267) (lf 7084333429808762830864) (lf 16308953267) (lf 16308953267)) (node (lf 9298167940976811344028) (lf 1135009369000722476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020088513050675347548) (lf 860278798225293332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87971199107220) (lf 981891931620196380) (lf 990868890815528972) (lf 87971199107220)) (node (lf 516155) (lf 8264843990133075312664) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 9298113871936450363438) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 105014501081126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3391803) (lf 129749620613176) (lf 1335435)) (node (lf 15100813469) (lf 1116999922186387510) (lf 765703199339659302) (lf 15100813469)) (node (lf 133605092925651) (lf 7895990175650529263644) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577312605488510992432) (lf 123159664394326) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 80999653353768227677749252) (lf 3195235) (lf 1062972122370768988) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 6862873421732043227152) (lf 1098976173398458418) (lf 26941055131661)) (node (lf 1794139) (lf 1080969474960392256) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 14965850120) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496389) (lf 837748700024881168) (lf 666609715228344332) (lf 15944596496389)) (node (lf 1499191) (lf 8855256889685120040976) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 16643981356) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056879) (lf 909808494965243924) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 116559508168788) (lf 8707628896098669903892) (lf 14698111115)) (node (lf 581699) (lf 837753097467297816) (lf 581699) (lf 581699)) (node (lf 1621361844068098148) (lf 9150449851752004452406) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3244301) (lf 1004423674591936554) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 6980100164) (lf 10000375941)) (node (lf 1351717) (lf 1116999922857476160) (lf 93463052222506) (lf 1351717)) (node (lf 51132995624981) (lf 116558702215196) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 8855446074954330406990) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 3408241) (lf 76970377445384) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 7822122127965194256400) (lf 1099008059235991608) (lf 91277957943850287122137102)) (node (lf 138003407855771) (lf 1117015864165466208) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259417144) (lf 1004384090159480844) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295441557) (lf 1135014318145765392) (lf 747674507715854348) (lf 14295441557)) (node (lf 35737953558553) (lf 9150449830861283524624) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1117012562409111596) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 860280998322323492) (lf 2056383) (lf 2056383))) (node (node (lf 10537361549) (lf 102259078152236) (lf 1062930883168108564) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 9150404799263056248856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 7896071256936496496698) (lf 16846250155) (lf 16846250155)) (node (lf 3490073) (lf 111063492804656) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 6980100166) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 16644333688) (lf 1098976173398310960) (lf 10847144912192639614982)) (node (lf 16443482325) (lf 105564391079980) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867093) (lf 9150666047623862812768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143082815497) (lf 3506553) (lf 1062939679260966920) (lf 18143082815497)) (node (lf 62125695688721) (lf 1116985076229275664) (lf 8707854110164899299410) (lf 62125695688721)) (node (lf 68725987057693) (lf 12214255660) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 76972189859852) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 801717706465624076) (lf 14429642899)) (node (lf 12550758555) (lf 9150548910053085855760) (lf 12550758555) (lf 12550758555)) (node (lf 7315726437) (lf 8855274920576303972398) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 945860936114782244) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 131948912074796) (lf 9003074038853966594068) (lf 188431)) (node (lf 8634058124478159274122) (lf 8855401009271242670104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 116561118134336) (lf 131957302051044) (lf 131957302051044)) (node (lf 3260709) (lf 105015306289202) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 12818366520) (lf 155659)) (node (lf 2214830097) (lf 1080971124630487086) (lf 1062939679261130788) (lf 2214830097)) (node (lf 1728595) (lf 783712100156801052) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 9298239982621621616704) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3178845) (lf 115461539561554) (lf 11476770955)) (node (lf 58827831894059) (lf 1117012567442522202) (lf 111057654333488) (lf 58827831894059)) (node (lf 15101255833) (lf 1080963977402253366) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 122606552645640) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 123158389325859) (lf 134148203773960) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 8043564121643404345360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 963875879145439276) (lf 1826911) (lf 1826911)) (node (lf 16980599021) (lf 81370236190740) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 9003074034455920082956) (lf 6107144219)) (node (lf 1564859) (lf 783718704340123672) (lf 1564859) (lf 1564859)) (node (lf 7449927719) (lf 9298167915131978907694) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 1062954526560845862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 6375915588) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 981891933633462330) (lf 9002812839971183280166) (lf 12953329809)) (node (lf 133605361377491) (lf 100066027552796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194349) (lf 136354072559706) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720907) (lf 3178857) (lf 129755190755432) (lf 86321394720907)) (node (lf 59926403964941) (lf 8043465042451602014224) (lf 9003074055346641010738) (lf 59926403964941)) (node (lf 67626072694859) (lf 14228455508) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 120952655151112) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 10939924496) (lf 666609717644263436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 7600896307069098344464) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843421) (lf 1117005965339246636) (lf 1843421) (lf 1843421)) (node (lf 1007711) (lf 1004418175557320724) (lf 1007711) (lf 1007711))) (node (node (lf 51129237069845) (lf 119858043052122) (lf 81368424251412) (lf 51129237069845)) (node (lf 1728707) (lf 954846689523761176) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 123157516910646) (lf 7315742795) (lf 7315742795)) (node (lf 3408145) (lf 1098983323848310826) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3227975) (lf 129757338239044) (lf 1105927)) (node (lf 1315106069256880132) (lf 14227767331) (lf 1098971775351849002) (lf 1315106069256880132)) (node (lf 64327672045637) (lf 131951865233436) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 8265123246295321624660) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 3506545) (lf 81367081844744) (lf 5301985295)) (node (lf 131403384971407) (lf 9150287701274697891856) (lf 1098993765584617540) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 819750793317302316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 860278797688422412) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 89620398571544) (lf 765688907030675468) (lf 1237015)) (node (lf 1405158271937331224) (lf 123154966773776) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876131) (lf 1117024657037197356) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 122606552743972) (lf 1958111) (lf 1958111))) (node (node (lf 10537312397) (lf 360483) (lf 81370840334356) (lf 10537312397)) (node (lf 50033081278475) (lf 105563317338136) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722712109) (lf 119859250413626) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440925) (lf 115455096930352) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188959098322862084) (lf 3227987) (lf 129757338239046) (lf 1188959098322862084)) (node (lf 100616656707719) (lf 954876376337989667) (lf 115454224302128) (lf 100616656707719)) (node (lf 1098999269653364884) (lf 123156577386540) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250681428) (lf 105014367084580) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10035244966473436872712) (lf 3375485) (lf 3758489608) (lf 10035244966473436872712)) (node (lf 62126769446929) (lf 837748699420786704) (lf 1062970465587101788) (lf 62126769446929)) (node (lf 105181121531399715726983196) (lf 981884780365135916) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2072701) (lf 1004418175020449804) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 107212853051420) (lf 990868890009927692) (lf 7896026202252887867526)) (node (lf 12953542813) (lf 9298140877041540218896) (lf 12953542813) (lf 12953542813)) (node (lf 7852630117) (lf 8855301942174068244526) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 1004423674189283364) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 136347495456812) (lf 765702101304426532) (lf 1319063)) (node (lf 61028197556239) (lf 8855446045267516456984) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 131954281152576) (lf 1957999) (lf 1957999)) (node (lf 3211559) (lf 105015306403890) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 115461539381304) (lf 1204357)) (node (lf 4362346521) (lf 12215148598) (lf 1062939679261229092) (lf 4362346521)) (node (lf 63228026216531) (lf 981870486713892892) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 136353267253326) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3375457) (lf 1062964968028889170) (lf 11476885643)) (node (lf 129205167055019) (lf 1135030264486920288) (lf 120953259130928) (lf 129205167055019)) (node (lf 16711950549) (lf 12483625018) (lf 16711950549) (lf 16711950549)) (node (lf 8121147479) (lf 14965669896) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 107213659176976) (lf 1062970465587003400) (lf 14161207443)) (node (lf 12013838485) (lf 9297942718657935556624) (lf 12013838485) (lf 12013838485)) (node (lf 778319) (lf 1116998268757737516) (lf 778319) (lf 778319)) (node (lf 17249050861) (lf 105013293023252) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107389979) (lf 13087604780) (lf 7748371182666264117268) (lf 6107389979)) (node (lf 70922862534705) (lf 11275534360) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577781927) (lf 102266795671606) (lf 16577781927) (lf 16577781927)) (node (lf 3383707) (lf 105014769418282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 111057050353732) (lf 2483101701)) (node (lf 303139) (lf 12885426211) (lf 93462246850602) (lf 303139)) (node (lf 8929206034056162730178) (lf 7600923335263932383260) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986913395) (lf 138553498501216) (lf 7986913395) (lf 7986913395))) (node (node (lf 79174300680324) (lf 3309929) (lf 134155384815720) (lf 79174300680324)) (node (lf 59926403915789) (lf 9297843639466133225488) (lf 6979878968) (lf 59926403915789)) (node (lf 104576584825608357357895706) (lf 16644374648) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393833) (lf 14966128648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046451145187332) (lf 963877532305375248) (lf 738667307924226060) (lf 10182981046451145187332)) (node (lf 93696104730988573316399126) (lf 9297996761853464100880) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 876645) (lf 1008922871206674476) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 81370840555540) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 138551552704636) (lf 990873288056373268) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 1080947480969183256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 8265105215404137693238) (lf 7181262891) (lf 7181262891)) (node (lf 3178773) (lf 12818251824) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 111057050353734) (lf 4764803079)) (node (lf 1026913085091496068) (lf 14362894422) (lf 1062942977796407338) (lf 1026913085091496068)) (node (lf 12544200348022960848916) (lf 8043735265026314502172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846315699) (lf 9298167936022699835476) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 3277173) (lf 1098959680723648520) (lf 13892722831)) (node (lf 1071961176664260750) (lf 819747500822282256) (lf 129749620686916) (lf 1071961176664260750)) (node (lf 53332555817045) (lf 927837185984806956) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 860285394758287372) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 878301993096364056) (lf 9002776796880513089548) (lf 5838675991)) (node (lf 32439015923739) (lf 8265069165716397735952) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 7084369475098456277038) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 122606552809508) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 113260637044780) (lf 1098959680724058132) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 116558433779736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429734148749317144620) (lf 9150539925943575281722) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408159) (lf 122610311200816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1138699) (lf 3424597) (lf 1004418179181199434) (lf 1138699)) (node (lf 8486285992611741450374) (lf 1008919579315667022) (lf 134148203675696) (lf 8486285992611741450374)) (node (lf 12618104422856248672326) (lf 819750800967778350) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028083) (lf 122609103093823) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 3506557) (lf 115454224236552) (lf 87970662170764)) (node (lf 63225878470707) (lf 954842291477250064) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053766869) (lf 1135007169977434156) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889558125) (lf 76972794044428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143619751945) (lf 878304192388087836) (lf 945832893065232396) (lf 18143619751945)) (node (lf 16980074653) (lf 9150666003643397701648) (lf 16980074653) (lf 16980074653)) (node (lf 7852564517) (lf 123156980039726) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 1062954526426628132) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 138546787147820) (lf 9002776810074652622884) (lf 1269911)) (node (lf 16040714443) (lf 783718704608559132) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 8855365002464456196160) (lf 7584210991) (lf 7584210991)) (node (lf 3162411) (lf 990896933328093234) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 12818645048) (lf 1204359)) (node (lf 6510092321) (lf 963877534855512118) (lf 8707854084876131860516) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 6715398554930970476572) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 131955623329876) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 3490145) (lf 120953259155548) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 756688309945827344) (lf 134148204068912) (lf 1053937981793255562)) (node (lf 2040033) (lf 927847087629516864) (lf 2040033) (lf 2040033)) (node (lf 7986798647) (lf 12818350088) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 783715955024183312) (lf 6051198665889813790732) (lf 7748434236364146507923)) (node (lf 2007205) (lf 7822239221555506102288) (lf 2007205) (lf 2007205)) (node (lf 1827023) (lf 14362001452) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 122605479165972) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698127515) (lf 107215269986368) (lf 765693303735009300) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 1116985076766146584) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044900) (lf 7896071254737473241142) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260681) (lf 122606955561002) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 122609640030276) (lf 4630618117)) (node (lf 1351843) (lf 954870336271843392) (lf 93465468076074) (lf 1351843)) (node (lf 8929206034056095482002) (lf 8855301932278463594524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 7896161339924160348238) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 3342701) (lf 738667307118723080) (lf 1171471)) (node (lf 26941189349391) (lf 6715317483540607893520) (lf 1098993765584617528) (lf 26941189349391)) (node (lf 121510733439131) (lf 1080980470076670036) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122617) (lf 134153237331976) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86321931657349) (lf 1080953530431176720) (lf 8117306059743079727116) (lf 86321931657349)) (node (lf 1107989974220161190) (lf 7896071233846752313360) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942187) (lf 1008923970718318636) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 1062972117538930708) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875817996) (lf 100066497314860) (lf 9002812830075578630164) (lf 10478164982626875817996)) (node (lf 56630687883271) (lf 7084333434206809341976) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726059) (lf 9150593966940080570422) (lf 15906726059) (lf 15906726059)) (node (lf 3326229) (lf 6375899184) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 122609640030278) (lf 4765048839)) (node (lf 56628540137479) (lf 15033172003) (lf 945853783786012720) (lf 56628540137479)) (node (lf 14295916693) (lf 9150666010240467468316) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867123) (lf 8855446079352376918102) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 909817289648668680) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 927833891879370768) (lf 1062970465587003462) (lf 26941189365777)) (node (lf 51133398294557) (lf 1116988373152940076) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 105012756250636) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 13087473688) (lf 990868890009862156) (lf 10268893319)) (node (lf 11584834533905444192282) (lf 8855391997673941401616) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990851) (lf 9297978763947629002798) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 90166329393188) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 123151745310764) (lf 8707854076080038838292) (lf 778273)) (node (lf 1053962173398212802) (lf 136349643374616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 9150566947541339553850) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522847) (lf 129749620613168) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033271307) (lf 3473751) (lf 122609103339594) (lf 5033271307)) (node (lf 11342758052) (lf 1008922877850550356) (lf 120952453627952) (lf 11342758052)) (node (lf 16577650899) (lf 927837192024866862) (lf 16577650899) (lf 16577650899)) (node (lf 16443662549) (lf 129757338239039) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 3408255) (lf 134148203610120) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 1116971880478507024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709890928797) (lf 963872580610506796) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419804) (lf 1098983321835044876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598996) (lf 13087506460) (lf 1098955282677547020) (lf 10330428900450345598996)) (node (lf 2072733) (lf 702645107706527768) (lf 2072733) (lf 2072733)) (node (lf 16443547813) (lf 8265069182209072152622) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 860280998456541222) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 878307492130979886) (lf 990882084149395492) (lf 1237135)) (node (lf 1974479) (lf 11275567132) (lf 1974479) (lf 1974479)) (node (lf 7449731119) (lf 9298113881832055013440) (lf 7449731119) (lf 7449731119)) (node (lf 3506477) (lf 122607492726834) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 12818350136) (lf 286725)) (node (lf 8191210140627507527822) (lf 963877534318641198) (lf 801730900605157412) (lf 8191210140627507527822)) (node (lf 1974417) (lf 1080956280015552540) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 8855446067257749012544) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3440987) (lf 1099000918181838922) (lf 5033517067)) (node (lf 1400875) (lf 1135024766928781398) (lf 6979895344) (lf 1400875)) (node (lf 16711868629) (lf 864791195288076342) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 122605478772744) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570256915) (lf 107212047671312) (lf 129749620293640) (lf 5570256915)) (node (lf 16308986035) (lf 95667175669776) (lf 16308986035) (lf 16308986035)) (node (lf 1135030266232520860) (lf 12885426220) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025498824900700) (lf 860280997248581652) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 9003001976861882023948) (lf 1269787)) (node (lf 516151) (lf 8855139800492854706200) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 9298122879135705120814) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 91265841004582) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3440955) (lf 134153237332024) (lf 1597579)) (node (lf 10805780625) (lf 1135014320695902262) (lf 91263223595046) (lf 10805780625)) (node (lf 133605361361107) (lf 8264925057125391384604) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242032) (lf 136353804124246) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9887580933094851559428) (lf 3228003) (lf 1098999263142838335) (lf 9887580933094851559428)) (node (lf 59926672416811) (lf 7084234350616960499728) (lf 9003001997752602951730) (lf 59926672416811)) (node (lf 51133398278219) (lf 1116998271979421760) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 122609103093768) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 878304191582781456) (lf 666609715362562060) (lf 46731190542357)) (node (lf 31339772796967) (lf 9150404794865009737744) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 16912449580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 1004413777510744084) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 116561320149076) (lf 9002776801278559600660) (lf 14698373275)) (node (lf 614467) (lf 864774695634173976) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 9298023804341949300790) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 105014769811498) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 14966128708) (lf 11074117765)) (node (lf 1315075282931302404) (lf 1135014321366990912) (lf 990885382684344362) (lf 1315075282931302404)) (node (lf 64327135158341) (lf 117658213859356) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 9150666037728258162766) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 3441009) (lf 990868890009567240) (lf 5301723147)) (node (lf 91277957943849737030778894) (lf 7895909104260166680592) (lf 120952453644356) (lf 91277957943849737030778894)) (node (lf 138003407790235) (lf 1117024660258488432) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130805) (lf 860277698176778252) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 9002758782482003574796) (lf 10537312389)) (node (lf 66524816023607) (lf 9298023783451228373008) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1080987063388209196) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 1004396186398179364) (lf 2023663) (lf 2023663))) (node (node (lf 10805813389) (lf 107214866432044) (lf 1098959680723943444) (lf 10805813389)) (node (lf 98531217821735768159698950) (lf 7084387477402337886232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 8855301948771138011194) (lf 15772246187) (lf 15772246187)) (node (lf 3522841) (lf 111057050353712) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 14966128710) (lf 13745036271621)) (node (lf 100617059377319) (lf 16644595832) (lf 4563861552) (lf 100617059377319)) (node (lf 14832803989) (lf 1376300) (lf 14832803989) (lf 14832803989)) (node (lf 68727329300565) (lf 9298240000213807661152) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 26939175837705) (lf 3539321) (lf 93461709930504) (lf 26939175837705)) (node (lf 35737416605713) (lf 1134999474738790416) (lf 9003002015344788996178) (lf 35737416605713)) (node (lf 68725718556701) (lf 927841584031383596) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 122604942311436) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 92369916755996) (lf 9002812825677532119052) (lf 12282159239)) (node (lf 16845856939) (lf 9298122862643030704144) (lf 16845856939) (lf 16845856939)) (node (lf 7852597349) (lf 105564793733166) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 945846088077295652) (lf 8657838145) (lf 8657838145))) (node (node (lf 516119) (lf 131954482479148) (lf 765702099828031524) (lf 516119)) (node (lf 1695823) (lf 8265123213309972791320) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 117660629778496) (lf 138554573168874) (lf 138554573168874)) (node (lf 3309861) (lf 105015306387506) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 14965850168) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1135014320159031342) (lf 945846087204765732) (lf 4362346525)) (node (lf 50033618231379) (lf 819740897712635932) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 116562057658446) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3244381) (lf 115455701016658) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 1135026965952036954) (lf 990907372917112880) (lf 90068884478223274941366282)) (node (lf 2040023) (lf 1116992774421282870) (lf 2040023) (lf 2040023)) (node (lf 9298276040563618513108) (lf 105014500835336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 878285499884830736) (lf 134148203790344) (lf 12013707411)) (node (lf 1466533) (lf 8264925050528321617936) (lf 1466533) (lf 1466533)) (node (lf 794719) (lf 981890277923356716) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 122605479002132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 11274649635) (lf 6272631656766815633428) (lf 3959644179)) (node (lf 1564855) (lf 819747501359153176) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 9150666020136072118318) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 1098983323579875366) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3375425) (lf 14965850180) (lf 1089541)) (node (lf 15100813457) (lf 1008913531397734458) (lf 1062940778772758566) (lf 15100813457)) (node (lf 120410953375891) (lf 8855256896282189807644) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952557) (lf 138553095848026) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 3211625) (lf 129749620686943) (lf 86321394720901)) (node (lf 26941055082509) (lf 8264825971336519286800) (lf 4698177592) (lf 26941055082509)) (node (lf 50033349713947) (lf 14631108698) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 122610311200776) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187346) (lf 13087408144) (lf 8707529812508821061644) (lf 10182981046451145187346)) (node (lf 65424633258007) (lf 8264979093723850162192) (lf 65424633258007) (lf 65424633258007)) (node (lf 17248821469) (lf 1135020364117164076) (lf 17248821469) (lf 17248821469)) (node (lf 974943) (lf 990873288258060308) (lf 974943) (lf 974943))) (node (node (lf 51129237069837) (lf 119859855032410) (lf 81368558469140) (lf 51129237069837)) (node (lf 1459221260487139394) (lf 963853888912719896) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742763) (lf 131953610063926) (lf 7315742763) (lf 7315742763)) (node (lf 3457297) (lf 1099000916034355242) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 134153237332036) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 14228414548) (lf 1062942977796112426) (lf 10773348923200854310916)) (node (lf 51132995510293) (lf 136349911810076) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 8855419056655101018196) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 3539313) (lf 81368424022024) (lf 9731956875)) (node (lf 131403384938639) (lf 9297861653864642740240) (lf 120953259130948) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 837765192095219756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 105012756086796) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910035) (lf 83567380365336) (lf 765688907164893196) (lf 1677910035)) (node (lf 1405189058262908952) (lf 131951059927056) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925351) (lf 1135039055815114796) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 860285396368900132) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 1335340) (lf 1062930883168206868) (lf 121506572181645)) (node (lf 58829979607051) (lf 8265006119719660945432) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930605) (lf 123157785346106) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490077) (lf 122609640030256) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496369373188) (lf 3277139) (lf 134153237332038) (lf 1188963496369373188)) (node (lf 127005875314855) (lf 954876383787122766) (lf 120952453529648) (lf 127005875314855)) (node (lf 1761367) (lf 131952670539820) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 14965833791) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035244966473436856328) (lf 3391869) (lf 4563795976) (lf 10035244966473436856328)) (node (lf 11215908654132681342992) (lf 864770297587662864) (lf 1098999263142936668) (lf 11215908654132681342992)) (node (lf 123709890978005) (lf 1008906378532012076) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727732084845) (lf 990868890211549196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253401) (lf 783715955829489692) (lf 76972793724940) (lf 1253401)) (node (lf 16980123835) (lf 8855446040869469945872) (lf 16980123835) (lf 16980123835)) (node (lf 7315693637) (lf 9150449847353957941294) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 105014367158308) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 136352529055788) (lf 8117333094534983532580) (lf 1319055)) (node (lf 12322920488879339946054) (lf 9298167903037351002136) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211051) (lf 136352327729216) (lf 7584211051) (lf 7584211051)) (node (lf 3260711) (lf 122607492448306) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 122609640030264) (lf 1335429)) (node (lf 6509830169) (lf 13087719478) (lf 1098968476817063972) (lf 6509830169)) (node (lf 50033618214931) (lf 1008892084880769052) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 117661971955796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3408225) (lf 1062972121699680338) (lf 13624369291)) (node (lf 129204361715851) (lf 1117024662070427760) (lf 1062970465587003440) (lf 129204361715851)) (node (lf 2040021) (lf 954865386858905658) (lf 2040021) (lf 2040021)) (node (lf 8121147447) (lf 122607492284424) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 89619861700624) (lf 1098999263142838280) (lf 12013756563)) (node (lf 16443138213) (lf 6863008529720864587792) (lf 16443138213) (lf 16443138213)) (node (lf 1843423) (lf 1135012667535654956) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 122605479067668) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361555) (lf 107214062026798) (lf 8117306064141126238228) (lf 10537361555)) (node (lf 11806208975238511067168) (lf 927833892416241688) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 66528037642343) (lf 8855274924974350483510) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 122606955462698) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 122609103093828) (lf 4630585349)) (node (lf 319523) (lf 12886237248) (lf 93463052156970) (lf 319523)) (node (lf 8043744303020015894674) (lf 7896071240443822080028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255348851) (lf 136355548954736) (lf 8255348851) (lf 8255348851))) (node (node (lf 85771571798154) (lf 3342697) (lf 1099008064269221996) (lf 85771571798154)) (node (lf 11068532857727317475340) (lf 756690508969115664) (lf 129749620391992) (lf 11068532857727317475340)) (node (lf 104576584825607806998102042) (lf 16912810108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440393785) (lf 129755190755336) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86321931657363) (lf 981891930814890000) (lf 738667308461096972) (lf 86321931657363)) (node (lf 135801968418983) (lf 105562780467216) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 1080980466318344236) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 122605479460884) (lf 2105591) (lf 2105591))) (node (node (lf 10477894764999764770828) (lf 95668450738220) (lf 81370840170516) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 1116976278525018136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 8855401025763917086774) (lf 16040960235) (lf 16040960235)) (node (lf 3195157) (lf 14965735472) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 122609103093830) (lf 2617368583)) (node (lf 1368103) (lf 14630469667) (lf 97860293378096) (lf 1368103)) (node (lf 12544308438262509879316) (lf 8855392004271011168284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16309182643) (lf 9150666041026793046100) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 3309941) (lf 90163174998024) (lf 11745222795)) (node (lf 1071961176664227982) (lf 837761899331797008) (lf 134148204068932) (lf 1071961176664227982)) (node (lf 68725987057755) (lf 954858784151683116) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 105012756152332) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659603) (lf 878307490654584856) (lf 76969572433932) (lf 5838659603)) (node (lf 67623924949035) (lf 9298086833846011674640) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 7822239238048180518958) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 105014366863396) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 113262784528428) (lf 8117513229723985657876) (lf 270363)) (node (lf 12175328519691862294538) (lf 119856968712216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314407980) (lf 8855401027962940342330) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440927) (lf 12818645040) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006739467) (lf 3359063) (lf 990902975072010314) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 1080977173353726030) (lf 4698177584) (lf 8486322021408760414342)) (node (lf 12617996332616565440534) (lf 837765199477293102) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114419) (lf 122609640030271) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 3539325) (lf 120952453464072) (lf 1204243)) (node (lf 63225610002451) (lf 963849490866208784) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733455517) (lf 864793387331960876) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558109) (lf 122604942589964) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 31337759285257) (lf 864776894657355804) (lf 990868890010025996) (lf 31337759285257)) (node (lf 1581213) (lf 9298239956233342550032) (lf 1581213) (lf 1581213)) (node (lf 6778560549) (lf 131953073193006) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 1062972118612672548) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 138551552344108) (lf 90163711967268) (lf 1269903)) (node (lf 13893197967) (lf 819747501627588636) (lf 13893197967) (lf 13893197967)) (node (lf 7449960527) (lf 9298086860234290741312) (lf 7449960527) (lf 7449960527)) (node (lf 3260715) (lf 990889780932476978) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 14966128696) (lf 1335431)) (node (lf 10805813401) (lf 981891933365026870) (lf 1062939679261524004) (lf 10805813401)) (node (lf 102158438020455122562727954) (lf 7084333436405832597532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695729) (lf 136353669906516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944059559941) (lf 3514795) (lf 122610311299164) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 684626311150501904) (lf 1099008059235991600) (lf 1053944578863022218)) (node (lf 1843353) (lf 954868685393788992) (lf 1843353) (lf 1843353)) (node (lf 7986667575) (lf 6375899144) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 878297594512916496) (lf 6272559594774731063308) (lf 1220629)) (node (lf 2007189) (lf 7896026197850478526480) (lf 2007189) (lf 2007189)) (node (lf 1843297) (lf 14630469676) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 105013293137940) (lf 16980484317) (lf 16980484317))) (node (node (lf 12550627475) (lf 1376419) (lf 765693304271880212) (lf 12550627475)) (node (lf 140750441922720) (lf 1134999475275661336) (lf 140750441922720) (lf 140750441922720)) (node (lf 1621357445551800420) (lf 8043645207327418089526) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293449) (lf 105014769532970) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 120952655151172) (lf 2483200005)) (node (lf 1368227) (lf 1008913531800387648) (lf 1062942977795948586) (lf 1368227)) (node (lf 1744981) (lf 9150449837458353291292) (lf 1744981) (lf 1744981)) (node (lf 7986896947) (lf 8265096221399022469198) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973579) (lf 3211631) (lf 765688905285599240) (lf 1140973579)) (node (lf 25841409253391) (lf 6862891436130552741904) (lf 1062970465587003448) (lf 25841409253391)) (node (lf 121510733373595) (lf 1117009267095699540) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 134155384815624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537345173) (lf 1080971122617221136) (lf 738667311682322444) (lf 10537345173)) (node (lf 1107989974220161174) (lf 8043645186436697161744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876579) (lf 1117010363385823276) (lf 876579) (lf 876579)) (node (lf 2056439) (lf 1098983322371915796) (lf 2056439) (lf 2056439))) (node (node (lf 10478164980977407000588) (lf 100060054863916) (lf 81368424316948) (lf 10478164980977407000588)) (node (lf 12027736550504854511682) (lf 95667712540696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 9150666024534118629430) (lf 16040943819) (lf 16040943819)) (node (lf 3375385) (lf 14965833776) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 120952655151174) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 15033983072) (lf 990889780730806320) (lf 10846928735012479320070)) (node (lf 134705007206611) (lf 95668786282540) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159701) (lf 8855446081551400173658) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 3408249) (lf 945846087204503560) (lf 1187857)) (node (lf 62125695688749) (lf 954855489643642896) (lf 1098999263142838342) (lf 62125695688749)) (node (lf 68725718605853) (lf 1135002771930857516) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 76972189843468) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 981891931351760920) (lf 76972793659404) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 9150539902853831098384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990819) (lf 7084387489496965791790) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 122606552924196) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 123158389325868) (lf 9003001981259928535060) (lf 221207)) (node (lf 981897982089117834) (lf 138548666662936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 8855446063959214129210) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178789) (lf 129757338239024) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2885804043) (lf 3490135) (lf 1062960575552520266) (lf 2885804043)) (node (lf 11342758052) (lf 1080980471888609364) (lf 6979878960) (lf 11342758052)) (node (lf 14430134423) (lf 1008901985317683246) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028069) (lf 105012755791880) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 3441023) (lf 945853783786012680) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 1134986279256424464) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053717661) (lf 1008908577555300396) (lf 139103053717661) (lf 139103053717661)) (node (lf 14020102025499227619436) (lf 1099000914021089292) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330428900450345598984) (lf 927848736091652124) (lf 9002920912068589207564) (lf 10330428900450345598984)) (node (lf 138551351525532) (lf 7084252369413516525592) (lf 138551351525532) (lf 138551351525532)) (node (lf 134156258156708) (lf 8043735274921919152174) (lf 134156258156708) (lf 134156258156708)) (node (lf 3187075) (lf 105014500917286) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 11678277678) (lf 90166933192740) (lf 1564823)) (node (lf 1695889) (lf 927833892684677148) (lf 1695889) (lf 1695889)) (node (lf 110620845065368920025317422) (lf 8855401031261475225664) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359023) (lf 1062954527366152242) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb421e4437875a10da138c23f04e1120628d848086770e3c19d433f871e0cfa186c24306190a8612082a087c30eac1f043e387560f8a21dc3ad0875134628c84d0899b146426644cb8a32132a267c519099d50c62bd9394a7a30eb49e853c984824f229a0c38f268150be07e93a185fa4e8409947cb8a1e149c44b88f10f960e140c59337037a02f404d80f4a85b05f4a15c8990f87238c3e142d584e209dc2c982d4a85312f410347d58faa07a2a13c041076950960999423a7620ed243fc89f10fd20664718818a843017c103541f8c0e18c2a0ec66f28370ed4a0cc84511ad505e07e93e2a82b1eec46b54138b2a1b2aa08c5dd0bbe1582a07c1a526550b3e3a882cf040d503606c80d70059502e27182110ea64bd40c381b927124fb21dac3a3076950262a9802104e9501e28787670a4d50163b384e3024e4fb49c493fe88730eb421c540389c64f6aa00c54501754ffe10793fd831606ea9fdc44b25914b2e229844b25954fe63af85132422103c441888511f623c444a88790a4e076423c53f78ebe138c9f693f5842222840dd87d190761f429edc21d27b548460ca86db081e12ca8cac2270309464e8ca920f23261114908452b8a1e14aa9f9c6030c0215829f8c38f02be0cea9f7c89911c3238c47053ed8a1e08442718526a7d74fac5c98347171d4fae1a58349190d4f9e9f38dfaa7d3083c9ed8cbaa7cf37fc2078e04a5a7477c969844925cd4f9639b873f0e414f8e1d1804102624ec41da44398cae10e2647cc8f17394f8694191bb08924a4a21cc11b08714f7e62784e31c654f763b5936f279e15829edc50f0ece149c9bb839aa7b307ac0fa81848ff720b43fd4c8f994e0d1464753d783e608040c253d5822210ea9e9c51b0a2e128a9e8c5190a3610d29e7c5950b261d4217ec23b05f9486e10f8184a32f0eb40888438a32b486c8ca8441232d486e227844924354dbe3b5936ea79b0eb421c53cb8b0e01542d0806f263322d43cfc8930f3d1ffe98c87fe8b1f030c162432d8b1e18fc196854304ca1e4445553c98b8e026414f42d787220b5a9e3c5690b414f1616993c38c1e182c2b043b187460ec29e0c23900f60a421cfc779073d4efe2b483b4a77b08f419f8278a77738ac71c84d71c614ee63ab8700a76f00f41db53b58472021c14843b78ade0eda422c89310891eee44987baa7670e8c0da933d26ce4ec642387bd905a1ef29d7d3af08a2111488953afa222112c88b53ad8bea0e2417280c305854eae47788f111894ea62fa85cf0c4d4e9e3ad83988a53143c3b18528a74b0e8c2b783b2a74715c42d7823900f6093c14787f50fbd4e8640687b4a73f09543b48750901b23a440647959a42173c71a47938a1e21dc43d87950f262254430852903b60fca9cec11b08790cc61c38330a73700dc1d9806b27331e6441f537587064dd29cbc03707654e5602380baa727023c1ef53918a3605940168197040d4e3e417938d91f61ffa9c5c50f0a5206e49c4c897270f23c43e542558dbe1b742b040bb847a095205bc0b7002602ea13ac23f04e94e1604783e0a7070e2c3b9839ea7030e2c1cf537f831a12d29bec08f07c54dee372842709994de62dd85e4a6ef20dc44ec89f11394dd610e839ca6e70114085802ca6e31b6c0ca835ea6df18043a8536d84620e7a9b5c0d3045a03d29b4c4a71c454d262a193490bb14d9e22980fd02654d962b5824ca6c7164402e83c4a6c301b49afc7e10f3323ac3cc535d80aa05bc037535b846a1f7c12653598ed61c829abc8bb0fc54d5643b88fb0f7d4d4e37d85d8a6a31dfc41e534f8e3e179a9a6c2a304954d2e38f837ea69322e447488a2849f08d401d82b5049d4d1e1d993458bb24d0e42088bb91b622ea3c4c78911aa19c29a0c6af02d60cfa42ac85511d220f299fc85511d21f7a99ec5730082114c1db533b88964ce607f8132a66f08440f485270fa623ec44a53358fca1ee646087b8a66712d40f4888511e21f52998c7c5113e2392997c1ef03da0b5c3a38340a65b181c16b532b8dc21332993c08d0161176e1d593268baf176c29a85d6a65316b42ec53278b8e02641f05325863a471a98fc31d061e46f2086c007000a4c7a085c10d0216081a98ac80d11d223423f5d3150fd54c8e1c882d4a643147430883f8a63f18ec17e47f382be06123c8c7910fe54c763f888519126214298dc7330c5223e498cc8fb1185212647488548eff1dfc424531790924c5647488ac8feb23a43fa531382c2081a410c791104121be3c4886e915f161c1e1484b8b421e0e3c188ae90231e24408480f8f06212a3f6c7ed11d6203a988c037006a47e242dc8eb0fd90b461c882d08f1b1e3442d530f863646b2986c8e90fd51ebe2c485a08bd7226c0b4c8cb0f5d05960b281690059179e2f585470bcd4c2e0b3816300594c260ae815b00594c1e370819d09994c1641188fb11d90e6e1c1839aa607454c8a482b5247d454e15882af0546454a8f3d13524020ab48f35301847e0b2414c5223a446480c1599142a5ff0ad41589162a5fb159c35f8668a5f708fc010855304f1092e11a824aa5f3296c2078a54a5ef4bdc521892b05ca27f297bd2f7141a0b8449f52f785c60bb448f52f58e7a1cec88ec05f00c2081a865d2f5219600c401a911ca1974bd4865803b21754bd60198039007e42f2979c21d0731) (ReplayFast.packedGroup 6 0x19443a854d18bfa0b0aa65c24d29964f1aa67c2ad0c4d53362d094cb8f061f82a64c63b1145531e3c687daa98b1d6c1cd54c381860b8407554c18eb250caa5fc18b0daa0d82a5ec5bd053552ee10e87670a554c4e28d9312a9730e6c38188d5106152de09e8137005952d6133834103fa4cb2a59c865115552c6454887b08f552be3bc93c4a95b14aca15817ea8831d8ca208528a9570b4416b860b053d52a60c581bd294f4e1c44b8524a94b0934a51c7e9108d52862f5852aa93f089ca48949d83fa0612a4dc39928ae05faa4ac4e52929526637584d0a92f049c0be549584220bac051852928b2226c0f0816901d5524e26884cf0846142a34ec69f02b211ea2fdc6d503160e1427287590422143c44a889710464e1c46a836106be06ec0de87030e024d4c03d85af0c7603f42ea88b90fea2034451828f05fa1a742fd88a6a923089c07a548f82be0cfaa32c5f328c9523602280b2a8e30e6ca3880ea86171b9c0cf830b06d1522e3e687c302f923de38187d18fa223daa44c195290f1b6c1b0548582be0d02a41c29d06d152060ce84cea8ff15c415a824f28d74d5c2ec5459842251aaa2ac21f02820752482d4590c4d230e36a89050bea0a24461938d104651541614725834e1bac267462b824e06ea312c62b0e4a1892a3ec211286551ee1079472a8f351b4a3bc83728eb227429554738eca0e6aa38c7b1106d51be0699322a8db1d9c1cd546b8a524e240de5469913a2012a33c0d3289d519606283f0a8c7062c0de5461811e02e2a2fc1bd28bb4e24a19545b8dc2133a467c839119d1f069c387c0a8b3514429554578f8a20daa2ac1e106c1514e0c686d3081e12caa28c89d1199513e3039322a89b1844991544b8bfa0b12a24c86f1085511e36984b2a88b21ec23c5443a8665106381943f91aa225aa1ec5290bd603b2a1dc38b073d50e641b889d280d50de42287da8ff71fec3ee5435914e2252a0ec78f11294fe61119380a7bb1e2c3ed53c584524e029dfc1e911554ece07586270f66233a9d4c573283923a636988e8a74f47e42b99202a7471d649cdc4e528654e5e22391aca717430487d82ad21cd4dfe2e780a322c14dbe4648626a6db181c169536786c24d9641588a0a6a71c042b687028f9708443e5534d847e4f729a3c57326b50b3e1c882cea66f143c99b532f87464d1a16ac23f05a94c7e34a93f8865b08dc19652f387224f12908c2112715323e1d1939a8a4f1d7c29349058eae4ea2481c56d26a52406288921091ff00dc9df46df8dbe4dba2c7c3890b1d23f69f58c8e91f70e0c9d343b787460eda478c2b5274523be1d1939691d701049d948e98a224dfa471c1f1265d236e3ba936c915f0e9445748cb846a4d9244fc04126cd224e2b5934c91130c6c98f4247846a091a1cec38307390b0e1c482c2852308e4148428f84720a3a1ecc3a707b10efe1d283be878b0e941e24333870e0cca132c23704c9098611b826084c708dc131425f846e097a162c38905890f561d383d4866b0e1c19a42c787120b1a126c2350499092611a824885ff08ec17f42fb84760bea41dc38325e50e661c18398872f0e0c1cb43b387460eca1d7c3a3075d10761d4841c87830e941e043c3874a0f0a1e3c3a5078d10661d4841888430ea4210441b8752106a25ac51109690fc628a83f08faf20ec3eb4839907620e2415c83b1055207641d881c900f20ec40347c790761f1a3d9c83b0f6507a644f81e88f9f227c3e74865913e2192416c89f11111ec644f87b08f8b227c3e2400f905a003a3f4c82d0fd11ea641687a88f4320b43d04815905a20523c5c8930f151e9e44987a690e3224c43848c991962322431c8cb10c5200e465880290eb238c43a487b91c621ea46ac8f111dd2216478888490e723c4439482591e22092453c8fb114d1e3e47d878e910723ec441487791f621da42fc8fb10bd208e47d8822902f23ec40b48c191822352448c8c11121207e460881e911f236c447485791b6215a405c8db10151e9646d87a48bff23ac2ff48a391d2228a3bec8e90ef921a647488688e67240439948f9920a1cca45fc8fd0e6522ae4818732915323fc39948a791f21cca2ffc8bf0bfd150e4538542914b22942a148a39146150a3eec8ab0a851f6e454854283d31f6c0f447d98fb207a23ebc7dd03d11f4e3eb81e88f1f1f4c0f4400f8f1e003a3c5c78b001d1e1e3c3800e8f0b1e1400747818f02003a3bec77d001d0d761c2835c86bf0e141af4361870a0d8225bc511096d12ce28884b288eb144c23a44798a2611e223bc51308ed11ee289847a87df14541f743f38a2a0fca1e9c3a707a50f5e1d383d687a30e9c1e8441f8752107aa19c50f0a4d148e28785228a4b143c292540f8a32503aa03c21d280d4cae28c932a873f08c41cf53d5875a4f52294c21b0a514dd63b39374a76b16d49da539387564e4a9cec65727394df61d5937ca67b0e8c99e424f8ae2093a9b8c38526e14e161d59384a6c70e949b1537b8a324dea996c39126594c1e27c930685a70e4416942d987220b621fcc51d07f10a661208298853b090414e429b84820a6a264c51909910f961d583e487bf0eac1ef43dd87560f7219ec38f06790d061c7834086870e3c1a14435875a10d21b4c38d06d109de11f827684e708fc1394279847e09e214fc241053d4c060489300887b)) (q (ReplayFast.packedGroup 6 0xefa7c1c0431eff092c7bec7e7108a0eca747c4b926f92e367bf8f7d178e3d0c01f811f2b7a07fc0f883911d1e0614140959717193df67c181771d1d3b365e38f43071a0e2cacd8f7d05560aa47c68ecd0e3e56260e9837e9eff2f1c7a18f7f2b11570642283b4ab7f1c741bf55bd87163dfc68355bb88a60ed2adcc7e5118219aa5dec38f07220e2c6aa834917793dfe5e38f431efe566e5e38f432b6656acacd55b78c961a3a08dc38d071e046c32b830c9eff3df41518f7e9f17382c1a48da29f03201c47c4bc7978e0c6c7824bc7863a2f1c7c58f8f0ace3e3c7c18f850082114cad4830f1f01372618e86ca978f047c6e495b31efa3e0c0ff838d03e20e441c58e8f030a05dc5e38bbd05122e9aad9c38d0722568a6e4cf83071a1cf43a5839107163b3418e8f8f2b6656dc7c586cb0d7e37246b782891efa56ac7c682b31efd56de7c58ecd06363c1401c831d1f1e0c3c7c08f830ace56a42298f84ab6b05dc9e555b386360c747c78f8303fe07c4ad98f8b0d7e56bc0c28bb6ab670c7439e874b0d9556c60bb8a9eab5f0e3c1c595ad9a2a0d1467955ab871a0e44a5e55a98c7603f4ad482fd102620343dd88d102620d2c33755a9868e0d1409894150cdd569e30f85d4ab4b01ec05555a3811a0a6299ac131266a232aad0c58700aa0f12acfc131266a0932acec587278d566e7c682b51d99566631d866eab2f1f9c3cf807305c23dfaa94c5f52a5156561c286d5114d564e40b882eab231d9410c82ed28e1528ea51824aab1f090411f82d2ab1b1ddc9e246558ee218c2328c6550ca1562e36a8702ab1300fc12355878e6e1d1c31855858d2a055423d55838eb20844a8c93a2aa4b086c06295250a55560601a85752aff01bc9af824caafb014c01b806f2af74e641d8556f82aa1d7cab6c2172ad305f43e188990a55546e3ac951aaacb033c068802caa97062c36a835ea9c71ce497a82d6a817086ca714c0b8d3e05641994c03845a4e0a5fcc36d29552e4614494be873f08b4069839f26461ce49c048c589ca06f235cc1550d2a11e21cfc6b92ad20e2c1cf8cb08d7308b4aa5840701a64dac046956f2ad20a1c120809b06f24e0439d837706d60a7c2a785590d722fe44628b9118162fcc2e78c0697f355945cf85cf17352e4697a818700221d4cab5811f028a502c90884e519811ae635c8211045a0dac9c087532a9655a49b5809b06f22fe45cf8b9117ff139447b4bf9a6d60234ab4822d01a655bc9c0836b053e153c2ac83770e7655b4462c38b26e61fcc13b46b9a6d60234ab4822d27020dac14f9383080e151c9ca85bd27920ddc39a87532a96143c1438379181255ec6058bf917e6301c1c286d518062314abe957f17fe1ae42f988beaaff08b41bb9569080e301c9c087532afa18842f98bfeaafb0dac9e480d326d60234ab782cb07f1300e36a882511aa0d843819543030e134c2678c02aaf7037c961920d220e00d4465935f00e538b626b8e2caaf3085cabb481ba8ea206aab9d3652865552eab983772a9555de29595612aeb20744505573845a1d4c9c0554b842e55a4143837906d614ac44a88232a9555c6985802d06060cfaab7c36b295555b600880b8a6e702341209372aad34dac1bb9568aad74c240c25569811a02e40238284aacf08440c684d928bd55461a49550a6cf1b540c59366aacb2e945be8bb92ac7062c10893a30daa4d9aab0c34902a61a5c19947958f2a38c2aafd3c90482134404a81a1053e1564016555d8b9e1c1aaadc16b09012e2626b8b88aab31b4ca215557842e05faaaac6950d85554e0a9815519d555460a995488233046408a8206aa9f326466494bf180d521e0c69486a43b0acc90e554d836a304aaa5ccb7192a52fc5fe4dab82a605546d555498ebe52b610b94ac9bb71b543698ddaaa8f004400d80b8aa8b037c05b55438ec6173c36984d70e0555061548f48aa1f0564a87553f85125222a9ec08d2a7716f414e546d843a51b2a9cc0c5041a54de9d185eb01d55366a6c80eaa943086ca5080ecaa6b143c0aa941d0a5554ce0298264aa271844a89553185a207f41a1552f8b8a0a7aa96c40b2a57513406d861127920fe2a94c2e50c4d522ea4581c0aa0f541c0dd55279c661394627552587e2548e431889aaa43138410b951aaa3f13849b7551d85d631c2a8dd4332a3350fc38054438eb2510aa8bd40d05ad54561d683ab0995544e06d82d6aa230a249d6550f8d3e0cc23e0c7c1036d4ece3ab820d0b9e028c9d9550d8fae219a6eec6d50da63772a85d3812a131cdc39c94fcaa0f1f3c4145505904a2002a81c5f504ae163a47bc18b0daa23dc0de536f8b9e0bac3ac85292882226c395936eaa031f4438054ff870a208c3c7835f029a0bcc19f48a58f062292a7dc26705a60b443a394faa98f0fcc1f88587298e0f5aa7ec26705ae53ee0fe8340a9f3063c1af544d81b65132a7bc0a929eb1ea442354f38522014ca78c78b0ff153be2d094ed8f0620faa75c87b113153a64428896a9cf0e6c0de94e58f9e20daa71c0c501d55386a5183b4a9bf03149d954dd90ee22542955391815e4e423c3c151029e0bf440887868333065c0cc802ca9b7095c14154d982d21f62a6bc2570681533e2fa80c3112a226c9c6816911924eb4a6780eaa9ab02ac2ec88bd8f5222f2354c6a90ea1534e2fe83f08ca3) (ReplayFast.packedGroup 6 0xdcaf0901d1de6418c758805500da01bc06f8177016e073479955e38a9e17a2779cfd71d6207fc10181f1071e0e2c77980f5054a039c5778aeb068a2a7c18d8184abc33ac4aeac0370f42532e42383b2a1670e341c783911e0b0a6c78282989eb73d6c8218573063a42ca7b7c79f1d453d6e2b485670fff0c74827463f8c7e1ffc2b585691ead1ffe82185771edd18fe5c68f5b0c7e1ffc821533198be0b8463247ffa03a010c831873d0e9609343f3879f1d6201540378e9102de3ccc3ff831f0d951ffe80e838f07160a1447e463f971a3d6c31f873d0e961ffc35986cb0d0657541c783912662160485654178a9e1782998c04329951ffe5c68f5b0c7e505c99887feabbf218c43e47ff8ffe0924ad58f9905463eea3ffd02b0b0e1f843c1859f0fc21e0c81585870b421f9c3cf87df0efe40ac2c385cb07220e2c35d8e9d006a015403683c30be61ffc7dd82eb05da3342aebc6150bc9505e5c68f5b0c7e505c21f95d72bbb010ca5255d7a09e1a34aead02b0b0e57543f087830b3e18542f355d5849a00d474e5417971a3d6ca0b88b70fd20934021803f209e0c7c78c5417a82e40ac2c3859f171a18fc82786150e3654a62bc868f0aae1782a0bcb8d266339c47ad50938a8a153c2f2410f871a0e3c087830ca0670554aaa8ffba66205f23ffc2e52a521ffc2c74f5b8c7e3d5c7fd8f6f2066505c7ad858707220e2caeb8f010082424c42387a12baa3dac227859f1d123d2402a806d05da0b946b455db8e361782aeac63f1eae3fec7b79033282e3d6c2c395d51ef215e438c868f0aae1784aecc6150b3d57567ab8f6f282e57547ad55d79eae3dbca0b8f5b063e3de4aeacf532ba31afcace55cd863e3de2abfc5bb2709505e45a884511de3a22856c28504e5424e02083b5211b1124229844f1eca3de47b5864b20b315e438c868ea0673d6c744858700aa10fc1d188ff107a1dfc1e183e7107e1e0c42387a1006e01b42cf80df0c2a124c2054fff918219ba7fdc6b31eb63dbc39e874b1ea61b2c7448037279605dc18f8f009f0712e421a4f7d88a6505a75bc0431ffe0932751c05500dd3a6675e86bf1d313a4601f81772afd1d16073806c8c7f18fc81590431eae41242c38e9d006a575c126463f8c7e3df431d8e911d6e3d6cae890691d463e0c3a285af2baa3e7a75bce911ff63dd4ae88eb69fff1f843c1959c9ff73a4431d8e711d1200dc736858704760e8c1c090331ec257547a285af114620f49d24f7d8c7e3df47b78ffb0086046c83f908c9efb3df47ad8fed20d2010c08d9059088e09343f38845076d3df67ff811b1efa3dd4849804320ff111ca524f7d8236161c1d1838d071e0e447388f650c72111c7be82790a9e15441868023021e0a847808f45008208e42d7943707693df61d1838d071e0e44026801b003a0c34744855711fe0a8441e8f45047241fa738c0431efa093231fc38d071e18fc8568fff1ce20074186864d209e3af47bc803720720932738cfff1ce25732aebc7e10f06167cae7c61f1f753ce602a817700dd39c61c6838f072209e42a8830d021e046c7388f7521263ce402188cb29c31124a704e71871a0e3c1c882790aa20c340878581023639c47b28f01089201041da883f0f06167c30f8f489fff3f9c7f68f4f1ffe010c46585870fc21e0c2cf861f1f61573682783131fcd42b685983131ff518fe31f90431d233a447b74fc5811a0a82748c043215a3f5c1588f7e916301ec054463f8c7e22c474e8eb71d463a443a2c0431b2a1d147e255cb907a0eca748d5d500863a441558f7eab93574c7da4f8380860e8c6ca823b2b9a1f72751c3c90e8a3e0a6cac5871d451d163a2838d0e9e0e3c1c88d950a9e172413c801b053136561c6839105620aac14d8f9091631d3c39e839107163d6c7ba85870c623d2430f859f116222ec6ca8f610b5a37b46bb82db0ba93656aea8f450b5e0a9c2ea42f78b5e0e8c11d838d071e021c1d9883d11461df417c82f71b2918fe31f902b1eb639c602195cf076518fe1c08e711eae39b47ba90330c7e3d82819c0370b0e01541d2823b0b5a0ecc41e8847107e1dfc45187a12b9118fe01b8e6d0b0e01541d2823b070257547a285af206622d43ed859f0b421914321863f0eba185c455887f076620f4423877f0f420f1435c806ea0731f9c819c84511dd39c62c38055074a08ec3a2874f04060e040fc80352ba239c482488cb2b961f7c3f387e11f321dfc3cf87832baa0f14036859f07f240cc23780df0c2a16b4451840b0c661914249852d2072133c21a55d5871a0e442e3809905413f1612587e11f8a1e0cae9c61f0b3d574602188ef2b9f211cae6c7e91195572e2c38055047616bc155824b0fbe1f9c3f0877f11461e7cae4c783115e0f1432286430c7e01bc2cf85a10be61ae43ae95c790fe22aaae2d3cd2131570e01a88caa0ff161c1d2877f114622bc2da85af07ce0f8483f55bd8b5e228aa66cbdd26af36c41a283491bdd4cd62b594cd11953e3e28a80cd03d12a8e5518347154d3e2607e93349f0b00fc0bb93349e870f741ef8f058a9e006c13c4ecd8b764df25c6cb8d1f092f1e2b8824b26ae4ca25c6cecd1f122e347828bc7089a3e3a5e3cbc71e86566e0218577294b52941da4ecd978e3d0c7668f852b2f15dc7c14f8f863e3e3a7c6c07d0fce1e9c05543bf8b0e))) (q (q (ReplayFast.packedGroup 6 0xd5402685890aee010c78a8327049a1f7c98682fb04c10d562bb8043089e114c12687df261a0d540e9804d0b124064193858d04c10d560268577008609343f188bb071a0e3c1c5837f0dda205438e871b2032428419382ab0b5e174c6708ce3181e187c30e835510e3083ca73481587160e341bf86ed21521c7c85b82ab0b5e174c30f8fe08d7b56cc1c6838b1e0e113c2298fa31f5a1ade0e995be870304241c0458d85763f421c0c645083d0d5e7c788aa869b56cc7cc42fb85763c2a15fc7610d860e74140c83911cd097e17f88150fb901a60878f5700d23d4a080d41b0ce1015e11b807f00ae003a034cec7050201a41c6838b02023c04227901082030e341c581cd06fd01a637681011eca0df4034831f0d062e32034c069087e3d3c02683271ef20c8c2b9863b0cd6011408888d9029620840b7834e8203111c2208f790e3a3daa034cf4f009a0c9c034816f06962ef41c7838b071a364cad98ce305123d12034c6b3171a21c47ba856f1e9e01341d18e6d063e3de431d844d0d7a1adc7b581cf1d123a0c02995b31e8a16bc080954500d104060268327046e1e5c3ce930d101a228c40f825f05fa16341a6810105f6013415f8381071e0d541ab82891156303c10781e8971f151c2ab868e971b10fc780844908a6113c7b28f791ed61c743258f4f009a0c9c12b838f07221a3c2a38fc11e8a3d2413e82bb18e921c6359843f10e242347804871871a0e2c18f8f79089a3dac0e7934a85033d3c0268327050214dc2b785731eea3de41c6838b0e360dfc18f81a91e0203f402093a085033d3c02683271d8e0e3c1c58b8d1e020a040b788711b360d2c18f8f4f009a0c9c0228f790c7619bc0e688d10296203407b82fc90e33d3c5c68f01050211a47bc887108ba3d92438c63b009a0c9c1c7838b02120bf4409880d10e2234420f86710cde0d2c0a484671856137c7b54281850200140058e89076a4e6403742819e023a0cae6804d064e18ec1404b8d823e3d3c026832704ae07fc0f8838f1d12061413d8177171d1f26130853b05f90a0617e95c11025043e140830f021e0c4c7bc410f8502046c1878f650c723e7c7638f57088e2e340878f01071a0e3c18680f71ec219bc0208f531f8a1ee409987c902613f16421933c9ec30104223941a971b046c7b284470c72155c2a4900d1eea2e3480a867111a221a420f84a526fa3d842538fc51ed540562ab85490dda17a25c6cb8d20294036806901586223c02806c11b1eca111c31c900d11ae19c4376838d07161bec808d5891ed54036422933c9fdb05dc9f14f9f85023e7c2b9830f1ead3e7e1408313061e3de2140c2810aee15d47cf47c984161f227f2c5af0ba93cfe021824c9e53006c05a42818502010c188811b1fca3ca4189907f1e7d3f961408043023609343f388452b765774224831321313f1638f85e88f93196c08d82f3071a0e3c1c583490696364c6cd818b08da134c0de87c910460d7caa586370ce10a0614090429f830e341c88fc49f2b111c80a428186220a02754c6bf0cdd0a067ca8043048a3aa44658f150fc21e0c026858904ae07fc0f8838f0716061414093eb278d3aa67ca8043009a232c08d94e1202a3aa40298e909f2b3e54465803f06223c627cacf951d393e7e189904e9f2b1f7c9868edd009a162402982631f2a41247cf8f991f4f0aec7dd4f9f871a0e442de8fc49f2b01342c487e10f063e54ae7859c9f2b0914026825703fe07c41c7838b1f2a413c18c8281030a4fac8034f958d7e401a481c5af12053d6e25383d69e67008c1864f1f8156137c9944ee385ba0b9c6b64ebd8b0e167a758c64b27993a661a28aea9d07010c01b8e889b2b073405c4b8d81fa03fc7a7811b1ec918fe01b83b5273201b2026cb8d009a18fa427c45b27991ffe42887da8ff71e24427474b8b6a1fec9da474583164fda32fc037108e20fc3d0878300de0d249e342f78f4201ba026ceb11eb601348158e9d05ee22d43cf8fbb200e1d2c019831b1e310bde8158587200e3d6c2d086bf0ffd0136859838d071e0e4432f8d95006e3a0c026900d1f2a1d142c3805500da037c05a80b70036008c0478279202215142a78551061a3f9417b902306fa17a2026c65f1b2a3a0c01b83a321660e341c783911d321d2c7cf82391d7a01bc039804d01be039c13c8ee30aa2160405a831d0046023c837830d20a61afc7f685b5278e18ec4524ebd82ee3c7a3a5c73d0e960154751806d1b9205bc1c7838b1d7a56bc779c3490696338a75ec39107160b9c16e8bbd1add3a6601b8fc11d4605dc18d8f0a9d0709447414745a01a3ed476b80550e893a0e1c7839104e200447794d95863a3af474c8f331b2a4f1c45a8845076a114c7414f3380823a0e18d8e829de70e3c1c8940104e5197e3d088b70cbe00dc0208d951d060c8474c93c68cbf42cc779831d0f42211c1da865f20de114c78fc31b1e3d197e3d08847076a197c21f88b70f2e1dfc1d185872b3a167c35f8e990c2a3eb47f080550472187c1e28fa708de418c2f285b5010e155c451877d082203dcae2465f916e0e8c813900d1f2a3ccc2c3959d0472167c32f86150fba41a62d385e4a0c7161cace859f0d7e18549bc90849de70e3c1c88ef29f4f42dcae890689e67408c80685872b913ac67ad8eb120853bce2a2825304e53ac68598fa71d62) (ReplayFast.packedGroup 6 0x18e40d68573076a210c46080cb02de3cdc44386b30ce21f4caa2909e910f42d402b8639035a15cc1da8843118219a43e98f370dda427c28b851908ce14023e9c4a70df64df483e4057835a42d42b983b51086230441e880d108e032c73d851b0a1a146484883ad273a3ff402b8be71e6d015e31d87bd0ae60e8c44f80fd0ce219bc105818d1f4e0bfc17e84df0966054c443888b103220ac3eb956100ae52fa0d6d0b50ae60ed442188c1108e1ef441e880d0746032c73d851b0a32418c84883ad273a3ff411d863b2b12427c5f38f37113e03f4337820b035a0bf43e984e50ce11f4e28b851b0a1a146428e8e5b1c86056435c80c710f61f4aac4d0b51086230442387bd0ae6562437684590a3614641d6939d1ffa145c80685051e6e06a444f5589a16a146c28c83ad273a3ff4aadc63b0ce1551623393d2a82b055410b8759285a50ca831d0b50ae60ed441e88690c72107c07f8f3707020c447fe40cba0c641f4a0a85ad208e032c84f955b2122129c22095892a8a42d431c841f001a00141eb95af90aa0edaaa2d55b2122032c84f906320fa129c8238441282a56241c08ffd2a8a0c6479b55898b5a21b4437885710860f5c00183b6aa8b411c065909f2ab642442209415008203fcaa2555b8196427ca0a90470a3614641d6939d1ffa2f9c79b8041089e03f4aa2cbbd076d2f9e22e900c81972f9c065546b80a61df29a2c453088e4d1479b40cb8a2e146428180cb0a32145c281850109a65054823856f20c641f42d685cb00fa00f4a3582b303a20dec79b90431c364f6c6f2553386423dca3c4c7891085528e2a295e2a82b2f9c28d8519294642441d6939d201a10dc9e890151ffa3cdc07b8633216a505484f8451208e53462b993e2a82b145c28c94d10a02140c82386ed035215cc3389415113d528e85894a31f8a427aa51d4a321624064a99909ea033145c28c9018aa67418c83e84a729ce110482354e78a323862a70c4a7088238625f3c49917cd537e38c85170a3211ac28054d58dda3bfaa68c453208d52e638f8506a947418c83e90b5208e11343a18f529fb33f647b95063a0c64ed48484903855a240a9dac51b0a3214741ef83dd0046155c21e4bbd977a211a831c5190a3a418c9c98ef6a0c7418c79b831b276a3dcaa35c6ed216206a4a6a53b597ce418c79b813f2769508e3d387e70495500628c851d0132171c1f253b59fea42c482383a90a2e14649da843f0882111c84f90b527831c7428253b580760ad42b894a3276d418e831937d9fea42c2831d37d208e00e407f83a90892418c9db537d8a2e14640d481b5213e4df485a93a18e3a141a9bec1b5213e06a4225937d211a411a9bec5170a324de6376850688e311cc23883eb07d24efa9a2d00d21212f9e28c8be70a2e4d1437685070352140421f846708b2119479b9047212242d4020857301fe508c096534597ce4de45ef871d08ce4d1479b537997ce145c28c850306fa1402065c1d31ded031e06380cb0ef94d2e47086c4a68b10fc85a90470a3614640208573267a211c42187bd118204c433880f701fe18cc21e9090a653129c85bd39320f942ce28d85191f813f661578fd8a14304c4a0a867097cf427c5f3837d21421464854cbd709b22e02850c51717b12fbe19f8341060a09bc2b04be7a13e145c5f38bd917d7135c5ef4be78a322f5a5c1cb8317de2f9c2728bea97df136426f8beea11b146428e939307ba176c7fa8ef70b4e3ea485882ad20ce0e942b79345276d421606694d0a0ff146428b906f83a2140a831d3b10259414e1ee907ca09f145c28d8e24a087114c22490b5202a4242815c7630a52408ea2886288f0b1e943c25011908e1e848088ea2a03b0aec13148b3918222ca76dcedb1ded406638c8500a01b146c28c900ca02b192c9e8500d822210da7e0c3ad27393bfe0e885049db740342b483b3108e20fc3f487831f823b6c35f8eff063a09347655011907e1e0c42387a1107a1dfc2c38e8900aa167c03685f305d6084ca6f500d80860104765831b1d893fd628c851d1fa316ec1ee4fc58a2e146438f85009f835674773410d8ae6234446b880d108a04341da4fad8eb61b4ca5c4fa78c861b5417f4fa3847e08f413e4b898a1e1384332852727de1b0a5c1cb8317122e127cfc3af1ef353b42cf484f8232213a7bac05d04c53d6e03e8f5a9ed714f420f4f53881a134c7a94f6586c60a7a7b0c6e109913d4e26484a71c313d3e2de85e89e8b16f42f24f3f8ad6092a78ac5bb07c13c462e383e29e0f0ea408380790ef93c06280819d0a153b5e280850b1d8f06742684ec18b12014c1314e898b0e01541e14e838b5e0ab49e04e7f8b1254ca736c5870b41216e42d8780977b1ef40984b8d8d5e556a46cc023017116362bb8f3e85f71d841cc82810d850986034810f009a0bec7f38edd1e3256cc01f80fd1f3216347d38260902b008c05a47c98aea18ec12682fd101a1f7a130c7c90fbe093429b853305fa1fb413047c9a61a20343e4458d821e3f9c0268327200d0bee034810f009a010c2bb82fb1daa3b0407e858d1dad1af6a6286b78f1e20ba2c6c327049a1f7c986880d05fa14ec13280531cfd0bee1c6838b2b360bec788844f08a63fd435b900286ab0aac2d7946b04990beeacd86bd05f61af40268257071e0e447eb82bb203a09f41938c7485f7)) (q (ReplayFast.packedGroup 6 0x17dc73a85170a1a386c24b8e330d6a1aec78f88aa9ea712645ec4f378bee1b6401e856908820ed442188c10a7a135c33486b50d76229c45588951e3e076c2954f1f90ca0fc277fc41707761df2737c86d077a161401e80570ad211041da883d10d229ec7379005062a3dec42387e9007a232a737c53d077a21b42c28441007a015c2b483b5107a21a4253841f0832002c42188c10cde15a41da88470f421afc737816f00de3a6a737c6bf10df145c28c8e292ade2f5a42cc0c52941161602b903720a2161435f900a8f1b161c8174585a0a22f9c81e84430c72015c2b38e6f0a1a3bfc7ac82350b0a14e437bc66f0de3212c46945858886129c31c8567074e3d6c42c878d118221bc3ed86690832107c2c185850b0e1bc437b815729613bfe2b38eff062a3faa77fc4430c7229ec43488d10cdd29365f3908a90db0ef44368a4d087e015c1de90ab0ace150482083b5107e1e0c75790611def015428b851d0c7e167c62ac0df0c2a102a436c86d149b00f4820486da0f201f41d390ab00ae403484585670a3614648208eaf088e23bc70b8e19149a3bdc41e4641855e3f522a0c58720c10ef602b886d18aa15041de864120813bde20b877d20c201547574641807a015c2b49015211601f41d3851b0a3214743208e171c32383c52683b5082e20f43be83bb20c1392e42495ca8c83405484586410a36146468f840f1a3919061908f6d056a0aa485280cb1f490ef62a0807d202a1d0c77b8569007a3bfc32083b3108e21043d483bd212e15e460a80ab06423da415480811f41305628b851909ba3052320d0150c82392c84b4eff88823d4a77bd0150e86145c28c903d094e3d4c71484e11c5e1c6c8268d1f06420ad47ac4eb5807a02ac3d494ca9cf716f42f14e5ba8a2189a2a0d01520ea41e481b84410a82420c725c5170a32386470d84d70e3638822a0d01520ea41e481b84410a82346a1dec8570f4a0ef262ad015013607cc0fd85191e623c9c0ea8f2d094e392c62a84411e39392e7938f31202a3cb425387431ea6145c28c8c1589c638a2436c05708d23cc47938c15087e21b4781856b007638f43f38845076a3c72436c86d10d210fc18b8f1314f6116c796486d8fbe21b471ec56b1be700ec1254c1588d20c7478182af1e1d29ee253838090db0c747814641807a0ed441e8847108221243d483bd91760ef22a0c2b506423d8a1dec07d0b5a3d6c1eb83bd056a0c847b443bd80fa3c7a065c57901031c6c7a7405780ae032c77b864101023cdc1908fd88103411c0658ef7007a020421f805714f6427c22d9091077a15041da43bd8102015c1de80cb14f6116c84880ff213e411c77b843f0a6a14dc2b7841f216221b442b8f5b1fea41f253dc08108ca015a320c08100ae11943208a7b077a032c0f981fb0a32075460a4541908e1ef42a04a7b810211a402b46418102015c32084691e6d19060658ef70102015c0da8465213d15060658ef7208e00f4040843f036a4ce21ded04701963bdc01e8081087e015c22d846508d2424484f8f37094e06d483e94011fea3ea485882ad2b4a53d41db40cb8102015c232909f08b642440c9907d094e064c83e80cb20cd064e28c851d2725032e040843f00ae116c848904708d23cdc0208465213e0ec441e886901fe107c2a083a3108e0ef453683bb001e01d432085370a7a0e047fe80cb1cf6143404380851f52064c85885bd1ec9064e42088bb108622440c984eb09d2082c37c84708327085c0c9847094db146428e8e10877b146428e83bd216d12a636088e111510ef602b808108ca427c22d90910a3614649b441ad8a2e146438c85068103020482341738e3a1402040c057202a424428b85190102410c2208f37213e1c7477f408180ae05cc0408041008654cc79b41738aee3dcc18e80568103015c80a9091010203fc0848f3706323ff2040d4e7076a20f48338057202a424428b8519010205cc25484af213e41f484686ed0a0105ce0658a7b042e015c28b851b02de128c80f9015212239ec28681ad094e0fac29288951d6a05cc3c741ad8196085c434877f00ae405484883a91cf6143483e94011f5208e406381ad083a14ec1e283bd0c82016c99943bd80ae146c26b86831c9506b61d4841503590206065901f01023cdc0bb8eb483271d8c3ac85d08103015c80a90910a3a146c71e84150196055453683b5107a29ec8338217075239ec2868519023e020402c8055077a05ec45187bf0b4e1e3c25790528103047c065851d0a3638f40aa8a6d076a20f453d821700ae405484883a91cf614343be81931be605ec3df878f010201fc72d907c9be7147428d8e3d0196085c73d873b03e618fc05f95350ece4e046f94e4980ba16441e14a7b80ae145c28d901521220ea428c851d1c9a392471f8a7b082e105483381ad8a3214741dd83b90efa228c03a83cd0b4e0f9483e4057a08e42d402b843f2689015e85a805700823cdc5f390910c7200f477b80050ae6032c0b7873b0e92146428e86cb2a8a427c1d7883d10d24ca420f4057a16a15cc1da88431182015c31c81ad0cdd396ea008fa88fa7085ca198899112a1f0c441878f02fe12d404080e1014d06b606590b500ae06b408f840d02de1acc9e987d308d9221e9f786c48fa7145c31c8573076a210c46088470f7a146499d867103524de20d6d0b500ae) (q (ReplayFast.packedGroup 6 0x29400694011e1201d478184ab1e623c7480a8f2d075216bc07285650882040a255cf310b5e0ab42b2843f08be3d0422d8f2d1e3a0ea49db88411176569c787445f8a7e3c721c0c45f2029040e9db81031079029623a8075001a029402b94011e8e12ac7b68f590b5e0ab403d8565074600f429f8f7b17ce3da422093b7107a211c42088690f5222ec18c80ab0bb23d4426f8380895750047a386f91eb1029602b8475001a12ac1de9401014a14842c286f91f411616a00863908d61be47d74521877a40f431c846b20a102961de85652802145c28c851d0a423e743c6903d047201ec15685af08ce0ea42c287a3117214042818ea10dda06a401885d318aa0292290d4010df214847cb86bf0b611be601e856508ce029e1d985af055a01ec01e80a68a431594233852108d63eba2a0d4ed278d14861de8fa10746145c28c8447276e210c46094d50cd112ae02b8565280214842558fa51f3a0e8c5f38fa108824edc42188c10df218e42a046f9a80216c61908fae8a831bec33444ab855a08e402b856528022f9c2a086f90b6240f41d48585117212ac7df45b180ae2f9c2a086f90aca1e9c2d883212136191418a90048df3015c2c3832120e116c601e83a30b5e0ab411c854311464d243d2883d2b4a139c9db45418b5e08e42b285b1074614fc2a0908b088e1a4e31c9437276d16c62d782ad0472159481e878d0b624102290c0570aca50045f383210a423e7481e878d2082414411c82ad0b5e16c61d486fb0c724d22290d401079214847d786bf1f2d14862d887a70b5e0ab403d803d0aca145c28685190a3a4cbc29083b30df21bcc349883d108e21043fa87a911763a0c14795a5116217541c284df09ca030c30b8e432966534a3d3c321215516c6156803d17ce14fc84586390a4114fe1d1844d12064d0c9db45218b5e08e42b283a3076620f442088a31176165c2ea447580ae11d42b4904c88eb015c0068f3d276a425ca008fab0b62146428e83dd0b4e413401e95cb047214fa03ac00d00ae11d403a8f3d0b6214849da90968b63161c83645218a4215ac11a85190a3a14fc2d383dc8a43500429087df1c7914fe1d488a30c8a18e48008319217101d629f85af00f60034a0084750a4201d401d80570ad608d49da8fcf1f86161c1d4851b0a32147468f8d191a3a105c1dd841527b916162d788a30c8a18e47f5831920a114fe006940100ea3e4a290c2b505523eaa23acff5001901d60068ff500ae11d43f087830ad6003403a80e52ba63cf203ac05700ea148480684750fc622ec3f38845055e00ec2b585190a3a0f742d395a7214a425c82684410769148623a87e311760abc2b585190a3a0f742d395a7087e1f9c422803b0ad60ed482644aba09a3e742d795a680eb1d3439d863100ae119c23a87e70f4e0abc01d85170a3214741ef850300ea06a405280df081511d601d856b055e092a053c5170a32211c42087a908e9003625580a720fe0032255c00d08ce029a23ac8bb015617640d486ed0a0911ce02a906c88d7074428b851908d64f021e5c5bd053d0ef6230900c836716d445141af8b0e3d7a082c21d0ece50e41ce40a7801a3c9c0538f2282070c3c18e8f131e8208eca6440a79e3a00f402b85690766210445d88470f5201f428b85190a3a040c28185011f8a06a43768f3d014e16b462a85d082073c7401e80570ad20ecc41f87831086230442387a900fa039426985170a32147421f846508b23d0479686390206166c33486150dda102c28380df0352029a081cf1d007a15a41d988470f5220f43bf807d074e039473585170a1a1afc35d8e8700aa3a241e283eb08e612644378eff095e12b452e8959266e1f4a02dc5d10c3e3c3a006c057077a00347938f231e823cc478e844d0ace00f41da883d109201f404d81f303f6075402d83d70b6616c429f853d07a603943bf83a707d6041408183c500aa3a1a081c44d0ace00f41da883d0776040c3be41059e823cc478e844d0a3210342368e188207055c2268567007a0ed44218891118239ac28d850d0a323cb41d6939d1e26041408186950cdd040e23c888110f61f5c45481b30a4213aa02dc0e5089a159c01e83b51086230441e877f074e39ac28d850d0a32129c2558f2d075a4e74789823b0c76566435a86bb114616c41e588ab10fe040c23a847900b60f0a081c5170a36147472084d918a503962c38f22801b21b41de805717ce16141d18569007a00340729075210e110431c83b5107a040c451823504763d8c18a8ff08207161c82b40e5807a015c2b483a317ce143403e81af1cee426c072844d11fe20f4423883f0efe21243d0878307ae0f54255905d0b0e01541f48103078906be01e84411eb621541da40e597ce3aaa006c86d077a161402b8be70a72003483a909b00fa16c42d98eab17ce03940738fce8207168403786b50d76571c35c40e5889a040c01e8569076a211c3d480e5107e1e0c73b850d014e06bc9e3863f0d6a1aec02893be820715a40278f64801b14f443683bd0b0a00f402b85690a1a11041da883d108e21a43d48e6f1cea421c7538f1f083e00340058103020e29b42fb80e51e6e3d96070863e9e6f54341f840e5807a06cc07280a69e3f00f42b48441076a20f43bf8f1f1d12415a78fc6d91cea00f42b48441076a20f429f83a30a1a3cdc8278417018e) (ReplayFast.packedGroup 6 0x555237cc5670d7e56d235ac63b05f916c63af821729ba1ae20d7c51b0a32136471141ad8a36311a040c1ad0b6241340d780808b6306b42d88f5901ca3a8437c8fbe8b63016c0d7c6b5035a01d42ce903d01fe3a84019900b02ee3ce43ce87b9026106b62d8831d035e06b42b486b5008203fc1da88470f7a1fa412681330a2e14640d493a11d9606d47b641af835a01d4776800d007215a435a83b5108e1fa401c824d063a3da20d6c59d00ea06b40d786b500823aac2b483b5107e1e0c0728ef6835f15a402d810317ce3da4021824d20723aaa0d6c5b1063a06bc2b485190d6a010407f83b5107a211c43487bd0fd204cc0d487a51d9a06b41268f631eda29ec1898f508f4b09347bb43e58ebe559a0d7c59d0ad203940d7805b0d6a01041da8847107e1e843c1859f0c3e3edc79c8e94835f16742b480e5035e0f940818041076a211c41f87e90f06167c30f824d1e990f962b495dd08d20f9401b8e8c87cb15a407283b5108e20fc3d087830b421acc9e9816f1d463a320d7c59d0d6a040c0d7803700863a320d7c441087e15a41d280e507ca06bc3bf87a5114608d411d83191ea11e9607284110c8a0f1402a83191d2d06be28b85190fbe09340d78f6c87cb15a42d385ad07ca3d8c12690391d4d1e362538f6b1eb51ad635a843f023e186a35ac78d087e167480a903d0ad2010480b811f1d564f5c35a478d887e1674224844508964144820878d0aca4064826478d9d4200cc08f93d720161ad69e981770d664f2a349c0331e71186e39d85170a361d249eb86cb094516762ce8569205d1676817859d087e3a9430d8f5f00b61a4c0bb900e8d271a4c9f1459d8c363d7c02d86b50b3a40ba35ad02f07463a9447f883f0f06039428b851b0f1a1ad4251478d8c363d7c35bc05b023e4f5a35ac6b3278d186e752873b0e9209142b5861b20ba1ad4838878d0f4a1adc80786cb050a1afc65f47a58c7200d4349844b049a567c3f2816f118219bc35993d28f1b3a9401a856b049a10fc30d905d07523a943f3884511fe40ba37cc0350ad6574c15888b70fd23cfa35ac5b10c36417435a8449205d1ad675286931f0a403a30dc61b00ea41c230dc51b0a320eb49ce8fef0df2186c229902e8c373a94ae187e5118200d434987c90fc21e0c3ef880d0c7615ac73980e50a1a19bc3388f890d761ad4ab08fa710323f0c454861b0b3d1be65f381028d6f003477381030a2e146421f900d20ba40bc22081af20c11a4e07f80fd0d26417432b8fee8d27146c28c80f701fe10f482e4635839a52322e9c37d016d16c618f81028b3b114c2249071202a41722c2c041076a20f440680fd05fa55849f143298f321eda0d7c1cf0a0503962c3900f0a6603948598ea5035e41743c680ff08923fb20d7c585020503962c3858501ca06bc0198ea4835f16140728587201e3fbc07e8ea5035e14cc21f8fed0f1906be2c28329035e4f5c39d87491b924f4a194c587201e14cc12687e10f061f9440f87e70f3e1eec3ef880d0b0a4f5c072853b0a1a39cc7f780fd05fe0bf41948ea51f0a05dc21f812b27a6062c35985a506a201cc7488765041e030417686b70735161608f8475035e1614021878c8b0b14cc12687e7108a1e3429983b288c74c343cb41b38aae15242f440818206016c00680570a3206cc0408f691d963b34a6f8f631eb23db42b48441075e20f44348a7b08c63d422a1c08d0539118e18c810284931e84429408180ae150c23186b30ad615e43c68fbf0b4222dc3f48249054602047ce454388c6040c81780571d4200d42b5824d0fce1e7c23493d326ba3a82231c54300ad06ce231900c8207016c02b8f0303663cf4081856b1e3a010c1d9883f0f06211c3f485790b0a3c244498f0e82073d040068ec503663cf402b805b1e0615ac78e804302061524a52843f088e4f4479641039e06010c7a081030ad60ecc28c8ecd1e4e0e9c2b5823501ca20f441f88a30f0616d478485858ad603942de95d90bc9150e2b58e708a43010c1d943e58a32147404783e48367016c78180571e3a15ac02183b3108e1fa412582b11e1d016e18e805a8207146c28c86390c763cb47e08f1280b7015c23a81b300b6003439d87490d963d0478b86bf0ace039402384d30a2e146c28c851d27263c9c1d385211e7a074c28180b9087e02347848f1d1c4e313c71983af0422070424c883d0f9a2f74081887b02aa18e431a84788a43074c290453f8cde22cc2ce45218a2e1464a5c44ab839e145c28c84670a0511d602d81b3039e145c28c850308ce016a0d9c00d0365117e30f8ed283673b6c770410384721594ade405b8636016a053c4a7202502960be94570731016e052800d00ae1d0c39d851b0a32147476280e51e7a3cc42b2831d1e821c8437d93931e4e0e9c2d68a6914d638bc2538f2d273a3c4c31d85431176016a052c31d001a0c6c28c8ec51d9a3c9c1d380471e62015c072857b0e761d247a08567061e3c4c78b86cb047618ec35f80a706fa179c05285e8814f1afc2b383a701ca145c05c93df2a4e023497e8f0903662342052c6150b4e22942ce407588b64052006c00d1fea0034a00805708ea159405280e51e1208e42d78075014e10fc22c84651e5a3d0478e83a90d25029ea008f090aca3c7401e80a680eb029400694011e1211d4798807508be3d0203ac05708ea))))) (q (q (q (ReplayFast.packedGroup 6 0x229aa86c0351dc201549b054f582d60d02a76c2e515e115fe345857ea9cf0bb457854e39a120bb457954df85d22cda7bac5911ee9537667182ed15d5535610788faa74322144185063a742418c63754238076508c45848f19966535463388f105be0e7c63d54d5a91a319aa64c18b28bd51660c5837319ed4cfe99f83d6a8830d8c19141bf837e075c0e048f191e239d25ffc1df037523c67e1873928764e041048223210e0ae47e1836b06f25324a6188f105620abc1758ad715c22b9c3b18bfe91e32b446368c6318e61394769818b0daa2254a2c9441104623c4a5f54d391da1bfaa67c4e51da650fc79654cb89ca3b4c9c481c0a99331bc6648c99180e330c15894c58daa1394a2154c3956e0bac5f9508795c6421c6374fc39fb23f0c63754b385d20bac59d545385d20bac5a250b9a61a3152829c76128a539d673a9053296252cc85c54b995ca0bac66354b38e7240e457186112876102aa50c30f067d42e6a5890b8a2e352848b882a5249548be8b982b3258942e67ec8c53044e4e8491791331ec6238c85c522f9fb2314c117822703da08249d082b901be1ce43a3857d0d96329c9178cb2a9430acc153914aa45f0ba43ae8b93194614ac44c881911c20c3c19f88fd190e1a5cab086c504ae187c91750538e7252849c0903920a52b7e1758adea9435284a58c25305093b8e77182e905d60b7c58254a1a91a39d2a4dc045208d523665982e9193542e639c8747196642e4a4686cb11f9523685c868511f9522e13b8faea8e3018413b522fa586441c95b8f93245d515e70e919385d237928a0d193195944ce8999140a8a70854a4d54519bda0b6c6bb543980ba3152a13cd9105ba2dda9a2c08b26894fbe04780b4a7bb2dd41738e0a95c72b8c17582df15a53f667ec82e905d62b629ebc2e905be359a9e8ce1d0b9e38829dbc5cf1be14ed6272904ca7434e8417482df18f14e8e0d38368a743329416d8c80a7334e6403951f38b9e32da8a0d1f3054a450283ec0d720f94e761bb80b68fd7162476087eb0b3d44ce15982a72265476e3b0821523b54df682b8e50a6f31a5c5c450b183ee42c41684ae395c60b7464053699c0e0b6c6c54ee39dc62d0c16d8b109fb33f6457144638066118a8e6c18d27ed32fe8e68cbf23c5353e1b583791a02427c6a753638d2e054c9df535d8ebe085c2954e759cea348a9a5c1cd016d4d160e280b0a673565446e53338da6229a428c7f110a24d8a843cad105ca317a823c08b038a02e273ad0870e72411c1b5837906ee50ec81c82851ce94cbe54f82e517414ca666682e515d539d66398e750c3e438c6318bf318da2b440c584e501ce516273acc6317e631b456886d51ce9411e8438285208d4c1e9c387a983161ea297ec0550c7d4836683920b85c6334a8edd5612b260e6285bcd390696342a83fc3471745411e84390b720fe2e2c638874718ca127c636821d208e15fc1a38313291e318283fcc7120fe42e6906861f241542de39c87470d0a1b2a85ac0c711a142c61b280952955427e2fd939aa1230e649a58832a11b0854823508784a6319a83fc34b18c941f604682d0a0db2e9c1768a9ea0cf547457e506398ca0b8c62f5057843a411a829c223016d314e629904f83fa03d2826d40726ee20ea823c76728ee20ea821d31900d940e61169380a06f01547df502f8c22102a80fcd1520330bb457e501395fa0b9466e500f99be0b9457f500d8416522a800d00105ca0b8c577500199a20bb45744ffd83a602da7fac16b04ce0d027f8c2672909314e2a385450e9e3e5c07a8c5301a6184a7e2cfc515e13fbe34b86c49fdb226434b934a9f7f00dc7df4fd985ce32927e2c2ed1a0d3f0e56882ed18c93efeaea806c9f6f4fbc2954faf81a60b427d5c89b1f5323243104fa195f6336e1708cda994f331c1748ca69f3b023405a4f9783d607dc07a4f93806e118e0298ec108c601b27c7c3f527093e260aa94ac9f0b18ec07e82fe9ef33de41d94f638a8e15147b14f778a5a14127b9c22101e93dae07e86b49ecb229c46e86c29ec70b2c13a801b05393d7e2b48fec909f01d4427474b874e1d2a7adc2172a693d3617594ce9e8f0864a384ea98ace3aa23e9c4d50fa52e263aa8b889e831594ae94f3d8ade40e279cc4d72ab13ade2b48eb69e5b1d5caae48c584222312793c7592a4129ee1088a7a9e3f15a4a134f13807a0ed2787c3891f1d3c26114818481b30364a714ef78432530a776c4dd28a5149e28785268a4315dc290428f855a0a3a773c777270137260b38dc89dc300d479f4edb841e5312769c21127453b161d193b691ff0e8c47f48db8716236a41dc767107511d608f84749d4f14649834ea5802e00649f94e918ad223ba741c61f18dd0a3e03d85af051d39de26a94069ceb1394a204e738d2e0cc2737c08d01124c8a735d4332a460fca0e4c023002a03cc0e480b29c7b06742664e2783ea07b40ea4dc984da0d0268cc22101a2081a65fc44d08a6476a62ac58904c5314e28e80d5040d2f9e10a817c94f71364a194a6d841e086410a8a9a94d3103c26e91d692b318242b049038b9e1d5c31348b985d251ea459c0c50be60fca452c08d053d224e39c87410e4121be3b993c490db087ca4f80af015a55aa42acd350cca35223e9c90129d214923e6c21103751ea610881bc8f4f083ca3147a58ebe) (ReplayFast.packedGroup 6 0x39cc2d895552c4a11ec4538599287203f431c87ef118220447d386708c6f0d64433863711673bccad6463786b218dc404d0571a2918de10b956f113223842f682b90c220d64433846f05de0fbe80f94dd06920fba2d9d56900a6226401988e100da1b1485c879685df037c84682ee88c7054caa8957908c63fba177c16f0ec60bbc6719559101255447f7930d1d810fbe10b87630a1e407ca7194dd0d2e55441c381532ade55e4ab48899112a08dc42880530066238442f88a711660fbc0368fef0d8618dc2d989190f2e16642cb88a290cf319c13395bd0e8e53ec19e8241059a218618283012786009ca55465784860eb432b856086b30d6463395e110ab0c74142435986b2184463384b30e724f1442a8bb31a5633bc6a4955310c21d7434b83870a2a1ce49e28bb30bda0314109837706f20dac60b8d4b19fe218e36a818b277d21561ac861118ce12cc39c93c50bda143c3b188551a7e2edc6968cf302aa085c1c3869f0a56226444a887b114e11e4206886320722bf2431c50f0e8217b406295250f1e0f24258818709a2351242ac39f0ec60d643088c6709661ce49e288550a1e1d042f68bab17462a7c5d7838702b21a5c10d80c50a56549444c8895079221ec453878f08f212c40c3840d09a22ec242ac76306b2184463384b30e724e040f58951042e14ac44e850f0e8217b46738ceb15d616c434a9525081a0f242688ced095a22ac1c2836b19c112cea85826711c50d6624783590e724f145db8d49090a085c69c938104460dac60d81272bc50d663598c670e8e3fd439c93c50c2221542598bb31a5633bc56e835910c30e7c57c43598d2e054c1c385150eba17b4062821311662184433886310321f5c3998e7306b20dac67f4951a9b655e2259c48518ce56f44a894db096521563ae8c670e8e3fd42378739278a0ae442889d5176633bc56e84850d2e558440b88dd0d8621541bc8d4a93ab11bc15c8c6710a256f44a8848509671d743a38c671fea1ce49e29381041207b4111852b09022254206842d110627545d68b7d1762138c0c684b30da60de45dc49d5aaf233a46078ced024e47324a8c7471fea11bc39c93c50c16183c30882b90bda58b44ea876313ae2534b15821704ae2144af4889510be22cc1f98917017a55242b080191f5e4dac0468bf8929b25344a8856093af27ac4f7856093ab27544eb8560ac5b276c4ef8560ac5758ac9e189bd2af22532b15c9512af22702b14c305067d543e34f81590e821d1c43d88192a1d589e182948ea85b085c093942d27d958960aa85b12aaa112cab45549848208fc7d743bb842e57a444c887b0f861a540aa847b2a9205f41dd803300d9543e23c950f081a0bcc32c562386f231ca48bc91b122e158266ecafd05c233723c2c78515f135aeafd82dd1ad558860ce81d4ac3f1b54b0ec6650e01050627084e5186637940a0886cac37150c14e809129211d2e3a582c6ac33320c16e8ae4ac2f1ce49e2561589c6304ab09c4e11a4d584620684d0ac1f13440fa8480a663085c0a993308fa31f440dd560d869623eab05c6d51151582622c84d0ac0f150c14e809101e952b63ac94acac0b1b4412d825eab7b56f420388f0ac07062c9b155ff8316054c99b5153abfe2cda899d153226558064198398abff0b6c58355fd842e2e2433287291e4d57ee5a082db161d57e617382dd1acd06fe09381beabef13e4a4055f59a0e0b846694cd59a120b8466a55f399be0b8468b55f197420b845d347859a220b8466c40ab8f0a02aa7fdcffb0d8557be1b1829aabdb028c61055bda96256f2af5d5e91aa23b4c60d55e98ebe14aaaf1cd391a06138caf15331a85a149263ccc7915a22b4c16d8ad898f34cc417382dd18f156f647886072b7a319aaf3c4d108b2142aaf1c18b294e1f32adecadb05ba31eaa5ccb8b05d62a729fac15908f147d66e08d97298a30ba56ecd49069233ba02ec2170ec6419c56e8fab00ba0bac56a81532aa255e4231c4632ad1017610b87630a56225442f850f15a2263c4c98c612a4a0314459838702a65544abc878f1eea0174ab4806701f6021442d48f1ab7a578c47851efa7ea50ca8a1d5e71a8d31a68fa82a522852b7656e82eb18d147a657082eb18d9419ea5c906684930154ad0824900d9452e15291eea26f47a489b82a3229547a615782a523d1579e5b782dd1b15579656582dd185144e61529138abc70de42f355e18e721d1c3655013a0260b7c1758b12a6534ca416f82eb16015776aee82eb05ca3362aeecb0f05be2be2428c8511ee957663ac84e12865574e55882e717a157462078478ab9f0d2c1a28dbeab9b0d2c8464fab842e3eaaae5c2eb166d57267719000ab8b099c13e55bdab7a32ccae282e92b7a319aae3c1531ce51e063cc8780ab8b56f464d55c1a0ae31b2adfc4cf099206849e655bd91e256ee2bd8284ab6b2c941738da2ab4f2fb4acfcb872ace2fa2ac9ce0b17a2381cac4c75f2af155be3b1852aaad71d8c29147c184161f040be555d824e1d1240dc81b181555666888ba7042e2e9c6888ce31a2a1d8cabb55459dc6400457d8cdb99b6344a858cba717420b8c5da4e75a162081a478ce75048a0a1447855358b0e4cd2a99c5470a8a0ffc3094bf997f202e2a93c0430769548e8218ebcaa431a5c1a486c49f571d8c7d5852a822f045c103551d8dde)) (q (ReplayFast.packedGroup 6 0x4fcc4dcc2e11371252e3a0874713964fcc33d9629060a05340b5865902fa343420689e488af2bcc4c7860505de56f43a085ed0e8e252c1a58ef319a227244e58c111a16345c1c493f3024e139c33287552c520c140fa816b1a1a1a5469f84571a1e10341bf84d10bb60da24a5c2ef15e60fcc4c7906d05de2bcc1f9898f1296102466a8cd7024e353a4a5c3f308121d1c1778bff041656f466a8cd70eaa049c3328c0d2066272c686894b27e541b64a784091571353e3aa820b0cca30344fb8ce299af342c66b82e115e93356af98afe981b049c10a84e711f621ce41988370f861f3c4394b7d8d2e054c1c487550416205c3c788a72ac239cc0c4960495e750ec1f949f782a61a5c7fd49e5a6aa1ae24c7c1c11a45252e0b5962887e70fcc0e084071a45059e19f833d02ce09d2471c9c1137a4fca428d3392aa90fce177894b0f0a264c4f2898f05de252c4c989e50f0a085c63c81c12b7a17b466d860519aa0314af4889510be0fcc47188b310a225441708ce291c70bbc4f28785042e070466d860519aa57a444a875f0bda54941e480c50a1e56f43a0874717fe27dc1a58cd113960e249f99629029a07d40b5878f1a1a16c420684af11c527de17789e50f0a070466d95bd20ae1d1c5ff82172bd22264470874113964fccb14830502d634342d887a506b310341ac49e5abe22a7a4c9ccdd1a29263eae68aee90a3085caf488990ebe26e44db8ccd27e655e433e885092d70bcc212494f98220b84606494b83821ce44a589ed13d22bf46a4821b2702088c60d836b06f2340c6a885fb2bd5252e0e082ef2b7a1ce42f687471296351c57c8cd913b6277c5d9860504260e249f98d2b0a2a4e040f68223182e0dac1bc8cff1a96062c3aa86d52c5233bc0a9869706ad252e0e087390ebe4e04104822312d6252c4a78b7d06d60de45d2909f177125ae39c9381044608243af850f03820bbc3a3896b15f62ba455c860507120dac1bc8af315da2bfc066818b0daa1394a199337112a054ca7f8aea92d707043af873927020824111899303da56f43a3898f13ca25b44b593f312a258a460749e583821d7c39c93810412088c4c981ed0a1e0bbcade89e513ee0dac1bc8d0519be33d41c2818b0186054ca0e95e893ef1d1c5ff833f06f20c144fb93f293cb07043af873927020824111899303da56f42729433112a208c4f2836b12a226fc6a749518ebe25426a7cce1137617ea4f2c74717fe0cfc179954b06d6271c18293f2931f1ce49c08223131d2786b1493f2932727844f28d4f1831263e5f9836b0382588c3af821709ca50cc4c78c63132617ea793c6651e4d407e13c82828373089c3a787410e9a1ce49e7827900be0574a488207030a026c0c3811f0371404e39c9038a01f15643094ff5842e2e22367c2170a1e1a5c0a983870eba1394a198899112a1f0c40c9595114e05f473995610d9e048401982ff00a601b43cf88129f8b16dc2f14f278daa3c9a5ffc23f04860cf22a1c5c10a8521ce5ff817c88af1ae422b887310f138f6aca86d51a8b23b43804d3f8a263bb43698885117d34b618d828499db061c26841c183820bbc39c9039241933ae1718c0c92b3335c1718d0a8c1b16dc2f241c18382125c4ac860c999f4e040f6962892b3124c0e0460d85de404c3ae87390c2a57249e2932f0e8e577410b852b112a208c3069329270207b4111833f1a8a0bcc30a95c906f20dac807954b199d183610b875d0c2a421ca6d9576846318344ac41c185de1854ae48ced2706088c6a282312bba33ac2718739278a4cbc093876327da225c9c387cd031608240e088990f8634b469f955302f60dac0738aec9a8b30341728ab89a7f0bbc30a95c919da4e0c0f68747067e1ce418986ca9a5b123c6764cf383161f5a676c2ef0c2a5724a1d82ef0e721854ae493c5265e128c177901319d61854ae495dd042e33cc99483490d2e2e246764cf385de404c67586152b921d1c0b5833f06f20c0480786651e4e1b54667cccf05ca2bb2676c379201d33ae66b82e515e9339e33e889897f321441f94bb18eaa199436142ef8c0e0bbc6914baf89c6049c292942b02f52eae00c8027017108c6118938295ef109c71e49d590c20cf2177c2ef080a3f14a1d82ee8cfb2384a87865b2aa910963a08747084a19f432c42ef85de34824a6d50f2c01219e022814a86b3196c32c434384ce05ac1a1865717190bbeade82ef06b21284305860f10122532258c26705050d66177835910ce341c25886371a4912c63a395bd0c1e182c63384b113aa319c672874715bb099c182833c93ab55244eb894d0ac23fc44e589c10c6f0d1c82b44b198ce182c30786112b7a1d1c80f94e320da18dc7f894dd0d2e1d8c25882ed043a0d1c57b956f11322384a87865b0d8512c61c387630a1e1d042f68aef1a1a086c062952502b255bc1e48899112a21ec453878f08f2061c258840d11c71344687486786b20bbc633874709222e9c5db9057068e3fd45d142ef86b20bbc43395bd11c655244ea93c310131ce43a3880893ab272c4e0834520ad238e305860f2b7a1ce43a38637101319dc3654637922e0bb41f7c9c913961582177c86706b222cc4048637042e55bc44c88e110ce554c1ac88b30c220ae42f682ef042e55bc44c88e1103221ec44a8763116655a428794dd07de0e1cabc86971fde) (q (ReplayFast.packedGroup 6 0x23843a087470b620d64aaa494f873e01724a0c12727ed01763038611014a1ce402e894127ba331c7238b7517e24e0425980c5044636fc62e838702a60dac1bc8de11cd2062c3ac84e5266d250602e85b30c0e184405287410e7217b43af896b12822ac45e18be105ce1a5c5e8938103d6088c5c380a313c654941f2889907922fa443d84d1081a10b49fa8be4928325ac02e8607014a25047ec89512b6925064b5875f00ba16cc2878607014a1ce42f69381044625045928acb070e1a5c1a48153285a2d741b58379129e2cc4b058b7692831ce49c08223042e1d7c303836b06f2264c1a489511281264e61791f51b2e37044f182a726cd25063038611128232e202ec0a50e720bac02e945315664e0410b8223159a0dac1bc8b3313262de202ec0a505d60ba439c805d154e4e04104822315360dac1bc8aa513262ad202ec96b014a0bac174860700ba3f644a88b1880bb085c4b580a505d61ce49c0822300ba0d241b583791339017639c93810446085c4b580a505d601741b5837912a2267655e8b171652264e2e794c492d702942d986070e8e25ac56e8fd892d716cc39c8747199d253e34b88190cfa0cc44b58b6292831d7c30382b90bda278c4a08ce7191925063af89e3018a323444a957910be2fe202ec0a50c0e115c3af8611057217b417594b915aa085c02e95e90c3e3fb22d9c607014a56f439c894f128255249e18993133a40e42d9895705d20d1c511495792ae0d2450945b38e72253c4a0899d2072264cade95492786037c30382b90b6602924ced5bd129e2504aa48a67278516ce2d99057148516ce3af82e912ae284c10b95e90d2e054caa885b32af1264eade89412a92034c3a3826713a9258e52282e9152d221eaf48695110d250630380a52b7a1ce44c9899d278625044de89d705d6288c1a4896293af24841a4890e937b006401380a50c0e263c39c9381044602c430595bd06d60de414f8fc522e1250654b82eb12812676120823f05a207bc9c0893d933a24f41738a40933b0ba417589289327181c3a384b3122e4f0c4c7c98f14860b9c49f498f85d20bac495494f8c0e0294ade894f2a924f0c1cf89b305d226724a7d5bd0c0e02944a786071f860294ade80170482009411e837706f202c47e29132929f4f0c48a82eb1365245e120823f048654c23c2ca4705d22a623a2d4c3180d115e8338cc687df33241758ae685df2b7c65e40a5931e101cade82ef014a263c63384571012263c30186012b7a245c1f744578c0618049c181ed0e8e5784189833f10123e8c2b092fb0505102602280b88383057ca478185062a0a12052c0a5093207021f9c14301710cae38c85e88383070424f80a483830704204832b1a9234e41778c71132656f4300860313ae27bc4f580a507e626dc60d43f39a2a1d9c10e874709c64fb444b93872c4e253a195c0a50382102468d82ef2b7a0cac4ed89df0f0a3444636822707e626dc60b43f38e8e1804301962d2c4e33bc1a386970ec21814695851519b20e243a085ed041e0fcc6a5867b06e633fc0c58399106620dc417867d1e1e229c69e814d0db606146a18285062a2ae2195c0a50382102468d82ef2b7a0cac22b83470e8a04fc4e589c1137a21b44f24745843a1d7c17787470e8a589c60789e518c2138c9f68897270e253a471c13903091d16ade8747122e238c113815f17fe523c0c293f30602047c4b68745138d115eade82ef014a07042048d1b0656087422b813f13962bcc2ae855f10da279434b8b8906fa3352579c1c1080e245a4e5c13f043e1fca22bd5bd05de0cacb0a904c86571d7c28786030c0a18043a085ed0e8e33444e489cb1a120e242b0962719c61a5c22b832b18220dc409f886d19ee2bbca9289e30792225445395950db6345cafb8d0e86571d1c4e486030c02272c2b0962719c633443028d09019a0e243af84e30656345c1b98cf703164cdc0ac8af286571a5c3af85ed0a1e33441c493ed112a229c9c6889910f6138c3a086651c7a1b4c67b8d0f060e069c1b48287053a026416384d10656103421684791a19115e3a389c90c0618044e585612c4e143c2f68afb06e2115c1be8d1688af199422b4afb8e8e2724301860113961584b138ce30ebe30449f688990cfa2bce2488d0c957310b432c49e5999a0b8457549e3843614aa204d6170149070605281c105de1ce44f189e71a9a351c69b93c520c6336c57d8409183226de09f886c8813089c39c93c51a2608743af874727da138c44b93870812253e0dc82828813057ca4781850602047c9ff8d00814b02945d443f3841e23ec1408bb0814b0bbc05281c11a9a0fcc5798409132502961f980a50812263a052c0a505de252eafa8af088af1d546688cf719c60e2436a86971ec902961bb83f309262bcc17795bd0e821d1c4c7860508ae02941a58ef317fe33444e58c111a124fcc1c480cd0416145433d83052c524d0432c814d1a1a10341b986b919ee33cc44040a587e62bcc4c784570812263c30282ef19ae252c09380a5129e1d844db4873841621cc1cc49b7824e082c1cc88330f8605f40a98ce4922f180c30082ef2b7a245c4f282e1136d253e1058cd11a12338c1c480cd0a2a054c0be87bf28b21e3a4a5c94f15710296177874717fe335cade820b024e252c3b089e52c52053405249e58c06180417795bd122e) (ReplayFast.packedGroup 6 0x77e052886305ba0cc402e95bd0e72077c491836b20721ce41bb875f042e143c1c485ed0e8e24445678913157e4fcc36a938103da58a455e869706924de44548ac50cfa1214563492386ee40e4af24643a86a14aa0efc8630662017439c90390ebe085c05282dd2b7a1ce44c7836b03be0d249c081ed0c862ca458b84e52ae62e42321c7472c520cfc5ff93f305e62514493954b09ca55ca0efd5bd06d618143af80a505ba0e2439c85ed03be26f43218b61128625145ab8b3516524fcc066818b02a64e044b7933703d625e45b646438ebe085c287838909ca50cc44c8895103223844118b911246249458b8b2d0d2e571c06688a70d86190c3318b7c931f029416e8b7709ca50cc44a836b10462e44598496f89b2063499b486386f2218a4a6d18f054e4662431c73920720cc402e80a52b7a1ce43a3886306924e040f68223129a3074af2897112de27824a6c739270207b40f58209014a56f44a6898f1ab22c046ae875f01460dac462818b1aa5263e300874f0e821d3439c874717fe0cfc1a093cf0cae58a49f983ab123e13440518a0907ca282a431c33100ba218c4c789d706ee309a4ebc377183a25445fa49d5ab2a22524c7c863014a17b4105898f0c0a0dac4ea8b0f1b1a35f46ac8d630eaa1b5428a80c5070e580a4eac20b0a1e1d7c4ea89d7162a2c0458184e50daa0e1c34b94352865275e3af820b0146275c0c588c512a23572462c4e528ba23124ebc9511aa527563af8ad3190a31f463a8c7709ca03141c395fe931f362c84389511ab5218e39c898f10c626f61bb89bc931f06a44c789bd814a56f439c874706d621449c08bff03da0cfcb14830f1d4a4fcc01380b1226d263e10580a5129b362c6c88b110ebe1394051943306d6225c9838d64927b086c9bc4863a7f230a20efc75f03bd1096153915086630cc405282df00ba1092198c73900ba40e419848518b820a6a2d9c2df18f510961748d668663029417582df160d0176052860700ba16cc198886317a22fb4173840515610cc6198840510c601743038e3086630cc443185b300ba181c05293dd06861d1c05286071f8656f449e898f2786109442882e7042a1d842448b6315ba19ec4a695b490a3181c6f643439c0e0b9c5b743318662101419895bd0c0e218c2d980a50e8e4f747e1898f127a4f0c212834305ce2ddc10a960d10662384428849316b921463b086652aaa12245b143438662124c1a1442595ba097a1a1c6110c0e218c2d98df50a2a3834ade80a5127a263c9e18fc327ba0cc42f687471bf60d0c21284891bfd109633287550d2a2b741b8825f10a2371a1a1c60710c616cc6fd8e0d2b7a029449e898f27863f0c9ee8747187a2b7412f894f1b450cc643185b300ba181c305860f2b7a1d1c7328a931522399c703875527860d2c10a8cc3073220cc470834310321d54303874715ba36ec34b8153066219f417984251cb90d0e3aa8e510cca2ec4aaa86971cba0d0c6dd499d8c0e1832431c0a500ba16cc1748863080a37aa431c0a505d60ba459b85b3873e16cc02e860710c650ec5f648638b66017405282eb28762aba2d9c60700ba16cc431943b1cc9218e1cf80a505d616cc02e943b16e116ce1bb839f06f216cc02e943b10c5253e3aa894e9327028c80648638c0e18442f68cc318b639147338b6f0966082c28a8755018a36ec1c3869702a60dac4318dde929f082c093866513ed16ce1cf80a505d601742d9894f287624e22d9c5b309661d7405282eb00ba184439c85ed28764e045aa8b2303d6088c1bc836b0a2a1a5c5648b73165e56542e786d511da1bfc381866509a6137c5ad937b16d125de1059496929f0294175805d2b7a4f0ca1d893a8b670174a1d91e888c708440c5956f26ca0d7212fc3490696368a02ec6070b66097c02e8bf1129e2f445cd86070e8e2b7431b8bc280bb097c2d98607014a1d1c4a7805d1c16329c56e95cf211901764a7825f0b66181c3a3897715ba01741a495cf1b4501763a385b312ee2b7412f805d0c0e0ae406f8daf042e57a444c88e10ebe118a4bcc4d326f525de12f89418c0e32ca12fc0a505d2253c12f8dee8fdb0ac415191a48d9f173c3b18ed3299e226c35f8fa884bf029412f82e9129e2f3212fc94f1326097c05282e906b30d246cc425f80ba0ae406f80a505d2264c4a7899d0ec616cc12f837d0d9e0d6461546cf842e57a444c88e10ec6118a1acc1df1b360d64319c30f0509077ea1681df12810d661ac84251b39097e05282e901be18cc15c87410bda1b3c12f8df1042e57a444c8819112a1d8c174850f0b9e57f479c8fab12ee0e1c34b81532aa255dc73988a72ad23b0407e87ed1f4d25de6cd8d9f0da313dc57b425f842e57a444c88e1103222543b1850f185625e44bb8c41070e1a5c0a98fef1ce6229caca95690b2e166407e86d104bd1b3e10b95e9113220643b182e90d9e369c0a9867d1ce650b470182f3084a37f2367c2172bd2225c46a876305d217b42e794cf09ca57f479c865b2b1626f43679550937b1d043a38d9b1b3e364c21383070cb1267610b95e9113223843b18c8727d6118a4c9c0a505d201744c9839f09622e4a4c9c763014a0ba42d9850f0e8217b43a38217129e2b7418295e9112a0cf4b149341059607d465083690d2a16c46499595081a32a44b5c67b0cb10d6610b95e91132)))) (q (q (ReplayFast.packedGroup 6 0xd1c4aa49fb948a0d1451241178af21782089c74f0e9a044c08b49ef8eca0e622aac5550ab6184a4f5c7610731278626c8de893bf04440a544298852134247bc20b11ed276e3b090908853133c214850a93af161c7a049bd97860d1c5e849b7ab9e3e2a0dcc061037125e610e8978931f381c8ed8dba92f3084410b8b7e92c73724ab8494183da413a495c545125524f65e7820b187524ae2a3861292531a5c6da480182ba2002471c553201d06e63a787410e9a1ce40dc48638b7e0f82400c331203d1e16283846c8d9f1d3c3a686378116022410341df80ba077c31b86cf0c0e0294b0b8fd8859b1d3c3a682cb059a39d2367c63703be017439c93c518f118de052863705d2077c4a080a50c6e0b6c0ef8c7a8cbf170414e463783be1ce481c8c9a858f025410341df80ba127c0a0c0a5058e05040ef82e705d22d3a0efc05d014a1ce49e281412b961d1c02e82c7014a1ce49e281411dc63fc430887410bda382c70395b5168637d43af850f070e1a5c10d80c50932278ca928899112a0f2443d84911bfe056423c878f081a33b49f3414180ba127c0a041b9a79e09e20a0c2c7014a05041748e3100ba06e405282c702820ba471b87471fe2029417481df0c6e288a0efc21d0ece034c295889910f602943059491050a09447c7809b2a921d1c7f882e9044e1d3c3a0874d136e124405c808b040e053482b8347185e36dcab3869508f258446dc41b98282029417482db058e35da0a0c05d044e1d1c0e0805d0e724f146f5805d03720b1c39c93c5014a56f4400860b0bca050470589631b4a12642488e010d3e056414282511222197a0a0c285014a017416381b9100256f430580d3292217940ef88630932552439c93c50bda1e144db84910a16197c6d38c2b0b9e050436792be8f0b0eb42ae8785175628f434785cf027e19948f292eb08924b6232fc0d30932094430594911f1e55241138739278a1d3c3a0874d136e142c05c80230116081c2678181086e37c42e7814125ba4bb495f911525a2477497280550b0e197c22488fe90c71ce49e28dec86bb4c24471802c83bf56f416381b91002182c02e85e506ba124406984992922089cade874f0e9a0a1412888630d2a24a40a68207030a022c0ef492981a65244128891106fa2eaa488c0d30c1652447c795490e824f0c4db867b0172224c04584d30a0655ac2688899081a5112431c739278a379a1aec4990ebe089c39c93c51b4637ec2488dff02b20d7241dc31d0e41200602e82c70e724f1405293d71ad9195e10894ca8373017411387470382017415c88010e724f1416380a505be382c9b4875f0a1e290c52083891b46195c34b8e0d136e30f4454821109ca371c0dc852690031704b0d41b98e724f145208a43136e30f43a085ed112a225c45393870da606e4702827b034e1b4618783688caf029416f82c70e7201749e28da30e7201749e282c7014a0b7c70582b926d21d7c24882df0e724f141138dff02b212646fd835d86fa0dcc61e8dc709c61f2a198c59305050b1e02e849f058d0c2634a8e3c858f181c39c805d278a0294ade874f0e821d343a389110662218c3689485058e26f4b13934c858f18043018747291e195c17982570c0a1d3c3a0874d0bda0b7416d8b39125603349a6830916560a241638801104a4dc41ae8b3f03163a9c56046d18c0e1ce49e280a5125225e449e82e70da22c0441d883310320a0c12b8c0b09222c2a49ec0a50e724f14303892912f21d7c4de86010c0656f458289fb0ac219ec1b98d5f0c0e086c316889306fa134caf694c9183d24a630086030c0e181439c93c5014a56f42f682dd05b657ec4948b3912561d7c2b080cd0cf60dcc59582890506095c1638805113a18b4449837d09a651f4560433186620172488c6010c06181c39c805d278a0294ade8747066224444de893d2c4e2ffc2b0493d814a1ce402e93c50c0e56f41988911137a18043018741127a3e8c2b0830705060a1413c831b00364f64a41493d814a1ce402e93c50c0e0cc4431891112f217b424c875f0a1e24f43688b051ae235546af8d6904361a5caca84e1112a149a49ec93d05ce08744c7493d960a35c46aa893d1ad126f64fe82e7123d263e58a8b0126f22c224bccb0f05ce35aa368c2e7068e2c02198c747044e070411386030c0e0a14141825104f2006c0ae818503be0344a4841df8e9e1d340788207038602e202ec6d1014a017416d83310e72077c81c8dec929f0dcc14d4943808a02e449cc023029524968d191a70d7e467a48ec349129d0176198805d1aee1b4620381df83be029436882dd155122a62728b91124a20a415987cf0f511b4602e8bbf03bf22a402e86d103be029448e82dd16a124965c88923a60a562a48ec05d11521b440ef805d1af11b4648880a51dc6218cade87411246247c582891d162a4fcc3688b0f08063b8a368c34b276a57f48268abb1612135c3688b0c9247249405248a980ba02941bc88a9124624961738d66924722a402e8b06915302941bc88a892230294454c2db05ba2cda431c86316260b9c6b7486385ba0b6c5a2467d816e44ca0efd43b06f2218c39c81df0cfa40e430280a505ba0e24ade87390bda1d1c5b9893b12722d543aa93f30a2a0ddc1b58ac927022cbc0f68b910daa58a44128b230d2e22fa33ec1df0662017439c90392285) (ReplayFast.packedGroup 6 0x2b4a182c05d0e821d1c2c9827504ee4f0c18296270cb22df41914c1d8afe1832607c45d13bd21c687c91ff10e248aa5d3d3a70aea15dc9414b5796ae114c22492bc96af4ae422592b0918f231c86790d1088e4352463c8c708a6112488948c7a21a112c884462798024fa464f457f8e8e1ce4345857f118e1b2c187831b008e0df41bc85470ac6151402e86ed01be0ffc07984052a8e02e43098b5720fa51c40b58be9087e189c5d390f921fa433487590ed0d7e0104ad48dee974f00dc1da88431182303c5d391b723761afc3394ba7806e0ed442387a102ee2e9a607d2752ab6495a313d27f21de49dc941930f0c4e499a2bfc8c70afd2fe6155919c974f01ac00593e296fb011423089de918f0df402e868b286254cc20280f301a6152c2b185450dda037c3a7874d2a8e23644638bf9087e303c22e93731f5e0c4413b832516fa2e9c86b90ef21fa43c460dd0ed0d7e3ada5d3d311183647ec02a8ba69837093437c87df00160154406928b0d6a496a607c5470c224e14a18871f087e1a2c2a485630e8211b421e84cf208e00bc60790d7294a43ba607cbe5181b47ec97e91f897f3551c2a3805d0a8a2fa413b8faf06e622925f4cb3915ce128a463d54700ba1a2ca189533080a03cc2a3861101a6158c2a280df0e9e1d342378491091e12144a188c706e622947d7827702d6081c823802f17d12fbe82b8e1a97d32fa487b90fd219a11446564be997ca47fc12491fa97cb093437c87e700aa211493b91af250a113c1da4be1a1ee43bc87994e121e92f0e5e193e0979746c48da91ad29c246ca5e1c44b08a649ea5e0c8fd244e43b443891f691b3005446c4ba780da18fc3ce9217241e23045b1c6390ce11f2e939922721da1f2c8fb4b5780ba1d1c2a28547125615fc1b9830f114a0cfca454b3987e6057c8ca496b811602e24a7d28d24fe4a54a70929092231a2c33d93f287e7060409f83f290e3014c37c48358b82253a3e5c0530f952006165865e8f9715c437cc03526c20932367c8ef006e4e62313c0330df10cc602084532751070602a8053245106e601a807282831c74191405d880e01740dc80d3292220d41be8739044e34b40c2814d06e62d5c269849f0942050404d9039038237b41988deb0ec61f2c6e143318e7240e402e849f094206e40698835292234b46f68bab044e06140a6828504a252c42488499187e30ec61b8695122107069ed8e310eca312c59c88708373017419882270e8e0a0c40081c1148a0fcc7cb81b880bb2b9c1be840500ba1b3c06995490e7240e441a80df16ae134c5098b63087e11641b9863312d64f0c01394ab04ae099c4aa862724e243b493392690aca4bf25bed0f924fe4a1c8ff80550aee18fa5b1c0d32a92184430587470946140c463894109020eb421693c29427094c2bf48c78a06128c3a7874d01e64e1450988c696af20ec1424b55a26602924fdd237055647e2367cae70d9d24f64fd893c92cb0d2c5ec46cf86fa077c39c9039106a101414286cf10771d0439c883a916722cc5d346cf86e6134c36784f516ae2d8a367c4d306e62df44fd8b5512ca1b3c41b48e387fe238a5c3c21129512ce60c58dce9657136470c47a7a7b62cac59c820f28f653943d34b85847a09440164b7f916641fc5db49f7869227da5becdeb1bde2f346f28c332aba370a5b1c37306fa24f46f58def1bda1d74a1988951046341c6b38c331b8637a414494868d9f4f6c59c8bd91c36049c3674b5792ca20bc41193db16ad1e9e3d381bd031a37625abcd211c52373ca9f8d7495a737bc6f6875d1bd6148c44a938d1a0e359c6f18ad31b852cae72f8ddf1a8e362c59595052a7d24f64bc893c96ab4f6c7194b39a7b6312a599c119086d2cb600b802501712cae6c58ddf1c8a351c569c289210925964fd8ad30ec20e6a4aac95512c92c4e8eb8447239520ae41588808f9b063426c87cc92d71d043a3896a9613094c2f24b058eca0e72494c695125127f61a3834b1781255e8af86bf22c521ce8ab923510e647da4aac9550696255a463c9fd094520d658285b70c0e2c22313c5ed0c4e20d47048e0b12f2241241ac5ed15a6041441a8e6511922c32313cb1316561d7431388c7119a206444e8523179e55846d04b2bab26368a589c9fb0ec204141ce8833106a20644648b0d17da55846dd4b0d8eca189a582c62d16092c2e9cb91b2961352c42f249fd93fa140a583d47726e92c162db95330bc924163b189049603396c2924afb843a2bde3b3947895e720e41cd4ae78e721d1c56fc6830d952b3e5ff8bee90e70aa4a1146cf8ec22b3c1a5887287e7061436783f295a727eca3694731cc92b3e44e87cf28662f2c9ff8b84958f373c1448d7493f725e410a820f17091f4636a818b0fa21c0a089c113061910a60d0842892cb27ec4b24ac5830e5842321c6950c852afe3af8fb70f492ae62df83f507b92ace27a872095631994270951a954712246f3462b89ce18aa54dc7552735248e49194be952f13cca404a3f9276282c1708a3e95231ef445b480182be2002140c2812aa910c610d95e8885710ac21884a2948f235437e41b98e9e1d340dc942104f1221e3af8886948b04fc90d4a4394862a8c1a583491631290e5a28ab3068a2c9a520c7591cd528f634a8b1e944b4e040f68340942711fca1449fd8e821d1cb07495592ae)) (q (ReplayFast.packedGroup 6 0x10cc9bb8b049ae3135473b94e9120135be26d89009adb07b49c04879910a21e26b5c21128bd35a6278932a9ab706946ad4d5f8a2a143c7094d5da12a1124825462b89ce540431545b5875615e42da4d5b834200b26acc1f709a1355637084d09aa7069ca4c4d4f884613d47b046e58dca1ba42b04d4d806e33662b98cd89a8f143c70d4d3f802e00a40a54939802624e2689c5110a1e38a2680c3111fd133de7a08fbc80071454288800299e716e42dd84c88b6b16ec2b043d9807a392c66240878a2a144404385b507b133b628a85130a1e124c72043d390860eba001c84d0efe215c41e83d300060eca662c5150a223312673c44d09d1336e23093d489d3144428784e899b3111c1da944919ab144428986390831333e2888513088e18e466783b689d31bec2744ccfa89210621e0c77f0781331e28a85110b5a0f421dfc5150a260efa662c07d07a532fe288851301fe106a65ec77f2b4132e602a83c0831f1fa477040838fea020c148818f0ef932b632282fc994f16b41eb4ca1aade53ac23d4c9f871e1a9c3a84c9381323c42646c6a50d9531a663482af0546455240ac0151029321e00b8025016931f688e827898eb0d9ca974c538c0e4cb462982d28ca7062ca8394be8c9f194c327875098df3c542ed8c5b81ae4c8a62cd17f230e45eca70918298a7035c14f4c41a60a0d82324c7550daa52fc98287008c8f19243238750850308643b08281073906f610680a3037930fe09d814728190e6e10c82e7073530f6066944a97971d9c5e54c3b8d461a842b04c398ee2504435086750d9508be117877927012c161768b0495232a440994c3782aa1a543b0839d10661f0c43d88e117ce1ae422586c288671d8c4f140738ed21c82038c43309a10006039800100e1238e47192cb197d0b6611f82d8985f136c20792e6985714541c485fd1f020b125aecb5d18560bb41738d3696bb2d7459d4b7596ea0b9c6a64b5d96ba0ba457a4c2b9a1652cc6fd48e391c64b5a60fcd1528a6382a60ec7cb24fa4a6422991b49837113c93d4c058a8a505a5f4c4db0cca4b4a5f2d27d251e11248da4be18e821cd43184bcb843a2c1a09ac4d30a4d02060408056825f04d4002812e9787015430f85652a452f06227844923012eae3b187591c192e9e27184d518712e5627184d518b1230e16f88c296fb135498f492ba26624aa2bfc5770afd2b763558adc96ab0d24ae34b398dc257da586c6af29e911c628a84709617145479b4b01874a3bfa3c3c1530f0d2b9e2e89343075d24ae8f3892b26060aa48b0486190c24482569c5bf07b92ae6274888f911e210247ec5771ce123c6225917491c74ba422491e290c315cc0208453283619ca41dcbc316164f8241ac57b01751f2e3e591bb089a46b23e5c451089e4a0a02ec40700b90fce10783f28e9b034c07a45c18b2609ca2aac76316010fce4308b04837315ac02a86f882272e5464d8345191101761f981b91076134c187831b00ba0de40898747128210145739195067e077c47e88f0859f3194638834718c10b3665a8c9b068e32220dccae703be0de41f9811300ba037c3a389410372170441a83410f9623f411380f501a6581a0dcc11312822b9c0ef83ff06f20fcc02e80df0e8e06e47d783410f96238c2aa88fd044e465409c81432aca03d20dcc11307e606e457381df12560de402e86ed059a0b3c18280d1157203d2167c11315ce077c49589411f2e0de402e87410e9a1ce43a382cf1573089c4a7cc6517160d2c63842cda46a47dc8ab85af28fd06e61f981b906360c3c1bc811300ba1d1c4a08ae7232a0cfc0ef88fd24e506e61bc83f3022601743a381b90b8220d44a0834115ce077c93988fd044e0b34b034835859620d20dcc3f3022601742f68b5501be48fc8b090fb240249cc20282a9037231bc6368179120924ae8f382ab260523c664d81051961233e430947290e7328c6458347198921c6ae08c6490c3233c58643f395ce0fca345d40f1e290fce1ff84050c1a24ac1cf857b11e21a2c2b1811300ba037c2f6894118a6088411383f311e2158c3a38311067e2f0447e8f6310e50fce1f985cb0e3e21821f9d0fd07e6435a430d0cb17ca218489a9191036a47f2430cb7b180a301c10b8904848f4c248ca411382262b9c0ef41b9806a06e49af8246909f15cc91047a7972a32d41a58c9a8cf746fc8e384472381044e20381128c4f03fc22493e287e743c48778c1b21f1044e089871d07e515fe2b78569243d13362b585710aee4b521f9c05d0afe044c341868d0cf630749ca80df0e9e1d043a3837d06f20c4c18f8bab165a551c9e180f101e60c1419e87cb11fa05bc24893d9109e133455c8bcb17c2253c01981c100d61e643f088cb22810c162c98274822730743a0873906fa1c8408984671286089c1f941138afe01749ca8c1d06fa1ce43a0872117562cb4aa3830509a60de446c80df0e9e1d3408986b3092e1274250848f0a0603c40798ba710e22fa40b68207097a411c017862721e254d486b4627974e070431386f9178646420a0d29f08a646e2089c57f00ba4e5460e837d0e721d043908bab165a551c182837906e603c4079840502821e9c248849916724f6421c8503022613442ab8f8e8f4f037c2bf805d272a30743e5840501e603c41ff84d3165a026c3a388fd10c253d45f484f50f4e) (q (ReplayFast.packedGroup 6 0x40363698700a00f0d2c4f54a47948e225a7fcc4d714b53fbe6be951b042e251a7f6c27705ad3fa63b3875b15293f9e8fb959724cd035606a83f89fab1b543698a2c9f770e0c1c48edd14153ede5448d53145d3e2e06280c31f153eae0158021004e006442d4fa98da61d6c3804fa783f61d424ccc2f304ae0c9c4cc8fa58d4e0cf2210c5130a221082462c75911893e8602e946e9f33161c2a04cbd997a20f27c7c5f50be63e2e5008e7114953e062b782ad0baa4d0c4774f31abaa01ba77fca27171a2a1a776c4d309ca135c7984d5587560eb46aa498d89ca08443ac8eed29d250ca4c2c9851dfe26327bfc4f11de53b7676e839f116700ac0108027003222ca7b7c37712e528ee1bb8a3a9edb088c9c14df58452057c6fa833e9ecb06a42834f6386f228ea7abca21171a2a0a7a6cb8d142d3cde3af85229dbb3b744974f3389c61354798c913137224da76eca3b06ee3b7278cc5cf13a53b7676e8a3a9dff3bfc54a4f1192e62e344c14f0f814654e277fc4d9151d3bce1d583ad1ec13bc636a8e3c9dc717cc4824edd9dba3b8c2a5855906f217a2771ca631dc31ddca0f4edd9dba0de45354edd9ce2274c525897d05d603142f993b2930b261426f84e5151126164c384d713093abe75784e709ca29f2757c98109c2261a752d187222e039c94c4e9d850e558a73cc14908d913ce27989b88827055c20984789cef086c0768e7582d2226c2194e718c220eac06d83f89cd70eac30283f893730674a8a491b9372246c16d891e93730b9c4dc4e6981b64c821c6c3010719399e353833f03da4e0a72fc5450aa20d326a2c6d31dda1d5433288831a89391e7238cb09c0338045704e5d843e588272dc4e718951c4e3a884c31c951c2e389870b0ea1392e327843a9c8f2ff49da8cb69c8b13648f74e3d89ca0844a214e0b8b6e16e43a84e0982a60d24aab4e0185ce328a6fac737270137869e185610b7a4c8a6efc7350cb137662db85bd28dd3706a8988630bb60b4a2bfc64b08751336266857f242a15949094c1f8cea19fc2b04b75983e2dd4a2990189b7f00f41d94dbb8852141a6d7c5bd1b5d36e602083b29b6f035406783e09b6b18ec17f4ad98ad216247bc4ad595b20d1c56a4daf87960a6c04882d69b4b034c16b4da18b7a22926cfc69502aa17cc06283f12bbe11e2311c6fd2756188a6cec15f28e1021631d808499bb029431845418a823a42668d29f22c60ab49204ccd84521fca656c0311499317e649944d07bd0fde04983f707bd30de7b787e697e3099c16b4bc389c604125ddc44d1e25097640682370c7603f4451877d04ba1ad2354c51b0d512e8623e86b096ff194418641db8af21792077c9b717e103a607481db01dd2d5e1c381530fad28de0629590896b50cca7484b493cb034c7d79323040e183ca3842c785320244163495d85ca17d43b190230865256e3b18f4d086519ee5ab867a916728ec51b802c90b725744ad802c909f103c35c46bb821232b2334d1890d7e4632320c215186d16862ad854d0bd1064e0c988b28b37090449589ce895f15bc2b4857325e112b62b4884e88e30d2c5d442d984820b621c6c6a7067d0c0e181833a869b4fcc31842fd90b6098a13dc27b20923eec17e82b3054e0d3476e42fda00e09ec3a7838d05fa1954238438d9f7609ec803838d095a0134101838f0722333419383451fce2e84087809b29210bf67dd827b200e0e342568203071e0bf417195b319e252441a28bb4895b1d3c1c8838b200212b432a8fa0871b01341c6838f07220e2c6688ce305fa0c9c14d82991fce155c79944ad871e0e4466e834713c911c61c7838b083f339468383471a4909ee74e8fbb2b560bf47cc804d03fe07c41c7839104f60a94151810f1eae3f9c18d8f19030a401c0bb8327177509ee1c783911f7656ac17e8ccd071633440268c5f04ae07fc0f8900704f60d1418d818517410bf602682bb1f31064e1c98b7e82eb085410c8aae8197311471084e51c3502162c483270b4222b4986880d04ca002c17e403f810a00fc7b6805b208210fc3208449178642aa042ceaf2082015c2b4803f1eda016c02083b3107a36741d180cb010a41e4a0081931f4a3bc4096c23900f61df2042c0cb2082015c2b4803f1eda016c02083b3107e1e0c41e930d1b3a03941d18e790a1a04b404082372afa098c3be8fbf0b3e05c40ba80c300fa021417294d8825b032c41f87831086230442387bd107a21a43bf9041007e3db402d80411b3a015c072856908ea39e428b851b2156367c35d889f025a3fe40b781752166422c236841f083a12b425784a30d6641842cd866907861d5c23846bb819642ac6cf8843118220f4406877f007e3db402d8d9d00ae0394820856908ea39e428b851b0a1a4f8c337867102de082c35986bb094611b485990611ff20f0c1f483eb1f4e0bf4b0182fe978740548454a4d81ce2f0a01fd0410aee010c01f8f7e8c83114c2238a4d1e610d8ea7b88ee81970154830403f9b420d8c065803f06c73e941518fd4807f00fc3208ef0807f42ac6d28d9d1b3e02341b18ff9007e203417f83531b5d00fe01f857526b50d8e04683631b5f0f2c6d04da59e623f541578ef11b2b02340228d949b4342941588fd49b3b03fc07e8d9c9b3f18ec31c8d9d9ff242cc8454d9b8c72107a6cbc7770c6135f62729582960b) (ReplayFast.packedGroup 6 0x6405c86d909fe3e5c6aa46d98db20eb427f8ea712263dfc4c3821b14ce1d7c77984d32866228441c87c48f031e0403747c58ebe0de4459839b12d91b6627f8f7f14ce1e1452f892f0ebe4fb4450883906f222cc1cd89d289ff296c36d84ff070a299c0038a51080614440158021004e006453186d9093e122443f885b109e29523dfc3fb14951e160038a508db31d741d68f8f11561b1634a86971e9a295227fc4ff14b518f64f1889511424e3441c839b1dba282414482dd210913fe52f8f63000e149c53383ad14a22df452a8b8d09fe285a293c4d514a113fe1a3904c882f165c2cc9348882b103c9fa43bb8d2e285a1d0c3ab075a134478084c8873b4c5c7364007800e299a0f1c05d1b4905fe3b793c4800f121452a8499000d03561d580d4800f001c7d540fb8ebe29ea003c0fb000e1e1452d417d90d223445b1400781f605540038f63026b0d2c8294007826a13fc34a851301f61bb421f83a102fe1efc3e187c510ee20cc47286b92b0a105402a81e301be1f340be83830ec21b0c36285670b0e1ed433888d111ae234c3cf878300da3af400385f311461b6445541e390ee1ae420a95850d2a1bb421f863d1ec61d841a5839d0d861b142b3867111a61e0c75e82ed092624ea0bfc13501f61a340aa83ad0f9a05f45f3811f08da13ec52f417d9ec603ea09ac0fb0d1a055434a86ed087e0eb43af8217026a037c0f187cd02fe05f408f846d09a6149c44c887b11c21ae4ac286c30d8a105402a85670f6a19c446b879f077504d627f80fb042e1d7c0aa8513026a047c9ae8417031a391209ac2170d1a055428983ad08da134c2938135082f225448984170ff61e3c06280c312fe39c44b847fb832a0dcc4ba441787060e2476e8970826b085c34683ad08da134c293889910f61ae420b84150ebe055409a896f07060e141c48edd11660dac4fc4135842e1a341d6846d09a6149c44c887b2b0a1bb47c58907026a1f361a58f62826b016410b81550d2a10fc1d08135157e221c09285670f6a42d433847b58ace1fec457478589ea3bca331c76f207113fe07d84ff075a1a3473c4135875a1d7c10b8ffb02fa196c3e1846d113204d231ec20b0426244a2fcc3ad0d2a257a154d137055117de10d895a883b0eac1d688a72b2a1b4c7db42a9a46a47dc154915687e3034c5f843cf8eb20e6c9bb89e281f7126407d43cd875a1a5434b8f568543095c61e41e78a26144454040fb81f6124c52f40fb9f5629ac07d84e50eb20844a1988951046251c1d583ad03ce0a8476e8a0114b6354c5158b9113a50a869da834b14cd079e0d4851f075a12940f3811f0f09098e1d68a19171a29c20f3c4e50eb20844a198897270e1f3207dc02b0042009c00c885b14ce03ec0f1c7c311324d7207dca6b128e10fc1d680fb171a0a84131814908da134c27b81e30d2a29520f1c3ad171a242c3ac82172866226447086c30cc61974362887b0742078c0f3955702fa0f3435c8a54879b00cc2c180ff26761ed43bf8869114610742fb8e892b09079e0aa8a5483c71d6410b94331132238436286c3112a220c43d889d0a1e078c1f883cd02fe079c0aa83ce87e3085c3ac9433112a143c0be941503ce0f3e9998a8083c71ae454086d3288e078c45543cd8066197444c887b113a0e841d580ff26761ed43dc877f10d2210c6cd841d11fe1b4cac288ab00aa3a2481883cd0ef9098e10b8759087e0e841d689091e22260c0aa955702fa047c019846d09a650cc44c889510f6238442f95850d72098c36186c50b0e015407f866326761ed43bf886911461df44578d9b079e031c2fb83f0854329ac4a3854b004e15641a58edd11660ddc4b885f9122640e43bb898906d625d4150896d0bc60a2416f85cf247d17e64b880270ab20dac4ba82a112da0a2416e92410d7e48f207dc0fb06923dbc4aa40fb842e1d641d685f908da134ca19889911c203ec7048a168bf3047c0a4817d02a625ca07dc2170eb2143c1d083ad103203ec1318a1702a61a5c5aa95212ac205f4361823b01fa159c2c48053023e00cc99d846d0f6a134c986880d114650cc62a8a2d112a17e4aca42638c7a197436140fb903221ec10b86b901f605f40a9900e81f7085c3ac850f087e0eb408f803308da134ca1988951142098c07d81330f6a20344dc898b032a403c516c69716aa36d436149b987420eac1d68d5309ee25d44848973032251acab042639106134c019843f07560eb4a23898b1aa613dc4ba8f1112e656543628b5516ae5584160858301fa013c13181330f761fc24c5c4851501251e4a38a6a92f31d7c1d686c30f4a257e34b8efe928f196c4dc8465128e3b744bc897d07560eb49da84e51fde0d2c36686d30992257a4bcc3ab075a262c2728fef0d9a1b4c2648a8c928f26e4232865b0a3e0eac1d689470992261451688b312f2501c44b88a111aa20e480a88fb1f520d2c4af4a2d8cb628b2807c4851439251e32d851f0d9a251ca8a89851fdd3c461d686950d2e3c424a3c7410d9a1cfc3ac850f07560eb40c381f503ee12041fc900f09ca251c4c58971130625fc10b838902aa1a541ab500f8d9a196c7f743578bfa0d5a516c3ab075a3fbc36686d50da613241b58a2c9373196c23289b91ff2403ca038a3aa01f26e43ac88971142235441c900f042e28ecb0690159f522a32807c9b912be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe341808373029a07f47d2840f04ce075c1318fe905b60fe41b881e685b7001c1c681f50602009c2ac849483cf29cc53a896f12fd075e00387bf01aa075c207849d000e0c047d2826706e60eb41d58d5303ce282449b8a8906e2261420393db05c62a2a0f3c00706e63fa41808fa504ce095c1c6814d075a0eac6a98b8d03ce08541c18353096a2a0c505890d152a17f43698371130e26140c683e90f1e1f543ec835705b623b444288030d321a6c9a9874b11d112d600383731fd20e340a68215070625bc25a943309ae29aa25ac00706023e9413388a110720dc4a36897105b625b2207c007071a05341b983ad07060eac6a989af136a1d6c131840f1361075e00380d50f7e075c1c6830106e605347d28267136a12d424e89b0896b1d6c1d683ab1aa626bc1c1840f92de0dc44b441d783ae03543df800706023e9412b838d029a0dcc10a8383075a0eac6a982631fd2103c4f18895271a1074504896f06e225c220ec2e11879103e0038373071a053406f83ad0756354c5c681e707262a2451f8a9507d20dc44c34263893a001a0ebc0d50f7e075c003802707560e3418081f503fa3e94131841d07f1098e003838d029a0dcc1d683ab1aa62e340f38215140629cc53c82e104c60fa61c1818d0d79098e1b8897e83af001c738826281ab1efc10a8345000e035473881d7018a2864131c9a304ce0c047d241d78f7e0d1450b87bf068a085406a8e71000e0c041b98fa504ce268c4da89150eb6101c1d68b8d000e0c047d2826713560eac6a989af06e626d44d985f30da607940f08007093a125c4d889a709ae12d420783eb0f2611da06aca1703ae0dcc06a41d7817a001c01385590756030c0628a03071a0c0426040d5942e02f406a81d71cd6101c48f80cd1261075e50b80bd000e009c2ac83ab03ae0fa448f838d0602098c260c1f507f212563a0948287d3001c1f48263093a282a131c75b000e07841d683ab1aa6033453a8a7304c629dc24a82e314de136c207944715e6222a1f4c40114bd03560038027141e2514066838d060229e40fa80d51f49075e50b8007004e0fa40eb8a0d071a0c0406681f51f4a29dc06ac0d5083b1d04400836887d30e4c97b8eed27b5075e50082e3075a0eac6a98ff927b503ee3538340800f001c279897c800f075c515802b000e03ec0b780190352052c20e821714ce1d7c1f483ab075a354c5288503024e138c8eb91cb0946111c5c689f7142d10761f48a5e879b00dc79840fb87d20f340eb800700560084013801907560eb45158a5f0db2216c6a985270922107407d892f09e625f428180b32302028c26040fb81f613ce0eb8a2b06ea0f3207dc021003200ac013885b01be299c2488a550d2a107400383e914be1b64293875f075a0eac0eb8a2b1aa625f428180fb25b64b24888889900aa323c47085730ad21b021f4c48907d2107600384ff14a10fa61e681d714560fa41ba897c87d314b40038a510db213740d4802b0042009c00c83ad093e216c0a5812723ad0f3653583cd0f0a136c36c43cd8f8a15742a580070d1e1e145338665079a17e42798649083a0fa43aa8515075a1c0447686c5114d17e629690a6883b14b496f43cd8f0a299c33287550bf2192428a81d707560eb45178fbb079a354c54486d30e0223cc47688e1083a2ec42fe8a0b1dba0d1c1a58a2112c226c4180826727e117e62fc862b0f8b1b4c36c462b94ce17e43c284e11e6e1d7c31595188bf318ac5338785075a0eac0eb8a331aa62a3c26a8f37113223844bc887b0bf2147c2ae854b000e1a3c3e28a27171a2a1c20792e708f21414251814d14891f161a387bf86d622ca315ca670c561e12324c78514ce18ac3df8a5f14d6192436cc1d707560eb45158d5314b51926533878509c23cdc44b88d50ebe403227fc4ff25f10d5e1c483568a5f1a5c297462b8cca29aa27fc1d707560eb46a98a2a89e70eac29692e28983075c1b989c6891b017420543bbab1650fca0341d794ce13042ae854b000e13fc34783ad03ae0eec2798a5114b619942468b8d14aa14b4617448d800e294426081d70776299c2798a5b142e1a5c2408a55091a136c3aa8fab06922ec446f88d52c3d0eee1dd897c83af18ac1dd8a670982261c00389810cca3abc3aa86d50c922ac438081d7188119261dd8a670982261c00389810a123b744b8828912d918ae0038a670982294452f8509147514be1a48ff48a131b5410e8ab08903105443c8d6e877706a42ae854b000e13fc3478a67005600641d684810776142426086d514b6294436c8be91a8a052c2468a54898313fc53543bb89fe0eec36a8a6a890329ac2738a5087771f141d583ad09020eec39f852d099112061d583ad0e6a14bc26443bb8f8a13fc1c28a67000e0eac1d684812a2a13442698741098203545358a5114961d5433285150c921c0414388d528de28042fe87fb117e2e341dd44c18316001c27f8a6700560084013801914d6294449787550cca0834315849f10b512060d4855d0a96001c27f868f14ce009c00c87cd016612045358a51125e139c3328ea489030eb40fa848103f2146426984c10ea217b43fdc4ff14ce001c5358a5114aa1d5433283098a260c223e6c4050f8b13fc00383a10d9a1f1236cca67000e1b623e2c00709fe299c36cca5f14a208445588a6a89ff13fc1d68ea7004e) (ReplayFast.packedGroup 6 0x166e01482dd05c2166c4e448a98dda154e2d08c870aa5222e0519536910b1e8cad24883843603aa43cc89d086506f69c381bc90ef199409390d490db0ba4467485b81460b9c7a345c78132171c14e484f84362ac2400d54701e917f605680af0bf91ffe0c69447274253523fdc21b287916963ff83c28b471cec39c8257009a081c97a815f0bfa39bc13c45338b4a14cc2d147d9a63a3dd2003c0071bc11f4e0038c1e8f9b001c72f47c5800e545a372c0070dc90d36003834c8f7f001c6ad4793800e4e420ccc00703311e1e0038c388f0b001c61d4767800e30fa3adc00712211d2e0038ace8e0f001c5c24705800e258a1aec00706b908c600382308db3001c43646c5800e5592360c0072ae11af600394b68d33001c9e14681800e5042324c00727e518f600392f28c57001c9cf4255800e0952308c007261517f6003930882cb001c0b2402d800e00b22b0c0070ac117b62f692228bf3176c62f8ad318b5175e37d85d68bdb0abc158918c8b370de44f9455f848608fc7d2455d83f23e9a2acc2111189154e11e859a8a971b845594527843a2c12256c60717e10c0e2b98bba834315dc2564175843a05d20b1c163060501c60d0807089ff1d9c5d544fd811a31d2279c007057200a4a0644c1870e4d8a12fc25f131d12d610891ee892b082c5d7448184761e1a20ac043268d103e3ac88a8879f082c54d435f868a476a06dc35f01b60d821d6c19d09ee51521cdc03d2b490cb63ac852a81b70a34196402993fe08fc1208faf13fe036c014840b047e09049b642d98eb60e6a06dc0db0c220b62014c9ff048600a400f8025047e090400b95492b1e544c9b682d10e8e17b43a080bd03ee245c1b483ad079e2a5c24f849d149228a44968a61142a296442d8a650a2a0e1436d819504261d749b143cf847e00946e043ad93fe08fc0128dc113fe563c11f824105a207dc3a083ad13fe5524ac7823f2a26090416880bd0e8e245c24981f70e82134c1e743e98d3e12021e7c24304820da4524897b145224b450a8515031608341e7848914a50f3e121824106d228a41c28a4f0abe00a42378159279a1f5c268888b120229621d6c55f005208f411f84cf0926127c244843b1a7e09fc4d689a5135225244b3812714d1089611284fd03a90e5e38387230e09091e0038246821b18ec086866e86af1b1c364875084c718b4317864681ab137427384e31cc100ae108820f041a2d02013c4e50e05008626884cb0dc2142a00cca6d072d001e4e98007093a128400c83ad12c100660038497093a0d5c13188b3082a008406a8019127624d4499876306ee0554a1689128033001c24b835704c622cc76e802101aa00643b185f7140e28141bb8155285a25c200cc007092e128424e82631166105406a802b004e006453e83770162103c4c343ad84c63b7420a8021121e17dc4a9426384c6001c24e84a1075a0f3c4b043ad800e125c24e8263082a08541d6802101aa041458284d307d1105613180df01aa49a493380070d6643b401b805500da1e8445b959d24e10eae2b983b484c7008400382e90756008416f82eb05d23b7448f4021800e125c24e802104c60eb653e80d5000e1acc1d6927124ce49a49368eb70892111c8fb91ab064249d2207c14b024e028c89143e99e6624ca010c007093a15742a585590aa6103c203802104c624ec173962c84c70fa4010c9a104c600842a98edd203d103e003849d1526103c49f84151dba283416e89e6882b24fc17389e6881f001c06a8c0320ae22ca1e7c0d51795098e4d083cf04c6101c00386a7296a075c48d840f082a127449d441581aa001c08284d31dda3ccc4a286811265103e00386a7296a246c06a8219081e1d9c583440f800e127452f426384c62a4c1e783e981aa415a1e7c00711661dcc76e83cf281235b407d43cf800e22cc73388b3000e1dcc35386cb062e0a121d0c69f08290e3635382da81ab0354003802b0042009c00c84a110b50356003849d01a9075e3b886ca81ab075c0038407071a0f3c06a83a114450f3e0eb800714420e861a283aa81ab0e34003849706ae075c1d08c03042e001c24b80d511660d145088a1b144e1b5427094430b9e27021d0c21701aa0eb41bc88b3068a284450e8a1b0fa6501450f8ea712e50e3600386a703ae101c24b835701aa0b6c1c683cf07d21b2c39a83a114be085406a8a6b1e323f547fc944287d321544d043cf800e0eae60188b2871b001c5188a85152629fc54c82172bb21f4c3ac84e10daa225c54588d507421cd4365865b0e010d5e247800685b71da456f41e7851245220ebc0d5000e15742a585590aa6125c24e81d705060a140f392fb05c622cc48d821505b62bdcb1642db842a009c2ac829f06ae0b6c49343579236009c2ac829f04260b6c57b8a2e85b7246c16d8af714f90b8e1878e6685b70eb448d8af714160a2491c9237088e0c7492041e7800e075c24e8497091e03540138559053e0eb47388edd29f60d1410a8921142228844e08a19143a286ca028767079e1f4c4b98a271d4e18f20ebc007093a125c24780d5004e156414f83ad133624544ca89ab134e26c40eb8edd05ce500c6b883cf12d226bc75389b483af266c00383ad2812265c14482dd244a48e491b8999088e112491992410632467206ac7bf068a285c00380d50f7e0e0c1d683ab1aa6)) (q (ReplayFast.packedGroup 6 0x3dac98a8ea88a3b3afc828909b01fe3d7a0f9c2010a2e146c0f986430a3a0614251451d8c8601b401f85170a3214749e9464389361d2439d86ca8a3b04fc281449b80ae01b401f846500b611d423b900b08ea016c23b849b00da00fc1c0903d00b603fc0bb88a9006601b401f85170a3201bc3ce87b9025606a49e0449b80b611d4750847783e608040c280e500da00fc1c085170a3601042b484770a3a3aac224849b0945147602081f30402061407285170a3622a425186b3278e22d43cf884500de23fc0bb8449202d143607f88470f7a3d9409944db8ae63df226ccea127523afa25bc51b0a323a5c7e08eaa894f0ad4acb4473a6be11ca0c6c5790319126e35994ef076911de0368465007d11ce01a805300dd0fb607e813087d700cc037869309b50e0e42488690f1907ee99e883d101a03f431d8f6b0ae64cf4a68884306923ffa0dbc1b7008200dc74341b79e3a00cc75041af864e1aea0cac04102664ec41d8418d8b7a576a0a4c63b0049051602887808207226c0b48882814f2d642708b6c80db080428b87490a3201b40818d211c52029c20690b3028a05241b9837d06f21a340c68dcf189637ac0ca81af067e38cc6d6849b068a2f620cac5170e9206540eb8e32832b083c28b85191c521b6c1c2851d1c26146c712850d0d2a1d844f58837105e20b441188a7096e54fc1b083ed1aea0a1c42d9467169905260818517028a029c859840d0a3238a42398e3506ee0dc46f58dcf032a05247a941af8402145c3a48347035d05261c185170a3238a4369851d1c26146c71282010a1a1d240aa8215029223ec1a281af867e36b20a4c833106e21ec41681e908ee0fac25b4145835e0df425340a7814e040c28b85191c52146c71282010e9206341be8379035e312c6f58149023e0514188800d17b20cfc0aa87c1035b0d146d64149814e134c1be81af0d1a11b2053c1030a2e146471484d3040207cc0fd87490a3a11cc253814906ee07546f5939308da0c4c3438e33067e36b41a380a7202d06360c6819518960dd46e74103835a146408190a908e601b41bc82b1036e415a158c9e1186506de239873b0e86134c0d7868d0e42177c2ee8519068a0d2c0db8caf09b22ff20dbc2010e92075c3a58db0835b040c03687490a32190c1be84a7035a0ddc0db834b05621a1c0eb464380da07cc773851906fa415c0db41038932146408181ae89b7014c2ce436fa94609da158ce2d1c7506de6f484d71be1040e1be82b080db040c0d481af0932040c036811f0a2e14641b78d211c5238c45ec818d0416136c6f588b9106e1f3c00681b689b7040c0d4837908e50dbe081873b03e6146426c82111c56347cab788a1107222e49c08de8820701b4081836f0292129e28b851908bf0ac47148e3509b6386a1b7c37d02050ac615884e109aa38ba158ce2109ae3862102c1552ad906b65f58bd68207304c6268517189606c41588c3280db134c3a182050e7607cc0fd806d03aa22bc239845f0206304c62685f3094e1c842e581ad1702085c48282eb01ea2b0a0d6c74308e61cec26988af0be61d8c25387210b96146462481ad035e143446f886d18660dbc61883850db6126c3218c4e91bf11cc10e83791865129e239868d035d06c639d81f32701040e26981fb03e601b40ea8473035e1a3426981fb03e601b40ea88af0a32117c26c8e2b0be6347c08181b108e61d0c39d87210b9621b41bc8de888bf134c0fd81f300da07542398103115e145c6908e31189617cc0d8845f0b960de44368dea88bf040c26981fb03e601b40ea8517189606d47188efb08be015a239c5170a32064603a8e351c52137c62540758322314426b8c4880db040c46f851909a6145c0368075277611cc3ca8e351a4238a426f8c4b06ee37ac1748fde88e7145c28c84d311be01b403a93bb0a32239428c819108e6135c6248377056237a2239cc5106ee37c4158c2e915f5064626c84e51c5d01d63a1873b00ea1c82036c8df0a3214749c984d30e861cec158806d210623cc28c851d2726145c9dd88e91f9101b646f82b111da03fc28b851b0a3214741d384a71c4638ac7148e111a3e295c3b189011c5e13942e78c491cfa102c06f84991d763f7c5eb847300660ba40368de90f2e0db4063877d1b9a06447ad490189a61d0c39d88f291db134c3a1873b212e23b4479c68d0e4123b628b851927763f3c474c61f00ad239668f84d71a4d0ac646f851911d2239484b82b1212e134c3a1873b0e42426c37d84511c410ac628c88e5063a3da4158844f20790ac668d82b11f9d23a60d785190a3a4e4c28b9075088a386468d8e1b1c3a135c710837b1bca0ba47e448df8bce0df446f48e5894e111470c48df918a22cc269851b0a32236421e846d035f14640d788d391a6138c59548d39892135462248c58aae15242f248b38e36179a457c5170a3214747088e1309b2310a454c05300aa16723e2c0111e511a1631c863b207a42cc7f541af8a2e312c28b8c151c3506b60d781ac82c757141338add04a2094c0b186990f89009e3ab85cf004d19de34f93f48b3734946f782e91c6d154e34286770ac10ede0e39326873b01041d841e7873a5682080c5770086111c08040258ae6113437d8789076d005e496855306fa25ec4e7855306e628a405188a90aa60df401280170162166c014824103cd) (ReplayFast.packedGroup 6 0x2041c08ba0926b0a142bd8f44926719ec47186bf25a524c65d382e917291aae35686ab0ac124be87082a321d11b96372892d8f7e133a47fc05511fe18fc41f82eb03611fb63f6894c8b87170c0404927968e0bac7064909ab120d0e1a182e91211248e14a856084bf0ba482b825e8f83395c62b8e5107ca393a12fcbed04be3992266c4cd243e486487287c12429248626c845308a24b4248fce6f01a60ae4014839101e6046446c879303a611b4251491b8b720d5a476c8ed1bc9245e6d782d2922b16f42b0491387220b2404a83cb00da2446011816c921f0a8c157959b229924368f882a5227d242e58c82eb1b4524261758b40920f0ae401483910b7a0b2c3cc435f85ce0ba41af490196f22dc471e8acc812b0d9404a83ca91f723ec1758e072bfa383247dcb472bfa2d02479c37d0bcd23b6174937c91d31c3438a808091cb174c2f348df83de07f409c81848e9f01747e240dd8122037239ec73d0e9e18c236ec5e90dba1582468c7710aa622e63c286ca9163430c8a2916f0b3e45a2457cc991902301c661840f1991021635f8567010911d625584750bd122a66c88c291aca3bc46c5489f83161562434cacb16622dbc5bb840f16211b7e8d081772489167e36f82df0b3d2026592834516851bc637882e705d637b23f5c0971e291ba64b58f968c1f183c37447e5abc219523eac57b1cf51f0680888fe8f731dac31895bd03be192433a95e08f6f4c8420547af968e2b0459d8b3d131a2cfa3ccc1010bc51d463a882e92ba51e361ab848f086a1d8626c8177118d1d4655382eb17a103be07782eb148507ce12b804d03e60cdc25585608e9757e48a947498a0e142c37296088e87121423f87428e8f1abc0b583bd0d811d0e01085028d7715ec35d473ba58a4afc22891c48e27077c40486988e17133c03a925124a61afc9234703979a0ba45ed46f78e7e1cd436546f1a9be2d3a374c7470e7256f40ef85b71f8a1f4c36546df8b3e0bac7c9435f86be2c92195c57906551b6e2bc85e90ca3177c3b5800d0e121942369c5870d0904063c281008d7737642f246b7a7ae5142342c5691ef119ae12b95888b3f014c2c480370ad21fac2cf82dd2085194608585608c9f06640364647a4064bfc94f464395de2bac1a38afc8c6f44f490e91fc81df26dc4de80ee855747f491d82ab252d18ae2d6933e825b22c409687a2898b13142ae41a38dca133a0cfc1a3033e00b230dc345069636c22e6c2530bd116760f7949c8aef0e3c0af806c8a7f1dc4a0f41398272050c279451d87b61ba46ac83f88a3715dca93451980c2017c03640598ae600f431d83a501fa114c99e84db0a1a20f4421820b275206ac40688c11ed60bfc33881530daa1d54381892311aa04b402c87d48a2f159c3d7450d88a6227c9d883aa89b3136428691d9089a4722286c4410886474226ccb1323bd12de38685e884c71b546be400d801a098a1abc00d06ad12ae0068e0a893700343894477801a392a23ac00d0e150b1e00682c688e700345bf446b801a27921f5c00d16650ef60068636870300343274341801a191a179c00d18f9081e0068c9e8403003468c41f3801a194208cc00d023105ce00686de821700349e74101801a18aa072c00d02150206006875080db0034103405b8eaa587202bc5670ded00fe1a58bca801b00fc75088fd001900fe080805b001a00d402b858d0fce1e7c01f806d02de3a8c838406d8e761d240b9403f801a566c28c851700da00fc08085010dda016c39d87490102114c072816f02e71b2c9e940e58b1a1f9c3cf803500da00fc751905d077a3c8a02bc5190a2e01b401f81010a021bb402d80e5001a00d482886850aea09343f288c10cd61afc02b410180b60394006806d007e10fc233959b1e3a41440bb800d2b0222a402b40818c72040202dc06d007e11ac036803f001a145c28c805b2b3610fc0b9405b801a039478e81770101003602b805b1d1a03940068f0302ee07ca006c05b023e0034765806d095600fa0f9c06d007e3d642b486271ed20e048598f7b09b63d420d8c7831d790396072805b1eaa06c480541b788a6566a0d8c11f00ae11dcacd843f0c35039602d8f551d3601b401f85170a363c5c23380e5094605bc80581b12052020602b808108e6570a0d8c06d007e0ef480b84472b350396359803500ae039499a405b80b607cc0368459007d016e02d901700da00fc28c85170936016c81481f3087e18e4805857308ce06dc1d58843118219c4376850d1e2d016e32182f303e608040d886b7087e126c02b805b07d62e743d086bf108e23fc82842f3840205dc02d420189363afc02b84750d7e126c75f81f3087e01b401f8459036e3aac31c84d8836307cc21f849b00da00fc02b805b03621afc22c851c8363016c24d87490e761b2c02b86b703e610fc10081b102ee00cc179830f067e40145e280fd064e04c42ce87b70f321a4a179c05b036205dc01980570ace4f2ca6d859c8363015c072849b04a607cc21f8ebf0ace06c42ce83a51d2a0bcc74b823b0c763aa429f88d10c2a187c45190691d750bce02b849b1d7e159c07281f3087e0bcc25b86390de23aa20d8c05709363afc2b380e500b61d2439d86cb0362094c35b81f3087e080412b82370682064c34384b7075218e4754853f11a2228c2d385cd2bae3aea343c63b064e))) (q (q (ReplayFast.packedGroup 6 0x196226bc28504a63d3a1cccf4f283d0d961b28399042a2aaa1ccc365073220bc41180a716d2522459740a7a09a029c26a84d716c10d965a08b3b16322d14553852f168d0d7e10b8aa686172d24112c2e71bc903be1c0846c80b70a1402d830b289a0ae4014831b04a609441bb871302c60df4a3782d326461e3412b81f701ae1674077849d081503be3a88b7506ca03bc1af890b0d2e054c199881711ba2ec45ae80b50449167e809946e8a0b1f4caf0430b80b6183c14282b900520c6c187825304a21c4c18e816328de0b4c991826b01ae13cc058830b2876513420541e78d7e079a185d3230b3a0c2a1dbc5c908b23e0a185d32303ee07f408e82d304ae51bc15c802907221414247849706160dfc1db82db02024f9412a83811f061722185c30b06d21bac21a450581de0d942498b5d0a5a14120e5c1cb0b3e0acc3b092f08b3f45ec8c5859f21911db695d92b7220e23fc9614761a4624b642cf911a85d30d0c917916908a60ba202dc05b05051cee5bc8ddd12011c5e134826b04a60ae4014842f085a1c1c14b85608e07441495792b7256a45a40198a4c80b70b2402d836b279250ec1cf87b6856f1c0c38b82b30c36446c97082b725e11c5e8bd90c923160adc8be47038d7e1c0c38b82b30c3607ec9544717a2f207ec8b24703a25a0acc8f04059868648bc17482b320424a8495b805925751bc60238f9c8d9b3174ab38e6280b7016c378461ba5b21afc96a459b84be0fa48bd86bf22f10fa6224845323050ede3b4876d06c90d9e08c93cc86cb1d445ba835f1212242a12fd1252262111c894405b850a0a0c16482b90052094c38982510636016ca488e6f048d016e02d8497080a0ae401481630506095c381859b06b2097c6cc89511bd50d6630d835885d345a48b790c322d60ade25788fe80b7016c1428253057200a4141826b04aa1c4c1c882b70e2e0204134837306fa058c18e831b0c1e0ba41c080df08fa4f3435886b311b2515c4918703024e0d9415990d323c2474c7cc91ce86cb449485d9127095e40da1a1d12305664712174c40504a2557c28142b780b60a1412982b900520a0c13582550c1e0c74390876d0ed24f94164826906fa058c128830f06360e4437482b7063a0c6c251847f00da03cc2cd87030ffa0d2c1ac42b784a21ba412982b9005219642b082970e0e047446c8940839748c41599146822b0ae40148e6f076e0d72038c7611289016e15c8029050a058c18e82530e26094418d8391050609a4164807106ca134c15b878d00b6128424b875116ba12742478343022a13fc10b83710332072ca1993c900da225c0b688d50046046463a8ec70cf60d9c17382e910110d9e48583e905d6550c59f405b850a0ae401482530e2601c41b282b70506095c0b18b750e760a1415c802904a61c4c0388365056e2dd43c68163063a183c5ae866500b6127c077922e80b70a1415c802904a61c4c0388365056e2d745ba878d09a60a0c134826b04ae058c12883910ef60d0c1b3850b043e0dc41ae93c9052e15841c08f37112e235402d88ed0d9a3b1a476c66500b63cb46ed478d924e0b9c1748b7686cf2dd43a880ef06be23ea15bc283059209a413584051ee60adc24b850a86cb01c4142828305920ae40148163063a0c6c307878d0942125c24e88ed0de10456164826904d60c74129830f057200a41c8837f04660a54149836506ce01b42b087850e0e045432c48ed9f2e3dcc1bf83ff06ce176c26787fd0e0623b48c9895291db248c48f812711d9248e61982e91899247e49880d5189523b689582b323b91ff628288ec8f1b01c41428283059209a41358257057200a40b1831d04a61c4c187831b0c1e0e4415b8b750f1a03bc24f93d909221dec3fe870705260dfc10f81d48ffb008c0ad8c75023a02041c086b08f1b14145ae873b89321d441af890b09262422282c73b056645cc891845122d90ade129830f06360ae40148391080a3e5c4a08f730ef60dfc14a82930ac21c1c1c0811c80e30a1414182c904d209ac15c802902c6094c389825106360e4473784fd0e0e247c2508497093a01c415b9327076e1d445ae837102324f2414f8ec70aae1e3428243e99b8e37fc1f48e048a0b0c7418d894480e313f415c802903a65184282837f00e2248a15bc31d093a125c04d831b050e09144a4894d12a60ba46fe8df917aa1d8c2e78217056e51d43fe49539bf62f8c1a28db2929b037c07b84fd1cde0b241c880b901e60ffc0d483710232176c14f8ec709b2231c2ab878d006604ac194c3290001252618e831b11da25164a28949089e114495c4949a566114c9604945a64a46fc22691c2923f0a141418269057200a412987131cde1c1c18e825106363e74737828304d20ae40148405048e247a492c9251289251e86382a521d125168d182a5225924fe8b482a5248924d649a84511706113c0bb910c926b24d4020845325de445c96f8ea5049124d688592cf258e24d48bb4925924a1afc1529130927745cc152924c926f4924152916e926b00c40738248920f491c152916c8f33448c152919e8c1f0a0c13582b90052183c142831b0af60e441878251126a241c24b87992646155c2dd85b9091e07dc0fe84f3023a10d49a784ce926b0a14128830f0506099c13582b90052183c18d8935264607dc0fe84f3023a179c1c8870d0e2a) (ReplayFast.packedGroup 6 0x1860f781390fe5016e2ee876b0bbe1c34025c6ab010100be0178059009621bc0ef88df2645012e017805900960bc41c880d31f5e089c0309490805f016402d8029005d03661c882d32646017c14a4029857200a49c181ef05a24c8c2c9860b0163154caf0402f8096016402d80d903be0b4c991805f06f209dc0588c05005e44cc18d831d06ee115c28480d5054e0a9433440b186de365a017c05b06ee01640ef932301ae012c02d80d90c6a0b4c02f82770a8a4e541bc8c050fda115c1c180b10e8a00bc09382ef0926012c1f7875500b20f3c153829281b30e440698faf045a4dac030c2d508d600440e286e880b70164025805b1fb24db4a27805f04ee15142a780610ee20c2c25b941e80c3016c0258fd908060b9a02dc05900960ae4014839101a651bc7d782d50e8256f400880610d32016c06c8201038a3dca06cc05d06fd016e02d819b0dd1016e183836880b30e6421780591bea0c44666405987320ddc1cc8059085e21bc0ef8d97009603641bc936b050e0fbc9e2836b0ef2058c02d40d9811a10ac31a84fd073210bc43781df0452012c1c8834306da0714452854f0aae1244358808101b216747f64343885602da0b1c7452ac6058c1a1442f873210bc9b58059050e012c2668773283e0de41f783770a5e127402d452f892e1d141c182ef024e0dac32b80a30685133614384cc8a1350ec22b8379079d13360ef8d9706f20ddc22b943b079f0e0c02d83ef0e8a0f3c44a882306d652fcaa782eb15ad10be215939d073110ae1cf83988777142c28384591aa50e6602582f1080e012ca4643958ed2081a1c1ca9d05d62e6a185c607057200a41c887710f0a020202cc5bd00960c2c1b987150e1a0de41e5801b00b20e0c7e14059857200a41c886070bbe0164629438386e60f2c00d870d06f21c542de82b900520e4402e8daf0102042c13b86ab0bbe5232185c2870096179c185836b06ee100c1b2ccb719622ff4ab18c9486872adcab18ad685cf380464d82e7153a5734572430b85d2012c178cc9b05ce2b6a174c4070bcd0a56085827682c70bac64c405b95c20bac66140598102042c35582768097016c02c944f03de3b9c025411da27247aa08ac11d121a04540b188ff0212437a0b1c90d023a23fc75e892f21ba42f486f83831159047689d82a523d9045686c920511fe481a025c05b00b2513c46f82b90052016c02c944f022a012ca0f876b06fe1d9c3ba86070caa4db402f80d703fa07bc0fb94670c660a14128870702c60472149d13301361334151959b249d089622784d88267136422992d28097016c02c936d04d6513c02f80d703fa07dca338607057200a41c8863302661dac340837d016e0e04696811d09e61c1c025413380b60164a2781f7057200a408a837f0ece18cc0fe936d00be035c1428707023a0c74128857b11be016c3038403081a03dc15c802900b2513c08a837f0ece06a42e5936d04ce09ac02f80d703de07dca3386150722058c3598771092e123c4688381086a16ec05a86e509a604cc11282e71bd6086c2928899112e21ec46a82950eb2562c6c986771b89089659b839505260894557834516450896a5d83bb113221ec1124293954a0d1458b422596ce19dc5944133926e1e6449f8533008222d43dd813308a624ea0b1c0b503aa1164251842f0a01045602d8059289e07dc08a941f0e6a18cc1b44115850a016c02c936d04d6513c0fb82b9005215ec36880a78b721b9c2b04095905619da02cc05b050a01641bc860702c6365a02cc05b050a0164053876b283e15ec2de82b90052181c1c8870d01021e1435586150806101c1fe8c6f0e1a025438f84cf0de205bc38d831b06e60df424c83cb0922008c21b830b128a231c26c88e3022a039c2cd8c5907d24f7c9fd411580021e6c3d0880b116e0bc429983471635029e3b5941f0af616f415c80290c0e0e4438680810d560dcc1be8283260209ac13480070d52244c298840704650166142831b00b6089402c828304d209ac9ec831d04a2094c18784d7283e1cdc7f887750e6a1d4c3038499080e0ff424881150bb6029c1b8821f148a07540a684d30a023b1c20680d505260b9c6f28def1bd6086c295889910f60a5442787290daa11e46e242959b4e19dc701429385260d9459d4293966e2d34a03889910f60a4c5b28677164d0a4e1a38b170a122ca206ac34305d248bc2298702814f0ae4014837f0e920a5437285610cb2103405382e71bce30cc6f88de91bd626346f240a7814e0a4c06a836596be0d1c58e40d581aa0d1c5b28acd16f22dac4c68b7081ab2af458f8b211646263459440a78526029c5648b7316d22d6c06a87fe85271ebc5a042258c0e0ae401486550af616f43c2831d03ad058e2bd8f4e80b30a1402d825307321dc402d828504a60e6439a87370ea60a0c134826b057200a40b1831d04a20c3c18d840309ae101c7ce829300b20894251843f08560ba61a182e9245e1c0c15985730ed908961438717090a089452182e71bca37c45e68def1b863c9c6f542258a020c7418d8945044a0d9202cc285050609a412882b90052016c201830f063a09ac12983990e6e1cd4149837f0332135c1fe84071f3a058c18d86590ac20a5c383811d02ca389c2518ced09a610fc02c842b94860b9c15b8dee8527094c15c8029052a0a4c2b087070856)) (q (ReplayFast.packedGroup 6 0xbbe113814323290bae94a926f0d7e4a6216ed5ab05b90b9e2ee85df04aa012a16fc00113f50b760008f912a823b3a16ad23722b20ab494042b78ad2159494042b380024e2a157c23d04a20d72153c00119a10a96000923524e60ab48ab42a3a06e49a2131d4cd049227f45e6424986b24d5a104c6ab291d0806368837e83e3028c44f41df88a65342077c34101dd072e1118ee6833717242b0416d9c8e326a0a1c14306b90476a4d8138822b1b9c1b44071a8261b2c3538278805f02b43c940298dd64e8a00ac76b0c6100361de80b880030004006802f002e00543b887cd0c6218042a980010ee20034af08630802b00a40178001001a077c6cb874a801b0034014802f02da0de463c400d802a15e4014802f02da31e40068001071617a4316891a802b0004014802f02da31e4006886f0eee172c201848f022a0c6c2bd88350bd20ddc00a938106d6125c2ab85b90b76142c9e682092b7e01c416e8200822b04540008029005e05b463c8403001a1acc3bb8615033631a40f88533116a22dc42287e92702088c24b850b023a072c226858d229644f20e5c11d0ace0eba0cdc16d005200bc9ce8c78822b00a4017816d18f216f41b5829a80eb006c488400d800200a4017816d18f21ddc1c580170c2a100ca518075001a15e434785b51e9e10fc1bb8313063a02dc9c081f103d61d2422d811d121e15a408a40758002100c014802f02da31e43bb93810446066c2bd85e90b7616e40f594a30aae0e2c25581ed061e20d4008827506761ac4a49850706363d3c1b582290b9601d20cdc001005200bc0b68c790eee4e0411180b72c320daca5e8c6903e21afc154416d8002066c1bc8777270207ac104838b050a173425585bb0b72155c2bd8f4f29460c740178377016e0dac46d8d2d2b1a172c00b80290e92133c03a86a5092e10d403882dd2bda05b48958c5922ee46040e591850ace189a038cb4900e22ad45578f39155901d6267802f016e00a412484a3087e11b4206843d01ee01d416e95ed02da44ac8bb81cb230a15a49f14075899e00bc05b873b05ce098c5a684cf005e02dc38580750512072c552426380522c3c1318aa0849300bc05b802908de121423e824905ba57b40b682f122562f048bb4249805e02dc39d8b4905ce24d433d411d823a0a8c157914c84070e049e641f1921a0a8c15791508397251c0bb8906833700a4017874a81ab07c410180f4805f101c000c02f06ee0354000802f00520de41b585e728760a940cd82490b9e072a152c36b071608b44a09039058e1cdca50913283972d3c16e8d768337509c17582df16290356000802f06f2179c014836b01aa2b8c1418f05054e066a06ac02f06f2179c1b58001071600a4116894101ea4e0c16380d12266066c18e943b01aa09c40e582a50d7e22bc16f8c82854b22c415282b3249503560008f97005e08b41c5894106f2179c014836b058e44cca1d90390e6a03d406780d10e0e0a0c179854f1b6e36ec2148001005e08b41c5894106f2179c014836b058e44cca1d831b1e120c74187938301aa35e416f8e3681ab035417382d5056e11bc49a42e7924a1e6216ac0d5094610fc15b42a7805e00a45718285063a50ec696836b0002092415982a70aca447c8a6914f217e455422988fe8493092443482dd1151092617582df15762c545818ef1161d066e0cd84252311066e15282b324a90006017939d0052000401790390e6e300c0cd830f05aa08b45ff8377008e551c1c587470e6a1d4c12442d5a72a15140b34249805e00040cd830f067a2ffc1bb9547008e1b0404783790bce077c04685c906363334823831d28760dac04d825304de158432c840d0bce077c2e485610052128c3a4842705aa0924718959f0d9a1c2c2d882891bad0b5601482df177e05b41318c270f2a358c47b8d8c84c700a46bc80290e1616c41538c251b0e3bc46b0419b8136066a100cc77190a2fd47788c7e833700bca1d837706d60de40148285115e0b7c63b8bf518fe227c642416d80ea35d2000c001273a00ba000c02f06f2066c023802f208e0e2c09c80f1080a08b406f831d013600a41b5837727060c6caa388d9017240e404787530e6a00049ca854902da4c4c24c850b279a133c10042499b1630a46c483e51b1d080628585e7115e0b7c8f98c7717ea31fc64282f11242098a0b6c31b005e0ddc1b585e7005205b423794930a0e121423f82e705de0b7c8f9824905e2248488d4001805e40e439a8753063608b49c1837706d6179c06f8393071600a414182f30aa2160416a816f0932124428593cd2b7e0bbc000820085e336046118d8307ca35fa000d3af11c619ec000879d0f42207c45b83511e8224cc227861a85df142c26c8dcb188a388470d840f1ae50b56014831b005e0ddc0a685e702da11bc242847f0e86524c16a82e705be09249d78bd51b02360c6ab8d85069252b2173c7c100e2569a124c03306360ddc01482df1ae601c44718b830c3e092496e42d589b208066b982df0f81066e014819b050a2b8a0cdc02f06f20a14017840503360ddc10042938a3209c2100c0290b6622ba0cdc36b005d058e11081d4827303cc078806c80b356fc21a402f8d6e00a602c83990052513c0f78ee680530e641bc839900b200a42f3805903be4c8c0fe81ef28de00bc1cc837727021cdc19f830f0cf9) (q (ReplayFast.packedGroup 6 0x132a1aec16b0d5e12143b38b8c85e31af490d404b8f7e1752015c04b094200aa0b6d2730fa2499a015c02b009604fc0b6802b00960ddc10f87f30b8d05b6025859d0d5a0a0c0b6425f84be0fa4478917a844b15441c1416d8096101c11282f080571ab40b6802b0096101c00b835d0bbe177432685c785060b322acc01b07950d76141835c85370a6c2e382990aae008c1c1435d8d5a05b42ac804a82db0a0c3a8816c860300048ab42f199362f2c24f8cb082db101c30a86548057012c24f828300965634203816d00565214ac385cb060100ae167835d05e20004015416d8506012cac6816c86bb0b3c3ba80a306b9202636a884e8f6f2d340518c4a8f6b086c445479d8aa6396c71a465598ce1f043ce4301859a0c043db4559ab0e1952015c35d0eea21cc015888b03c21562356d58d00951aae07392648d5334446a4834719dd08ae11587f286030c049f84655a90a0b32326c6ab2909126e6748d39068e342a1a8c0011295012e201804a867b11f424d40fb880e005c19d404b80960a0c00086ad080e0cf411281fd01f610bc438433d8ee219542e5828300021aa2025c6ad06a23e943b886a70d9619342038017067a1b442bc86490ac2012ca51435186a21ab414181130d6649c493390ed244e16242a043518d5a101c00b833b0b9602c41bb836b122e0dac1bc828306a21aa21b2c6390f690d4663d835106c91fb63f68a9e8fff341c1a28ce4835b06b46f547fd976634441a28cee8fdb3a6457747d998da2f2c63247c197fa028c56d479980021f623a5d159055a48da356c7c10d5a0a0c3d346ad8fda172c14186a90fda1ddc9c0822307161f0420380170c5a0ff43a58a250d5a0b9c00082830f311d2e3bb938104460a0c20383790e951fb614187c10f4e0a0c63387770f820a0cac38a2506f2101c9c0822307fa1d2a3f2c8fd22691f668dc919d055a44823e9d0ef02ee46b20c7c18f1d791f4687691570c6648d23e6c7d91c911f063e0828318cd1f0630a800124ce43b4913803715b249c23cec79d22dd1efe9a183b28f6f32c465b8bfd1de232523d7caef15fa0d2c54f479da18645a401b91450b1245bc34291688f371e6c57d8ac68f37359c1448dc28f3332ac56d8cb117fa3c3c65b4793a10a51a49ae478d9bd625947194689a16e2eb233ccc6515f631b21dec6790d1215820c7c18f116d02ce1de80b28f0f012441a4785988a028c5a4477595aa2b922fdc5fb1da51aa61bb837906d61aa23b6c5f316151d9e23b806c8ec34f6c683474b8e9632d41a48c888ea3101c05b474fab36435a3a5c00117322a745bd8b9f1e1e2e5a26cc4d924cd1d261b5839f2b45171600585c480d700dc03547478afa4e523a2c5690ade4b0a3a1d3b71bd919ce07288668cdb19cc29b866c85ef1714423800b05ed189600085cf0c491cf62fa89048e77173c9394717a3e632ca389c4650a151c2e5e58cb08e071efc1ef46f9982e062c67f404b8e1e1c2402544d18f7e1342375c1cd1a7d1ba62039063014a36920e2c1c7038a01b2373c04128491366acd91f6844b3f0c9968c78826704cc26c845104490f762df83dc898b46b422091b288ef131423b45c38ed21b2a2dfc5bf0b851b96052946f20c510de25c84368d1f1a3c020803d2241081e10382948da30e3c35384aa80970e3c02541fb88a607ea366c8fd25011b066928ba91a0e00fc69046bba4ea46ac22992668d6f5664337863924b9045e36386c90956045a354cbf318da31cc7788c628d1f456401c91ac8d03082c09384e70fa119f608585608cf7017447446698002319a323c4070d7517b62f686468557000415540078c46001a32cc4070e9d1436020850c873b113c1ce465580023372320c001200118f600089028c6b0004a0146098c4618f228ec6090a39188eaa480168217095c08542fd8eae188a11bc23705f90d8e01b83628c6716bc7c0446b872211aa041c2390105186e22d95b6814b0004052460f9bde37c43328de48c1747e494082b522b11726000919123720ad489045c580822ef41d8419b880e005c0cd45c1997633042ac8c008b6737c42728c32844b111411292cc8b37006c13a41ad835a2f620cdc649033513862708df08b27085c5e644cd819a1332099d2d302664fec26c45538a3e154a0b2d5e70a0d018e0b2806288ef046423b4553819613842718c508a8b1d6452394328a5f46541de814284ab177c3b5868104aa1aa2284cfa308563e8c3b5873d2b0e1f343f281730fa513f65d98d490696344226ec6070b810f7e04b83de805b02b4057802c899b1b5461544b789c204120a3c87b0ced04ee09d81470059115e6908afb1a0d067e0cc819e885f31945c5834518c110ae3c386a305b502c63008603016109ce12b8273021701340854427ac26346a212c31f04c1103e0118f1487df2e64651834519150f9660e83cf9bca2bec70d43af91a638a470d84dd18950e661a586408707133c2688459279904d60aa813486df1be48fc435d98122fdc1a38bfa86b30dfc1808368833f067c1bf4351851232521a1c56f089a1bec5734341908e4cf216fc00105bd0cfe2e2829a867b157c19dc7710f9a561c31886cb0c02154a03ac29900ea0b1a189ccb115f6326a188c0011d9e3f6c15a8f4880530c3c014430787ba0f7c2a3801301750bc66488ca9068e332a16fc2df2501) (ReplayFast.packedGroup 6 0x49941bc85090c86039c881430b8b7a4a8c2c08b0900250b3e9518581002616f458483cb2a764a8c2c080130b7a15ec11e840724ca0454135826722062344073836b0c85004e2de857b047a20d4009953b079631d41b583730bc60c2c1678209129d160600092648aef012c932455d8972324a025c61f0aca000431c85390095151e0008e8286d31ba463c40a7814e09040f9836887c3102c0b983e08a5f51a49d6449b81d6220c452447f99a653b4691446b828601b2221c88f07690e6e45e839a8593110c39482c887eb1bdc390403b80763e346f943eb807600d486041158af604544ce891687d349bc8d5915724ce495c4759274822b15ec187837300561f5408a43e387d20f8c1b98da087d3011c2bd83e91cde179c20380b487d3181c7e243e3808e15ec7d08815133a1ab21c7c6a729f903fe3ac82170a56226443d958511c216c434a8f89110e08143d28b8900ce159c75e80ff1521076e2dd81da852316bc148436f86de37ac10a8bd886df08742c941f5864e1f22024c049026e049c0fa42ef8bd603a2163c94101ea034c16342eb8e2e319a0a0c141250109fe0688800848f1cdc6ef41c18e9e070431f836e844f38ec2e78e368373222c3a78c0d2b3606e493b422580421b04100c407023907fe2968c1c83eb00041008c10828711fc1b3413d880e02946d2811c826f00040108407216104760008d072416348a05cc56d0aca4a72024c00111d1008601080b90092073406a40b9809207fc8ca4049804201240e680b90093089c0248021030a527c4cf85fc817301240108137027a267c345404980423e8c14286d9009204dc08e80b902ba00b208ec021026e04f408e80b991a609fa04bd27d259e187c968408f87ea025c1f1855c811701f46534057880e1b92010c4a100ae238c0a193950a921d1c023823d0932101c010943b0cc640e41cf873506360dac8ca824702b605740b0850b011e4f344968133075e07d2010c8e301e2015c0a18047044e101c010849f0172022c046857708d60b3c83187d88043000447180f100ae050c9ca85490a8e011c24c8227093e12441ff88d901724e149e6808b004215dc28183af059a49ba0a1c1430cc6015c4718499080e179c633943b0cc6142c04d874906d60aac1f485c08287015c4718227080e0894638899118ca127c2488c6d18d6551ca5d86951132206433c80a50dd2418c737825702860bbc3f9814d18c20b3c199422591c6015c11380df0002551c5968225059a0e3c0af852e844b49c487691f7037249a2100cceb1831015e1138491093e0a0c12b804d11c60a140238499080e03c400680b90302023404780570cc640e42cf831d0a161cd411283eb075e04cc1b581f59a36000417585c680af238c1428047044e0a0c12b804d001a06040788491093e0c7402b80470172023c046822704ae0134006815f03ea12641008e6f0aa615441b380210a0604cc24d869880af000402380b9011e02341138257009a00340fa849902de0c3c100881f1cde154c2a8858106ce008441d8503075e49bc94c86bf00ad238e471822701ea03440678941030a267c0a148e992b234da471c22701ea034406789411f460bba1a3cda91c3e0d1c6f245c18b82325c0c58c0091bb3e548134225830a4f642a9815b04491d0604b83e08aa7095c02687f327b20bca263c5531a410f8e26383e2897f34d457d8d0a895f12bc25f92d70ada4b5225fc5650ace4b62100c74100ba0802035c0372af601aa1efc4bf07bd234e11e868a84ff09fc11f868a8f1315cc3c4435f8c2e54720bac17506bd22960ba88a504262d02458d281253e498c28691b8915f1a5c51e48a9a1ee4a5c93e915d0c6648ea452c17506be2f3a082cb37020a2d322fdcd27182627344e88cf90bf63482445d1ff2b3649fa439d2832b36480a434c40f0869219e13395128c7f070431f484fa126231430686b111d11f963f2915889c337942708dea86bf086c1af482b96962aa45a685b116a11d3e3a790ee8f6b000466b4729889a110494946098c124a6236dc6d528851a6668590571a69184e25586128d0b143c28985151c810c1630383048ca3042c13c433582a60cd2239c257009a18bc316847304de07ca164d28f088e4a6206ec2c901b9045e08b95288c17000430542e7871e0b9a121c5dd04850c4600087b485bb0b7418842418482245206dc72901b5168e11f85a280c7004403145a5847e1b6a1d2c3a50b490b9e3b582e6848708fc32841f3848607ca086c5730219174e20385d289ab13546f24639806e1a12304d27d236a143492f45c79b06375472c88c31cad06568dd926501fa46ec0ca92828a2f341ca738d2289e71afc28b42d189e61a64991405780ae18e431d925c822b182416881f7022906862e381a1242e159c909423780fa08da40fd27f236e4a7426d92608a471cac2aa41038206148a361c75f0d85097e46380e704bd110e93d9283088649f240bd44d192639a2405cbe5088a306a3e8cbcb1bc91efeacb92768eeb480c3b3d59725051b161fc840a8d7b433487790eb0a1a43f2356c4f326451a2e36294908cab024c78a464d8bea22aa309c61301010afe34b82be886b1a2c7e8440f886a4f3420795be8c27042c30945d58aea56e412544d59bd613546f445c7834215d42b592d689970e048cb43e997fa139c65b4383833a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a47d8814b1e160b3c18e8fe0810b0b2c13080851fc20c8413082dd1e150216165827b007a09847da82650ad2013404284f31f6222d408d8315108a07041da42dd859609847da826504f6013418e830f1fc20b3c7d842cb84f600f404d826504c23d2416e8f3f0fce211416542d18ade0ab41cd8fe484cb3f5c130c04d04ae0e441c5828306d101a6026858904f6043c212806904c2010c465814b0fbe3bf476a930d064e0992167c4530d0d0b2e2b48dbe858303f4095425d8af219241ab41ab86f63f0a027c56d0c7600cc167933d06621bd4377883d009e20fa03bc45300820e8c31d80fd05963b140ef86e70dea1bbc41e8843041606ac40688c11ed63e14acc8153297e1a5c4138829104a20640f488bf066601dc2d4825c818f01542c8901c80ff1164038404f8a1a136c105880d1f0a062c7b5863b01fa08ec22980410746031c1b085af1146013c16885830981013e027807f0ef9031e34b838702a603f411d80410746209c4148825103223840f488bf0b0a548406385830c2e16a416085fe85ef0274032800e85cf18eca1742d3807200cc02090c485a32d5c4739520859f1e241d54049880e0122165c56d0ce2506476242bd8bea0b12158d0ed24ce49a49388cbd1d2109963e4800b04c90a6e29681d3033d07e607e863b2141067e38e871280c707e4031401f8036007a0bac55f033d01f62b8807c81bb229428f817480bf017c06e427f9f3a0466203811883eb00043cd41f3867a080a0f1c33f0535018e0f58476805f0884017401f803e018a0e4c62305a106e644a938d11420e243eb82c5029a535a0d7c18b0eae0e2499b82bd2ac5067e3538704831b0e1c3aa86970e6504763e08c668233101408e8647050a19a42f3819f023a3e5c9b58119031a008438f8373014e0f2c49c83e4833f179c08e8119031a03cc13f909303c60f8c1c8828501a60b2c13b8da10dc60e540798021001a128c38a835c823b179c1b994bc8233179c08c8375297904662f3811906ea368208cc2210e99044e250811281af1e9c1c6811280e33a3c25c855707ee10ec0e48118809743548e8807123ca478c02591ba80e301c48cd91bb0002565c8e84071a3c643548dd800123a201c489880e70ad2035a038d1bb00e20f8c2f38379023901f603e824f0c5616b415a803b09be51fa06bcfbf00120d8a038d1bb00e2479486a91e300964742038d1e32376000486a861500e2035c8cd4071a37601c4898840707c602dc0e5835080e3435420381f3233646ec00080e715a207d4203862f238e46ec05280010af6172c128830f033e01c4133826b0c861fb40eb86a10b3a001a0cfc40711b60dac1bb837915f22bb46098ef115fd01c68e3840700e2190c25087ec80e3101c00b826d04de06bc1738071033e1ebc4e581b9291d07d620391bb00020a0c56841f3a1aa478c30a91bb0002035e06b91d481df0a143b585dd080e005c2ef831b0c5a0a0c12b804d0e3e1c34077867c83833c2c2248fca83731cfc0d98f4f06b21ac20d7d34103e62c32038c77100e1012e01b804a8297026c0a5831b00d1052e0e6814b004202da0a5c09b021e09ec2c687e7108a1f7c40681cd063e011428d804d087e277c0a588dd01ee06e400981af213106e6021804d088e07d47f94163800218dc8ae82b5252d035636b82f929f1029e0dc86631f46125c38a84930e1a003438f8021080e0ffc84988c501aa0a14141857b0636191c309860d1e8a17940b185bb28b612144278337014e089400083e90f361e3491d8afb056106e624b84930cc6008418980010343253c43840578042101c1678b92801b0dcc21f8da1001a037c3318faf05060da4a1881a1038100362428257009a368424b8715087e101c07880f30cc6015c2f2884f09560cdc19c81c502720034a4d80470645015e06f85630af60a1402b81b8859f32946518c9d042f085c77142bb8912312a126c49f1701082638c8465065606cca5185b720b2060e2bc8357030316e436e40b38042060c0c080b2831f15d401a824c826f39b475e8e892b42367c7514013a4ca000400992092b2e4a9206bc56b031d01ae35385c2802701ac8b388890072004c06b92ac80d7004c95692a300d6101c01092652556440c000861f176a05dc444406b808e004c95692a3200601ac05b8137063646f49a28377038e0aec104851924ca4aac8818001014a187c0bb8e6f055e2ed2104c06b016e0ddc15d86f104110aeeaa292648413499405282d2826f01ac00992ad2556151c93240d7a2064a942bb92aa80d7011c05a80b70de202241bb944f06a24992009d103254a222495181770026459c03592a7089e00cc17b839c80d73ff438f82e880271604009405b8b8a01aa009d26500b6029406b801324864a8c18d88892206039c167859d26465514574837904520aec60285532459035e02d80130af64a8c32c926528de22248818177269e04dc95383772a99016e93280a50616035c20380130af64a8c11e900322060c6c444805b059e08244e593d90b720d62185c40706164a8a06bc4072546035c185d2652b1a222488182cf81ce56c206bc2cf0ee2101c009926506a2499405292a305a64c8ca0981ef01ae017c8818277055e039c3f642cf880e4a8c32186ab2205004e95185bd0b02004c2e6830b080e0b3c04892a30b02004c1b994bd095a) (ReplayFast.packedGroup 6 0x15cc1da8843112213a482f41cf805e3a4a0c7c3670ae6079c0248ef91dde010e22184e880070e44021800300ff01140e784670166250a001c04306ce09fc66c818f06ce09fc66c852d00060c0c03f8f2a8607114c99e837b060620f2001c36704fe336429685730006114c99e8d47107a1164181c77f0605000e7428f2500060da20c7c52d00920d9c790905b20d6114c1bd818f20a909fe01b80411d09010e0f38edf00863b0c0f3804106ce114c772827f1de90dee288850f08b212e4726418fab5e331a021c1e700923be418d8ec900863bac296837b1dd2331c42e87e9031d0dee23084b920dd010e02181e700923be46678366831f079c1b3818f1d010cae2448e1683cf01240f3904b205a411474f8cad1f79079e1bd832b06ce15cc0248513072a41ac75c81e720490e562b983d9007a4e9441e88430efe22441df9055072a339c82f43958a22143c25c852d1c510dee01e804920ca42bc75993a526a20da2195c367007a33640249095274a20f43bf905b06070efc847404986ce01241ca857306060cac01e83d9071e336483985bb0bca423c2bd8f6720b60efc3bf841486573bac66c80371d010c0e1b38049072a0c0c2b985131db23bd477281e71d010c0e1b383950ae61454287837b071e179c3768303065610141ff8e1286572314289832b07f6344c25c909d20be3ab40f3901a8657102c32a8493091214c4195438f8a2a143c1fe84031c250dee1b383950ae60f641cd838f06f50e6e1b383950ae60f642f386ed06061c7c83b439586ce144c822902d1d3e159c0f390088663119c13d833119b611f425d8080872300bc7de438f80023f1a1c5c02f1e190c0e288850f0606113455c43818ae60eac9d4883f0a76212a13fc3ab036f4d441df4049809255fc1ff838080930e040db827f0bce00841c58fbd000202941be838f28de250c78d837900910e3e28a8513071e10042418d28871f1444289850f1a7a353c6a1438b87020d9c13f85e700421454288850f080a0ffc0068d2b1c8638fc0008b3908a6250c7864383889a114c797438191ca09fe201827f06ce101c05b85150a22143c7fe81cd1fa63c3422883fd2afe1a147218e3f08460e0a13fc00106f506de1b381ab023209fc3788fbd1e9601140db8f0c83570464a9e83e3000202dc1bd85e7050a06aa1bdc5150a1e100c1fe8d2a86eb00f49d243698a2a144c65c4367805e3f8a1b1d46f21590d762878deb0a262a8a1abc79515f61d0a1a8c55300550d1600093da867f1414080433d8002173c2aa420f9826083c1068aee8673570c01a8c3680e3012c35f91b6809b0134038425d809a097203fc04d00fd02ce02680b2841301341044337809a0f82199c04d0ce50b1e02682c6828701340a14075809a01d208bc04d022d0cc602684ca83e701340f94203809a080a195c04d06cd071602681c4864f01342df4323809a0f72103c04d040d0c2e026867a8273013409c4295809a0a52149c04d0525090e026824285f301342d24101809a0402179c04d0a310b3e026847484fb0134255427b809a0e0212ac04d05e5084e026931282e701340b941c1809a4ef2072c04d01c90206026808080db013403641af809a11aa046c4a1011a06bc5c7829e835f00841b880b682a7113c0e04115a1f605dc8dc40d389263112017c0a50cd206bc069838f01a619a40d7802f0a7e100c0a98257022a09f20a9c0d3035e188c052802f0cd214fc28494a303061a4400082551752101c57882131a4e185467281531a421d64295889910320ccc1a28d07039609ea0c1c04d0306075a017c00104aa2ea4672815301a602940d7802f059e348c6098c031b4a082c68382570eca0d144f788331032302c68e848b1a4250b42438d1a81a709540528669035e0be41678da504ce034a17cc0010cd206bc17c84b119c90be60008d2504aa2ea4334840312a23482170c9511b3104f6106820f179a008459b40d3880a0b82017c2cf04aa0be47b6830b064601341b78221035e034c33486230002348c5d48d21027a341c672876304ae09a41a2874d005e206c68e4323880a0b3a185c6691eda06bc133813c85f30b3c20282cf04aa19a40d780a507e20b860d78001014a2ea46728d211a4a19ac6d242dd892e3112167c2cf287619a40d784b304aa00041bc8377014a2ea46728d211a4e304c4a88d25270607bc1b593231d3a33e2165c04d043e193a12ac04d0cd20b2cac681af0c0e188c000828304ae099c13584030942341c20f8ce51a4a348416e8d270f72095468e8c0b2aea52ea16ec00100422bc4165958d1a0e08642018d2126f2126468d42cb80420b2c167c0010a2d0b2e33481af000212cc9e2886f295e1d4c3b7837706d634946918d2119ca349c67c8c130d2e143c7788ed30c3227520d7c1af040200041bc8d26835f08040d780010596236c69042cb8a3e1bb410081af0c2a00041bb827b86d617ea0d7c1af000211fa0d7c201000206bc1bb8c12835f0804010800119a62ea4691820b06f2349c81c87370ef234841b5850f09ca3b4c67c88950daa062c0d781e502a653fc672420184020004683420184f60b84000820115e109ee0008cd284cb042c1414261892210e20e0c44d0095052e3c28d1a82370e24326410f8042098a042c607205d01a635f804a809b013413d826504c23ed4042810f1d9e)) (q (ReplayFast.packedGroup 6 0x9fc1a4825d17010aee15d828317f90aee12b82a1186609fc14d8c470d2a00bc5fe88db09660dac1bc8c4b07fa30846188c510ebe133462142a184fe0d2c5c08295093e312a14dc27f005e1224625829b1866124401f8b80853709fc2448c4b0ebe0a6c56182bb17fa09745c083fd1886278c44a938d059600bc2598b0d0542308215dc2bb09222e0215dcc4d17fa09fc2448c4b05362b0c9ae8895271a0aec165c95118590aee01784b3161a540c610429b8912312c14d8021170209fc017803f207230ca14dc021170209fc0178489189600fc619829b080e31343b783ff18a2310c2f9863d18250a6e0108b8104fe233444e935d057509fe14d8c4f18062b0c62782dd04fe0b2c6268c132a3e0bba139c27305df0de462842cb85960a6c627802f17fa142477382ef050607bc44a8257271a30f4610853f09ae513a177c27f080e2b0c10d8c4f0a120cb462842cb87fa310a14dc27f18660a560178afa84ff312c24e8c4e84bb0974609851f2b1a0084561827302fe3142139cc4d189610cc450883905b230cc2fb8c2101be0daca96425da95e312a11fc11928dd088e10c82fa83d30bbc21841e7800a03ea0eec5db289d046e20380170c91000e001811a831b000c0c641b9800606e2027c003009d01de0018076839f000c1af41c580064efa0e1c003263506de0018b56836b000c25441af800613020d5c0032b29067e00181e8833b000c3c7418f80061f5a0bec00311f103ce00188aa81e3000c45340e5843e4f640ea40d98ed20fd2063c2730b2a09dc2ac80d8810f057c165407f901613145f2404d805e2bec2708df10db60dc46e1404982760752021c02f0d8100b60018159070e226444a887b0f1e2b1433b4005880e005c002802d0cea1c2412e402d800a15e43b886c704fa17a2002c4070f8a1dc436586f70d4e00141428295005500260e2837e800b1dc420383e328621b2c37b86a70f8a19441414003800640b4001804311fa3d72001c005000600bc7e64003805a3a7c1b488530f22213442b800320961dfc4568fbd13ae4112001c0030c9600247de81ab1f36031c0438f87206a08fc76685bb0b6a130c079810a80870c74001402d800600b42b483bf0efe20f46dc804306420e2a016c003009221343bf8857107a14840168f7106423cd2016c00308b6145428880411b720ec429a844f07a20024016907a80871dfc41e852111de3a2a016c04d2139007e00b8208800b001400f802d1e35007e0218cbf10d6203c002801e808700140048003005a3c6c222829b207d00b60028d01008621ac407801f86d23a7a002c00508821124016801f008500b601683690efe20f474880091e6a01fc00183191fed00b60048e8500fe3ab2002c005107a1dfc02440058a22144c00f841b0832001429b83b4803f21ac407804880130024296819d003e039401e85110a1e00b40c780f102fa3c820c7c17d031e3cd400f80e5007a144428780f0805b05f4797819d01ca4274016905e833b03940ce844f20be42741df88530f423ab4349901a833b05f47908f35031f03942b4801f007a06dc1d94009831e00240cf8002831f002400f850f005e312c0c781b51fa5063e017817d1e1900260be80030cb61cbc28881dd0a26143c0048e291c4a067472e81d504460d742478e330f1a0bea004cd5f0006002438c818e801314442878e291abe0ff426981a901ca007c001865b0e621cb428784f9035e00bc7188e350012420417e856907b1002600f80e5007a1454289856f274a173c1ec883d1d6a002482a41af89f213dc6af83fd09a6143c25c879502fa0394001865b0e621cb4393850f1e7641ac6ae802d1ca2395431093ab0df9063e1fe85e682fb0c7c00140f38af21c3c31785e0801300241e040f1836a13ac44888430761039600f902d208a0efc4268857198a40d43bf88ad0b0e039467b904a81cb000c2bc85bb071e1792024c3bf06d23aca021c64502121082016c1b71e3d007e0178ed08007079c1b38003003e00b40218edf207e11449a58f1a808700b400f800303ce0d9c226838326963bba016c02d003e000c0728037031e4d2c00180e5005a00dc1b3827f00920d9c79780431e75039600f800303ce01241b385110a1e3b7c825903f0df6039444684ed035202da072c77f005a0da4816402d9d3e000c1b3802d089a3ab2016c0031d5a01241b3802d0082010c75c402d803e00b49a5838a805b0d9c2b9800303ce012477c8eef089a13a444883d2803f073c181800303ce01241b381af1dbe412c81f8f1b0df601147de8001003e0394016903a81cb0d9c37d856d02fa3352016c021181e11741be8d3a803f000c18181af03ce3b7c7de80011e3603c407980e50092412c1b3903f0df60084289843f0dd60ccc0e1802d06fa0bcc00f8d40835f00840f38367035e0dec226844707063bbc8448045039a303a1bdc03706ce010c82f836926a20eaa021c573008506be0248f3b0092079c77c8fdd00020d9c851844d008a03c407980210a22144c1bd9095181e11740e181af1a6610b4698437b9a9a0d9a181c00306ce047c0e7803306060e0c13fc37b04fe0e42181c1cf060605dc01084070092412c7de8001208a187c5da4303839e000c181900887230124835437b86d24d4499e430380660d9c08f83830ae601241da883d0efe0da4835827f86ce) (q (ReplayFast.packedGroup 6 0x114c21f8041023e01bc88c88c70ad210e4237910f0267161c1e2877f107a36e208cc44f025d043e24f8182814f13940de406b893e0b6202ec18b0daa071202cd52b0531015e24c8260801b101c45984070bce0034203805d0dee23142f3871f0ed2323405385bb00b256fc1ff806b080a172c1be8663075e015c18d81330665015e0108285005e015c9378afb07dd029e20385e706fa101c2f3805d0ed2323438f86f7118a0ffc43495bf081e10141d784072126179c0e1833f0af6158c03595e10e3e046401780a680bb101c2f3866300ba08fc2028225080e179c331871f080a008425183ff00020df4386830b0d5e11f4087843509920ebc93740a781be0d8c93e90f7059218fa006c00d1f2e029a0e4c20910e106fe9c493fc81cf125407394a7037d04d69e88d1a81c7153c6ce4089841a0304062834b067a1a5409a8833106e088c4ed80e310f602241b29584838f02fc06087808333163ca7982c2832f12540f287fa832b44848b1845322b102d694e8197236d029624f8dea811321fc3d8847903ca076407540878d264c6475e4047880e02dc0ca802f080e4d2c0238005061e071a023c407008e02d404480170f8a066405281950c62087c04385510a92168c1419394810f011c20380170f8a02d40448087043e0664109819517c20dc440a8377005e4fbc0f3934b061a071c18e81d32902072421e846d068d071e0d49267018e495c3a280fd0dce0c7435d419586fa079c0238407002e18bca1894a3036617343e280b504fa06640448195043e084c04386b0832b15ec2038371102a50c40d4802f2696001493380c7063a49d4286925708e600aa052c0a5286218042e985cc814b101c7fe8751038e02949a5831d183a06a430385430c061854201837106ee0c3c0ca832106a222c435e860903ea07c41a186df0066082a1a1c31d236a46b4025919d0b5e0d0a105c3430a7a00920aec15d0309018e0fb8062827b082c09e433d842a401a0a1c1fd02850cee18d831d00950cce01783ce862700bc1894321805e115a0e7c5691f3d029e38d80a6816718740e7408f864e023a022c0450165050e0f681428633189c9364311823a0c0e4ab915686031394069429581462d3c2e78b52844f089c69241bd86223b4c0f081bd112d08be44d832c830700bc0c18bcd045e2bec5ec4183975208bc5ec818317be07c45ed8295155252541bb80d2852b0e7c18080d303062f7c0f88bdb17520a545df430183062f7c0f88bdb175208bc5ec824d842213942e7833d0e5638f2117c18303e208bc2f38aa905b2034c5ef8bdb005e2ea405b937e845f08bc16c818317be07c41268bda85b30b641bb8bcc852b230c14a42d983e22f6c0c18bdf0eae2ea42e784051552086416c883111aa12742498bdd17aa199437f872b10d90a561b68bc883070a542028ba906f207c414a837d01a62aa405183fb03050a565ec8379052907c618084071552100c5ec837906ee0dac5d48bdf01a607c45e4430188062f6414ac29517990bf605180d285f71e3457d802f1bde2f346f187931acd0be601787770625032e3ce80ca85df00bc6928d1d1a36341c1cc8ba885cf0df400285e685bb565c93f42d7880e23ca165ce8924fd0aee27386528553181c30186050b36218a150c02f21d90a6e7838b0a84ff0df4069420985520c74154831b0412000418783e884130c0415280010e3e168493882a9246a15ec18d823900f617a406385a70b7600e4935852d0412499c93a856908a63c4c41e884907ae0f54252850108b249b41588b0124d109e60008aeb19c60bb467842738d921c4430d42418bf23d0a0ebc6bf2a69075635f8380839310fc60e93d50591070e2ad854d0bc9060e5e68bdb155228dc5e9417d8d2a070a086c8df05ad00ee2b882b500750376403817c818f00bc8d540b1ab460b1a002c1cb009a341c002804d08e100160028d25009b02c40638005009a000406e832503520a1418d807103061afc086819788a649fa0c1c30f2682065421f827e821b0a1487c830f00660b9c93040dd81620a140638005009a06a418d830f08064d04000832517ba128c35e843f02ee012c8d6810d2351031e0e5800504c5013642a80b0800b0df407d81b3000a03ec1be94a2800b125c07d8407002e18b40c1873f0162075c35386c7050a15ec120837d0b9a16ec12886a5000a172c0e58283018e00740cb8279000e07bc0ea852d01ba0df402681ac818f101c0e593cd0392031c09987b5093a0f3a0ebcd2d0161031e2968ed68163101c00b8273067609cc3b88407002e00ac05881d70da209f42dc80c683af09cc2038017016200ac3b8829b03ae1bdc35380c786e2031a14dc2f9005509fe20184a284e7072c3d3425d82aa5742126c0d3179a00bc1268edb106e227412e940717b109765d485cf01a604f45e6802f049a3eb45eb8edb106223541cb86ed0c2a179c12e84ef17aa199424e8bdc84bb00bc94b424d89ca139c5ec849317a903fe6928d791c7610749c782d881a703fc61982a101a6415c62540d381fe30cc126827f0536311c017839901a503fe150802f182603fc56184070cc6313462885e70e7503fe14d8c4704fe09745c082a104e6313446d8c4b06f203fc6284273a876185413942a1854230cc1658c2d057631345fe84b306d630846188c1311860bba165c2a11866) (ReplayFast.packedGroup 6 0x1582088c00d169903d60068b5081e7003459b40ef801a2bc2072c00d081502de00680b6802f003400b40df8ee20d32004c5d3001103461d1943706e9033e093827e819b001cac340bda5364a7437d929481771da445c80d90dee323413d83b6816320ec1a340ad82ee077a04dc007001a239200ac0070029023e6888d1526f2342a031c00105a9013e18f85c8809b114c027403d800e179a00fc1290246071a00ec88b10e61afc26c4011a2ae499c01e80ac800f0ff40178011000e100c316862f0e3e101c00f95bb059e1cfc14280470056005c0d985e90b760134031806b1dae142c198808f02861aec011801d05e20012031c5950e7e0a14242849709ee1ac40b28dbb04da0694383404d8c2a1404283846709321a3c00280ac800f004414280472b7618bc316802b0c2a100c058806100c63d3c003845f0322125c24c81cb01420132003c407002e56ec01584030c5a18bc0588285008e018ca5181810bd206cc392948119e6068c21484730196116c0f581f708ba125c24c9381000e026c1f440638c5e18b4077837d048601ac1d78c1d0592516c088808f00c502c62dd87eb1fa23c542f4932b004603bc0f94061a52a49f487b803700c10286072800480c34a14369927c809b08240214011880602842bd80bb0022011c017802b080e005c026842b06fa090c1888cb4809b18bc316802b080e005c0d994a31e9e060413a8277040e001c0fb81ef00c24e040d081c9009a0d62050cc67080e2b6c2018cb1195600bc01584070c2a02c405087c1015a0df402694a31b3a2912058c21b0fca502c2e98169045e32da057c2510e0902b693492710da6499a054c14f02a21e2a04cc69701e5023e39b847d040501262918544804f023c3a04021806e0ed2006c00d004e0de40ec400d804e07940068855095e0124013809907fe0084202837309620de404dc043005e07d417d409990aa0084013837904c600342578049805e037c0e14027815a026404d8027009202ba013c027080e32ca04dc027196d02666938099005e01246098ed3114220e476d836b1a0d026601380491826101c691876318c60dfc116809a804f01242038027045a40e49c1839f06d61d4c01780ad0132348c60980b119f2026e769889711aa4e1c44a8823113a139410880df070a3bc4ab1889f0daa062c9fe954b013601ec9dc803901fa03d405480bd0f4606743fa880d051e1ad41978002816308442038d2320721cdc0108cdf1a0a2ee46a885f503164d744a88cf507fe06e40668d2e813302b40178027045a0dac1cf80b10092033c1cf836b0132374c6bd828921ce48d40bb8d2d2339033e05780d301a2033c77840d1880e3742067ced3112e4e1c27287a9055a558a057c24d01a502b6013822d073e0dac01780ad01621014203800d0f2a48fc2028ac6815b10146904027805e101420380271c620ffc2028049004e0714010893d1bd6233c2f98e12804f01240e280ad15f6101c27f8021080a24f42d994330aaa225c39585f311aa02bc067802707fe3422067c3ff186902be1ff8df6815b101c0248ded015a101c71c40ad86024f6a024c02106fa0ba40978ba903ce0ddc010837d05d204bc02480af015a03440a08221022a10bc067949b02760bcc1414115815a02bc1be82e90c2204e4a4d80ce81a3101c010837d080a026417587ff02ea010a067c02f022901261be82e9025e05041bb8221080a3dcc7cb80cf01a20124269802f039b1d8469041419f462642097c00103ce08840d481cd06e20b1c49582b306360c743cc82a702ee07c40a0812e83e307c4009834083e300043a5412f81be0ca409741cd80020ddc0f3802103e2073408a818283e300041be8405080e0d5a0f3c377005e0df416b9273038b101420381c483cb125c1be83790d061acc0ec8285063600bc010818300d6034c05a8127235a43347cc91ae83b3101418941cf892e01aa0e2c3570641070e87682a324cd06f603d94f1051d011609f80448297030c17287fa81cb04fc0724135874e08da099c219043a2be2095cbf92321046e249806a82331a5c1a486c281231c8c395862881131a6c2c8847a80d7346c01781190256387403580d30112386c1268e210122198c3e8409180d6046a044c49d080a01ac68d812b0122127c1bc8de503061bb470e8e1f0eba034c5a4814b10b602241954091812250ec6f2409180d6034c0958e1d026a0464017809107e501ae0958e1d005e0ddc6f2813300d60df410a81350122233a099c377066504ae08c812b06ee37942018bee8257101c08dc119016e052c0179156823300bc08d8de502563874203958d0396046405b915f22b2073c2c3915a8257046c6f28d1b025600845a493c5295e1dbc70d8e2126de0ddc065412b8236379468d812b16920ddca1d83791c363884065936e8257060c30a802f0cc60ffca1d81351c1e085c70d411b8726046c1c9849f0665046e0c1834b1c3e12741994119880e346c026814a813300840c140918be60fec7074081812202641fc402980520dfa009c7e90b1a01043de812b01ee002c0978449087e0b043d080130102010403790e321be15a4758846f0266436a040c7a10f7a04bc02082c1023204ac005801301ee112421f823d0afa01bc18b90ff2202192c758857f04e612ec247847d09120204adb823102361232009c4530026)))) (q (q (ReplayFast.packedGroup 6 0x13c40d38f611b860f241fd83851bc603143b6407586e6370a033c10f001d0126201800e805b003c2018049005a034c00f80171bde37c43aa8de70d2a019c6f883711a0e370c3a186d50356534a033c00f1bda17cc1fd8de28093003c00f84930c1d00b600f800f007a00b4035860f093e060c09381a901e6341c05b87430146463418f912e805b124c007401f893a003a00bc489001f326c00783fd1bc637ac0178017112a007c0c180491bde00b46b3822105c100b69c6802c8093003c1fe8de3005e005c44a938d043a359c016cc3d04ae00aa00bc0f31bd610c400b401f82de003c1fe8de301e637ac51a8a39005e1264250849100d637bc6f3875f08621a5442c8899112a226c43d938d02d2502c018801f1ace421461e807b00a6104c3c0401f894237bc2488de701e637ac2188499001e0ff46f180c50c2a086c0178607041a005406684e11fe201846cc850111be0774016400f803e003c25084991bd603cc6f6821b005e37c430784e100921d0c683401f801e12846f78ded01e637ac01780bf01a6341c00f80a303d1003e64d81051ace12c407981831bd637b43b1821b0a56226c0b4802f193622840338def00ea07840768065040e01e401880a71bce226440c887b112a041451a8a391b321a7c34e8677020e1e2c3f88f75066a191407283e7001d019e0c180a71bce05546f580f31bda1d8c10d852b113605a444a885f1132206443d87c3020a00bc35995850182366412495891c1239cc102805301121f3403380fd281604d4a3240c1993604146b3886701c9029e64d8183020a359c6f580e52a26219c12b8d992b12123c6f7401f9a0e37ac6f6876301e628d451c802f02de12846f780a71be202fc06980a3093201ac27181ad003e040a05fcdeb01e6124410f813f1bce1fcc21986951b3222640ac887b08f210347538de9074202ae24c806a814f12846f780f31bd6086c51a802f0b9e029c0698491043e04fc6f387f308661a5477189051b32226444d85ef0be2056443d88c908f611e4312849900aa166403584110749005e6f780f31bd6086cab7832d0a4a37b46f884d3002e08b424b86e109a901d607281051ace0f9c4338183091e379c0aa80f31bd6086c6f6956f113221ec44a87c70f6620740828a35147200bc6cc86770d3a1a7c0db87cd018202fc19a81090c8a125c035800f02f603a424a8039088a033c22580ab042e37c2007cdeb1bda1d8c51a8a3901e6019c3c5800f00ea204c4298df105fe0f0c2c581aa820b37b40798deb146a28e40178173030602a62fa80c30712086cab78e770bee1cf44ae81ad112a22840328067271a4eb42c785af00f602a4041c083020a2212054c1b7033a39fc05487f0820b030c08241739bda17d407980c31bd6086c51a8a39005e05bcab78e770bee1cf44ae81ad112a15949c68823275a163c2c480d580a60352082c18b0312066206ac5af00f600c403787810f2e1fd445180d505210406023828481af1394294889711aa4e1c44a882311421d641c2958b2a96062ca3186d52ac60274380863b0902063c06b819c81b305cc0ec40d7818206f205dc1e51a41018e031879908a60a9a039c1cf06f20c4c0398075892e007406c837d0a060b6c35186832bc20dcc24780e51426040428e83db017612f473481e280e708bc1bc84a106fa06841b9848f003a1a0c1fe838d041a01cc06b82db043a284c01586a30d42095403a83df0335035e00084a1091e0074341807309a6035c0c180d3020a36ac0938992845f0de419040d98d06036200bc6750cfe005a0cdc0070335005e0038016804f0c9c01340fb800e03ea116c00726b108960038d96844354241104223800e18c2110c007283d0876003853e841b001c5f041f3800e231207fc489003903d607f80f483b7019c17b40778ada01da04cc38701310736108820d028106b673a88828267352c67f8bb30eae1a0208bc71b022d026e0698d25014603d200ec09b050a007204dc31d02661264017803d02661c7c18d848508da026c37681ad22b20c0c4309162835b00f41be8379081a06b402182fd03e506b624b8132803b00f438d802f003a50c40998497196a0c0c0038499061e1e1c9a783e905ce047200ec133092e00bc21f801d196904ce099803c822f001c08b4133839a0df401780b70e3e04cc13f806b09c618d48ae80a306f203ca099c71f06fa02dc00388c5039a00bc0f2915d075e1b840d684a1092256fc0ed8303026506b61be80b7005e07340f2915706f206b41c6878c839b3484035837d1826138c01783790399040e90881e1020508660038ee0842f173c024406980d2031a0c7c3890186063a099d3df1ca5037e1be80b6802f005c06f40bb802e02ea057c017015d00360068132842b003413c4213801a0a52107c00d041d0476006811c810b00340424105801a0412105c00d2695081e006849a83ef003436241f5801a0cda0f9c00d105507c600688ae83cf005c268405f801a017a0f2c00d0f6d077e00687ae83b3005c1de41c9801a190a0e3c00d0fd9071600b87028387005c45c4101802e04020dcc00d27dd006600680188367005c3ad41a5801a3ff20d1c00d0c81068600682328303003448c4175801a2bd20a7c00d15fd05060068af8827700345774139801a2bf2097c00d15d504a60068aec8247003459a4115802e) (ReplayFast.packedGroup 6 0x18ec42287db0b0e46ba014c00108a605dc93340058002458c2e580050bd900660518012800b000494180150082060c069927506360ddc0a9802b27b60d2c014849d0009005e01e8015802a005c02e80df0032058c305806b089a113c02785ec80330c6c00b8001002a01ac18e8c1c802b124c02e801706e61a34449837d016e060c00c80150102016200cc92b0636017a00bc37d09a60de401f84fb09ea005424b88170002005c00c403f8a5a005438e803f00d5005e3c68345002d00fe1be803f127202dc02e831b06e60164495403f86f20df405b8001032a01cc04d81e5030600fc00b405f854a1e640bb82b280bb017400e8493022d0176000801d0e3e124c07f83fb03e61c34035840f0591012606a82bc800b00141134047800a348a022c00504290106002821280770014175402b800a1d0a014c0050f29009e002877a80431efc8fd401b800a07da00ac00501c90046008801500361d9c0078021094e43ba010c005001e09141428cb3002a0fac253800f049e1f843c187e311761f9c3cf87df109211a42b8927f0c2e008493c85ad007601f404585d90352025c25286ed1eed008693f92671f720f2493b877f046a0154ad08ea31d1254340aa8179018a0a6c09b401b802a0fac00785712182092c79e9158802b091400782b50fc90046122800f0ada23f48778035002249f437d801524f20d545e392371b2a182a00ac00f11fa004493e86fb21de00d4122856d06aa48dc6ca91590c16093ca3f87df0fc614e429e85ab0b521dfc45d85d50bae1d747dc85db07ce49dc744805502fa0f1a008c8fd21de003c1059159049e1f7c3bf80050a5a039493b83e70595003e007831b0011003e36692008013003c8dc90fb24e605dc01992810012211c3d0806f001602b418e929e801f46e487d927302ee480494d83392511002694091b900824a6c15b83b2800f06a405b4005800a0de43bb8403005e002430a93f9270207ac106806c800b005c201802b005e0024002800f000e004426e8029002a088c935926722ae49cc938926905622f2c3b885ad0e8a161c0888a5d1c6638d4068865d050100460078027019a00ac00280070042180c30386010022059c00d829d061e24aa014c00f02260b32013c00f18cd0086201800f05f2088a00fc15500b900260078c6701f6003c004801f004200ac154800504120ff41838027001e1e9c4e582cc804f00540144021800a001c495401f801e00ac154822480130ff42ed4005801212640178009087e001c30a80050542499c939927124d215bc01081b1107d001600280b68023003c1824009816e002401785d3001e072c002840303a649bc38584e08013003c004804500564f64008802f0ba61854aa3827104560182008c00f1396087c149802a8013181c737958d0ba6003c08688df289e0234008804728820024071829e8023181c737813f0811003e1428047005e001c30a83fd001e176c0b6802707fa003c2ed936d04ce513c10e821911be098a007c283004e08642018007001e007c15b8285043a1854133801104c6012409f831d15f6017c7194027805e100c1068283004e0044024837d000a028424c8a45027e087c76b81430aa2154a024c007003e0adc1428615009201841bc8509002a06cc00b889309a64f6c719831b00bd018628580cb00c1012624b849900ce126424b820d0c2a01b40f58ee7009101b60b284cf03220182033c3790093005c57d878c804f0a0c20180cd041a0ff4033804906fa1dac28481f502160c8c013801b0126194403a81a100da05ac251876b000e03642a54075850601243b5820d019a100c1fe81f5003619441928015050a00bc00f80070c2a05bca478315056e004403a81b300bd01d600f86150a6622dc410834e809303340248dc900f2019c1fe85db050a083412881c506b1012603c804900ea1dc4033802f0932098c008407980ea1dc403383fd050a0a0c01780790482004400280a1075a04fc25c831d016101e60d483fd0bb600bc0038615139600149399157246a0b44933407587fa0a0c017820d0446218c00d8651002201d44e5800480eb0a0c033820d07fa088c431801b0ca2033401385db06b1019e1fe8285050603341068777270208940f6886300365284328405f80e21afc87e8087251501261fe85db005e100c00386150a16032c45440118c2a0042021c0a5179d006600b804300320d1441b87b11a4204446ba81e51ded007e08083fd005600bc003861524e2457c93f929b21f200c42b783b30c66211c91e87a100be007c10e8219095a0924033401f82020a14003802f21f2457c018929b24fe15bc1d98841117618541fe8633247a176c94685ad0ba21bb442387a124e200ac12b80490ee21ddc00b801f0696019e751928680931bb41fe85db005e49c4066820d080600ac003826504461804428865f2bde006c0e0831d0ca2057c05e80050775007e07a8e14802f326c007802d06fa034c00b8de7003e019c0aa804911021f1c0b7813d01e601e4249806b12ee098c4338d67031e062c03a4079805a0df4069804910fa05a409e80f3005e378c06280eb0146341a024c01f1bde005c6f38067001e00b434a86b9081a01246b48de904ba046a024c00f0236061c00b8de700ce007c6f786b9081a01246f68155001e00b41be80d3027a1a54079825d1bd2)) (q (ReplayFast.packedGroup 6 0x6615c8018806b39a401a4055821a00d2029c0850069014646f8034809f12c401a404d896600d2025cff10069012615c81a280870ae40e0403f852e00d201ec269006900e6135803480634c8c01a400d808e00c40068ce28063011c006808f1a2d00a6142802a8007030c2fa83890eae000c07687ab0f5a4e3441181ab033a235416281510061000e06185f507121d5c0328029100a20a447a8003058a00c69a980da80531f3c0cf817127f9009693a9257018e0a84026926680330004633849900520014000801906fa304c01a8201004a010409d940302e90096000800b1a220504002837d006a00943d880bb1ded00b609d814103922f0c0ba4019805200141008001006a00ac00c849f027e128410f87f3093200b409d8141029e072425b8174805b010402186a9001b00342938d4b1a9233bc69a8665057d0066000802b000a00d424c8019029e127c2638d4b0a5222740124019805200b40148001182600d4100800500561264035849f1db620bc9c685f5280600640a0402b8002319a014c01102fe060a008c18310de00141b580350bea1244017810f071200ac3b18011007200046a089f11aa227d40a786950186086c21981ad006639dc44a828b006203c4014835b02ae067201ccd050bee048a008c035021e00ac3b185f5092200bc1c480110002270c67e89c50252340c21980c3043606b434a88950e7a03c4379803e802300d40008049092200e46098499084e1b543b185f50022086c01e812f0132227479b4011948a05343b185f5005e530444a88a1271a06ac02580c3035a00cc0a5818f04720a344e88010809707c409c40398ec6062c272821107123b4c6b58895112e228441193872a9652fc0dd811f01fa00e4784814d033a063c064818102590126114815f0fe6291408f84990002304c2638ed3042206fa015c5f5092200ac0af8a45093200042638d351a96352467f8d3d0cca1d5c184402b892200ac0008cfe80570124088804b19de36f4494802a8097030c36a87570bea00bc1c480011a9227644ee8d3d125202640c6887f105a21944018499057a4eb469a825b04b20a3433281b50d3a19dc1458d6f0b321044a6383a4809300046a5404190f2009201fc0c30bea14a4815814b112a15942cb938d104601249d6403789c6086c1c2818b170e4fdc04e809f006d00d60008cd2804300bc18d803f0002010401095971fce43bc01a81d7063e1dd2020d0d723ee00fc8fc91fb0b0e150435f831f240500fe000831b05ba47fa01ecd49043604e201dc001093a122424f849328760bba01bc0e1033a05c407c8144802b062c3ab84e5002900ce2978432805717d41c487570daa0374a8840298f02014402a8ca0802b005409084b4804b0b942fa88050033536c2c740178a52225c46a9387112a208c10d87630daa518cac593fd2ac6552c9a993b9013e03f414782f50ff21fdc3dd88c1026219bc009c0132b1100562948897270e086c06b812527f9004e34b83870a52225c46a889911c220643e188950ec60d245aa8e0926620464a90863b01fa166476087ef1182204433882ff0166562a008c58f00a601ec01880828017124c24f8001093a12241bc82ee800f00040c984b1040100160238001800e005401e8001000a0a12000c0070002003c00a803a800f12640088007000a01ac0058013005617b2009c00b002600040078005050a00ea009c00b000a004400385c900d61c740b1844f0c1500460558011000e000421f80b7034a0df40468c1c8023002c00282df000e0004007801109320694035844f0555004600280010255001e105800b000200140089135027e0a1408e400586360c740028001018e49d49338013061e495c003850c80270014000926722ae0c74000800524ea031c99e883d101a3ecc0098015061e495c2868f8503520d4c1bf943b003a003c156807680270c74000800b001e05bc00280c724ea499c2b684db24ae015c18c400b893e0072002c005003a127c00b40058002002c3e9800b000a000418e830f001e00640d280128033013c866401382ee00dc02591a9029246d2005c005061e000418e8013001e002c941925921de15b40198019183a49f437d81f880330694002400b800a0c3c0008013001e0c74000800b034a3072009c31d0002003c86691ad009646a401b863b004a06948da400b8ade4f8c00580fd079a43aa002c0050002003c18e803f0172004c34780b5032a0c3c014801925061afc9e59276803300641d94029809e43ba00cc84700321b3a002c30f0002001400791b7063a01a402080290095001618e831b0002003c002816f01721a3c8db90cd00e24f2c8d7401380820004009830f009d004e01f80010082003c00082d30026457c0ea916280273b1442380130146016a027d0eb03f643f2020c001001e02e430590ef24fe45649418031061e1afc92c959911ae0c6c3dd91ad02ee0fb201fc177000243bc18790eb03f60c7487e40298ada000401488d7108a3b141da8037218100a62b680012b3219b435b86fb00d6116492f4005800a0004014803f219a114c877403f807e0012014c005005200fe00a831b0b9600043058011089a44d40b1804103a2034a014c005000202e42e580b5183a20ec031855d030600a4015c5c908a6182a014c001061e00a48d691b123520e8c47785ad0476) (q (ReplayFast.packedGroup 5 0x304c1b593c50e721cdc00e802f001e05fc4378009009600840058d4b13ea27c46a88d0519ea1674219818b0062225444d828710462324231836105ea16ac20b80908017001c0008003278a1cdc004804b06ee304c1b58739045200840ae8285055e0c3c18e825300a201540c2803100720584143803f022a091c206800b1da6558c44c8ce1028e33f2005c00119fe33bc69e8095297d0026003800302fe05bc008400380560014003800100060de40048d4b177200346a84009800e0004001802906ee304c1bc836b061e0c740048017009a004c5d9800b10122e92009c00700020ddc60980030012008402b8257002600647699589002a225467089bf137600dc43b4019800233bc48e8d348027001c0008377182610fc00980011a41005e003800500021d5c60981cd0712030c2fa8011008233fc37c86d5035e33bc9a08d3d0d2a007a00ac001000a13940098ba3002e2e92009c001000a13940098ce1137e26ec00a4003800e00041bc8d27000e0004002802905c600ac129938303de0c741b5877306ee304c0e683790506125c247806b098e57840e185a7000600f40188287279200fc01a870701ee0064093955306760aec333866119fe33ec4e289c319fa195c07381970be6031452083b903b61f7200cc0011766558c5d24003800a000401482e5000500364a88041009a33d2005c001000e00141bb8c1306f20dac5d98ba51746004427280168013000400289e913da340c6a48015176d000e0038377182601cc008849700d6049c2638047000610cc0198899047221d405483a307521152001c00706ee131c03580071a9627746098127039a011c1b5833b0df233fc09986ef0005001e01580070932128424f800102de0064027802f00160df4609802d00420a1400e8009092200840008047063a0c3c25f80250f961aa401194eb0a51002e003816f0032013c142849f0922128424c802f004e002c522815b0042000418e84bf1076014c101400b8002011c1078c13098e00b400686a9068e14a444c887b063a008a003c285063a00ec0038285005e00740108009061e0092003c28504a6008400080470036001c0ef8193009e010427e800b09261a2429681ff0c3601fa00dc285063a12741b7848f092e0a1412882830002011c37b801b009e00f40e3806b0ffa55bc44c887b0002011c0108023008a0bb468683a10cee343c20681e70372097a011c021000220ec2068afb19c619dc686401b893a0004023801b038e01043fe401b8002011c02495e1093a123c24b828500420a0c353826d04de02bc011806b183a20ec21c8437008607f400d4057850600aa008c2b90021) (ReplayFast.packedGroup 0 0x3b000203bc0008c67000e0014000800306ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34533 : (runProg 6 (evenMask 217) (s34533,get4 s34533 0) p34533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z6444,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z4336 u38 38) u102 102),(R Z7213 u88 88),(R u79 Z753 79)⟩,⟨(R u104 Z2065 104),(R Z5066 u20 20),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2834 127),Z5741,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,Z6623,(R u1 Z207 1)⟩,⟨(R (R (R Z1020 u68 68) u92 92) u116 116),Z4676,(R (R Z7529 u88 88) u98 98),(R (R (R Z1020 u68 68) u92 92) u116 116)⟩,⟨(R Z2241 u99 99),(R Z5219 u20 20),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3003,(R Z5955 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R Z6814 u68 68),(R u1 Z420 1)⟩,⟨(R u90 Z1262 90),Z4800,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2395 u102 102),(R Z5360 u86 86),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3200 u30 30),Z6102,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 Z595 108),Z4164,Z7023,(R u108 Z595 108)⟩,⟨Z1553,(R (R Z4912 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2594,Z5490,Z2594,Z2594⟩,⟨Z3319,Z6242,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3587,(R Z6485 u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4456,(R Z7291 u116 116),(R u79 Z786 79)⟩,⟨Z2109,(R (R Z5093 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2880 u40 40),(R (R Z5801 u38 38) u102 102),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z259,Z3764,Z6694,Z259⟩,⟨Z1075,Z4736,(R Z7576 u92 92),Z1075⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5262 u20 20),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3045 127),(R (R Z5992 u68 68) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,Z4000,(R Z6887 u88 88),Z460⟩,⟨(R u90 Z1334 90),Z4833,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2470,(R (R (R Z5386 u38 38) u86 86) u102 102),Z2470,Z2470⟩,⟨Z3224,(R Z6135 u99 99),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4220 u20 20) u38 38) u102 102),(R Z7072 u98 98),(R u79 Z657 79)⟩,⟨Z1659,(R Z4937 u86 86),Z1659,Z1659⟩,⟨(R (R Z2671 u20 20) u36 36),Z5604,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3359,Z6328,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z6556 u98 98),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4542,(R Z7410 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2141,Z5147,Z2141,Z2141⟩,⟨(R u49 Z2929 49),Z5824,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R (R Z6717 u68 68) u88 88),(R u15 Z305 15)⟩,⟨Z1148,Z4757,(R Z7684 u92 92),Z1148⟩,⟨Z2331,(R Z5297 u20 20),Z2331,Z2331⟩,⟨(R Z3092 u44 44),Z6030,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z498,Z4044,Z6915,Z498⟩,⟨(R Z1392 u92 92),Z4855,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2522 49),(R Z5407 u86 86),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),Z6168,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4264 u86 86),(R Z7112 u92 92),(R Z697 u30 30)⟩,⟨(R Z1787 u36 36),(R (R Z4982 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z5651,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3433,(R (R Z6366 u88 88) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R Z6588 u99 99),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),(R (R Z4610 u38 38) u102 102),(R (R Z7498 u88 88) u116 116),(R Z939 u20 20)⟩,⟨Z2169,(R (R Z5195 u20 20) u86 86),Z2169,Z2169⟩,⟨Z2971,Z5865,Z2971,Z2971⟩⟩,⟨⟨Z354,Z3860,(R Z6760 u68 68),Z354⟩,⟨Z1190,(R Z4780 u20 20),(R Z7796 u99 99),Z1190⟩,⟨Z2360,(R Z5340 u86 86),Z2360,Z2360⟩,⟨(R u127 Z3153 127),(R Z6064 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4108,(R Z6957 u88 88),(R u79 Z545 79)⟩,⟨(R Z1471 u30 30),Z4888,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2540 113),Z5448,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z6202,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4301 u86 86),(R Z7170 u116 116),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),Z5033,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z5705,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3489,(R Z6398 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R (R Z6455 u92 92) u98 98),(R u1 Z8 1)⟩,⟨Z758,Z4352,Z7226,Z758⟩,⟨(R u104 Z2076 104),(R Z5071 u20 20),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z5748,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z6659,(R u65 Z221 65)⟩,⟨Z1025,Z4696,(R (R Z7537 u88 88) u99 99),Z1025⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3008,(R Z5962 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),Z3902,(R (R Z6842 u68 68) u98 98),(R u1 Z426 1)⟩,⟨Z1274,Z4806,Z1274,Z1274⟩,⟨(R Z2399 u102 102),(R Z5365 u86 86),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3208,Z6112,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z619 15),Z4180,(R Z7034 u116 116),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4920,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z5500,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z6278,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z6492 u92 92),(R u65 Z31 65)⟩,⟨(R u79 Z790 79),(R (R Z4478 u38 38) u102 102),(R (R Z7311 u88 88) u99 99),(R u79 Z790 79)⟩,⟨Z2116,Z5099,Z2116,Z2116⟩,⟨(R Z2884 u40 40),(R (R Z5807 u38 38) u102 102),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3773,Z6698,(R Z270 u38 38)⟩,⟨Z1082,(R (R Z4742 u38 38) u102 102),(R Z7630 u116 116),Z1082⟩,⟨Z2302,(R Z5267 u20 20),Z2302,Z2302⟩,⟨(R u127 Z3056 127),(R Z6006 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z477,Z4006,Z6895,Z477⟩,⟨Z1344,Z4837,Z1344,Z1344⟩,⟨(R Z2478 u40 40),(R Z5391 u86 86),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),Z6146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R Z4230 u20 20),(R Z7082 u88 88),Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z5618 u38 38) u102 102),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3380,(R Z6340 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R Z6562 u98 98),(R u65 Z69 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4590 u38 38) u102 102),(R (R Z7431 u92 92) u116 116),(R (R Z886 u20 20) u26 26)⟩,⟨Z2145,(R (R Z5160 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z5839,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,(R Z6730 u68 68),(R u15 Z317 15)⟩,⟨Z1167,Z4764,(R Z7755 u98 98),Z1167⟩,⟨Z2342,(R Z5311 u20 20),Z2342,Z2342⟩,⟨(R u108 Z3109 108),Z6035,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4054 u20 20),(R Z6932 u88 88),(R u90 Z504 90)⟩,⟨Z1404,(R (R Z4869 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z5413 u86 86),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z6178 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z712,(R Z4270 u86 86),(R Z7131 u98 98),Z712⟩,⟨Z1871,(R (R Z4993 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2750,Z5661,Z2750,Z2750⟩,⟨Z3451,(R Z6372 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3697,(R Z6594 u99 99),(R Z162 u20 20)⟩,⟨Z949,(R (R Z4617 u38 38) u102 102),(R (R (R Z7503 u88 88) u92 92) u99 99),Z949⟩,⟨(R u108 Z2178 108),(R (R Z5200 u20 20) u86 86),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2986,Z5872,Z2986,Z2986⟩⟩,⟨⟨(R Z376 u40 40),Z3866,(R Z6789 u68 68),(R Z376 u40 40)⟩,⟨Z1197,(R Z4784 u86 86),(R Z7841 u116 116),Z1197⟩,⟨(R Z2369 u38 38),(R Z5345 u86 86),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3164 127),Z6071,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4124 u20 20),(R (R Z6972 u92 92) u98 98),(R u79 Z556 79)⟩,⟨Z1499,Z4894,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z5457,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6212,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4305 u86 86),(R Z7190 u92 92),(R u15 Z741 15)⟩,⟨Z1989,Z5048,Z1989,Z1989⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z5720 u38 38) u102 102),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3496,(R Z6411 u98 98),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z6462 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4424,(R Z7253 u98 98),(R u15 Z762 15)⟩,⟨Z2086,(R Z5077 u86 86),Z2086,Z2086⟩,⟨(R u127 Z2852 127),(R (R Z5791 u38 38) u102 102),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,(R Z6664 u116 116),(R u65 Z232 65)⟩,⟨Z1048,Z4710,(R (R Z7554 u88 88) u116 116),Z1048⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5246 u20 20),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3018,(R Z5970 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R Z6870 u68 68),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4810,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5369 u86 86),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z6118,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4190 u20 20) u86 86),(R Z7039 u88 88),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4925 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z5507,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,(R Z6294 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z6537 u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z4504,Z7397,(R u79 Z794 79)⟩,⟨Z2125,(R (R Z5129 u38 38) u102 102),Z2125,Z2125⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z5811 u38 38) u102 102),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3795,(R Z6704 u116 116),(R Z294 u86 86)⟩,⟨Z1089,Z4748,(R (R Z7646 u92 92) u98 98),Z1089⟩,⟨Z2315,(R (R (R Z5281 u20 20) u38 38) u102 102),Z2315,Z2315⟩,⟨Z3068,(R (R Z6018 u68 68) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u26 26),Z4020,Z6900,(R Z483 u26 26)⟩,⟨Z1364,Z4846,Z1364,Z1364⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5397 u86 86),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3244 63),Z6156,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z684,(R Z4240 u20 20),(R Z7087 u88 88),Z684⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4947 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),(R (R Z5623 u38 38) u102 102),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3397,(R Z6350 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R Z6568 u98 98),(R u1 Z90 1)⟩,⟨(R u90 Z904 90),(R (R Z4596 u38 38) u102 102),(R Z7483 u116 116),(R u90 Z904 90)⟩,⟨Z2155,(R (R Z5164 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z5847,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R Z6742 u68 68),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R (R Z4768 u20 20) u86 86),(R Z7764 u98 98),(R Z1176 u88 88)⟩,⟨Z2347,(R Z5316 u86 86),Z2347,Z2347⟩,⟨(R u63 Z3126 63),(R Z6047 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4060 u86 86),(R Z6943 u116 116),(R u15 Z517 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4874 u38 38) u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),(R Z5417 u86 86),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z6184,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4279 u38 38) u86 86) u102 102),(R Z7136 u98 98),(R u94 Z716 94)⟩,⟨(R Z1892 u38 38),Z5009,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z5677 u38 38) u102 102),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3458,(R Z6386 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3704,(R Z6600 u99 99),(R (R Z166 u20 20) u36 36)⟩,⟨Z964,Z4628,(R (R (R Z7509 u88 88) u92 92) u116 116),Z964⟩,⟨Z2203,(R (R Z5206 u20 20) u86 86),Z2203,Z2203⟩,⟨(R Z2990 u26 26),(R Z5915 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u104 Z383 104),Z3875,(R (R (R Z6797 u68 68) u88 88) u99 99),(R u104 Z383 104)⟩,⟨(R Z1207 u20 20),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7852 u116 116),(R Z1207 u20 20)⟩,⟨Z2377,(R Z5349 u86 86),Z2377,Z2377⟩,⟨Z3183,Z6088,Z3183,Z3183⟩⟩,⟨⟨Z567,Z4132,(R Z6980 u92 92),Z567⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4899,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2548 49),Z5463,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z6223 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4309 u86 86),(R Z7199 u116 116),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),Z5054,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z5724 u38 38) u102 102),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3505,Z6420,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z6478 u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4440,(R Z7263 u99 99),(R u15 Z766 15)⟩,⟨Z2104,(R Z5085 u86 86),Z2104,Z2104⟩,⟨Z2863,(R (R Z5797 u38 38) u102 102),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z6670,(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),Z4728,(R Z7563 u88 88),(R Z1070 u86 86)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5255 u20 20),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3030 63),(R (R Z5982 u68 68) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3987 u86 86),(R (R Z6882 u68 68) u116 116),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z4827,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,(R Z6130 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z646 79),(R Z4204 u20 20),Z7051,(R u79 Z646 79)⟩,⟨(R Z1629 u30 30),(R Z4933 u20 20),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2658,(R (R Z5599 u38 38) u102 102),Z2658,Z2658⟩,⟨Z3352,(R Z6310 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z6546 u98 98),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4519 u38 38) u102 102),(R Z7405 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2133,Z5143,Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3810,Z6712,(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z4752 u86 86),(R (R Z7651 u92 92) u98 98),Z1129⟩,⟨Z2326,(R Z5289 u20 20),Z2326,Z2326⟩,⟨Z3080,(R Z6023 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u90 Z488 90),Z4034,(R Z6907 u98 98),(R u90 Z488 90)⟩,⟨Z1387,Z4851,Z1387,Z1387⟩,⟨(R u49 Z2514 49),(R Z5401 u86 86),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z6162,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R Z4256 u86 86),(R Z7093 u88 88),Z693⟩,⟨Z1782,(R Z4951 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2731 113),Z5644,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3417,(R (R Z6361 u88 88) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R Z6578 u99 99),(R u1 Z101 1)⟩,⟨Z934,(R (R Z4602 u38 38) u102 102),(R (R Z7491 u88 88) u98 98),Z934⟩,⟨(R u108 Z2163 108),Z5184,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2961,Z5852,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z3849,(R Z6751 u68 68),(R u79 Z343 79)⟩,⟨Z1181,(R Z4773 u20 20),(R Z7768 u98 98),Z1181⟩,⟨Z2352,(R Z5323 u86 86),Z2352,Z2352⟩,⟨(R u63 Z3138 63),(R Z6055 u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4085 u38 38) u102 102),(R (R Z6949 u88 88) u98 98),(R u15 Z531 15)⟩,⟨Z1466,Z4884,Z1466,Z1466⟩,⟨(R u113 Z2535 113),Z5439,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z6196 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4297 u86 86),Z7162,(R u15 Z727 15)⟩,⟨Z1897,(R (R Z5025 u38 38) u102 102),Z1897,Z1897⟩,⟨(R Z2778 u38 38),Z5698,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3464,(R (R Z6392 u88 88) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3718,Z6616,(R u1 Z199 1)⟩,⟨Z969,Z4648,(R (R Z7523 u88 88) u98 98),Z969⟩,⟨(R Z2212 u44 44),(R Z5211 u20 20),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2997,Z5938,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R (R (R Z6803 u68 68) u88 88) u116 116),(R u1 Z408 1)⟩,⟨Z1254,(R Z4795 u86 86),Z1254,Z1254⟩,⟨Z2384,(R (R (R Z5354 u38 38) u86 86) u102 102),Z2384,Z2384⟩,⟨Z3191,Z6095,Z3191,Z3191⟩⟩,⟨⟨Z582,Z4147,(R (R Z6998 u98 98) u116 116),Z582⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4903,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2572 113),(R (R Z5479 u38 38) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3300 127),Z6230,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4324,(R (R Z7205 u88 88) u98 98),(R u79 Z749 79)⟩,⟨(R Z2029 u99 99),(R Z5061 u20 20),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z2821 63),Z5734,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3524,Z6436,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z6446,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4340,(R Z7214 u88 88),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5068 u20 20),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2837 127),Z5742,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3733,Z6624,(R u1 Z211 1)⟩,⟨(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),Z4680,(R (R Z7530 u88 88) u98 98),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R u108 Z2269 108),(R Z5220 u20 20),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u90 Z3004 90),(R Z5958 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z421 1),Z3885,(R Z6817 u68 68),(R u1 Z421 1)⟩,⟨(R u90 Z1264 90),Z4801,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2396 u102 102),(R Z5361 u86 86),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3201 u30 30),Z6104,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u108 Z604 108),Z4168,Z7026,(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4916,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z5492,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,(R Z6246 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z6486 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),Z4460,Z7292,(R u79 Z787 79)⟩,⟨Z2110,Z5095,Z2110,Z2110⟩,⟨Z2881,(R (R Z5802 u38 38) u102 102),Z2881,Z2881⟩⟩,⟨⟨Z261,Z3765,Z6695,Z261⟩,⟨Z1077,Z4738,(R Z7577 u92 92),Z1077⟩,⟨(R u108 Z2291 108),(R Z5264 u20 20),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3049 127),(R (R Z5994 u68 68) u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z466,Z4001,(R Z6889 u92 92),Z466⟩,⟨(R (R u90 Z1338 90) u92 92),Z4834,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z5387 u38 38) u86 86) u102 102),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R Z6136 u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4224 u20 20),(R Z7079 u116 116),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4939 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5605,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3372,Z6334,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z6558 u98 98) u116 116),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4544,Z7422,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2142,(R (R Z5157 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u49 Z2930 49),Z5828,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R (R Z6719 u68 68) u92 92),(R u15 Z308 15)⟩,⟨Z1153,(R (R Z4759 u38 38) u102 102),(R (R Z7685 u92 92) u116 116),Z1153⟩,⟨Z2338,(R Z5307 u20 20),Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z6031,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),Z4046,Z6916,(R u90 Z499 90)⟩,⟨Z1393,Z4856,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z5408 u86 86),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z6170,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R Z4265 u86 86),(R Z7114 u92 92),Z702⟩,⟨(R Z1788 u36 36),Z4988,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z5654 u38 38) u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3434,(R (R Z6368 u88 88) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3684,(R (R Z6590 u99 99) u116 116),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z940 u20 20),(R (R Z4612 u38 38) u102 102),(R Z7499 u88 88),(R Z940 u20 20)⟩,⟨Z2172,(R (R Z5196 u20 20) u86 86),Z2172,Z2172⟩,⟨Z2976,Z5866,Z2976,Z2976⟩⟩,⟨⟨Z359,Z3861,(R (R Z6761 u68 68) u116 116),Z359⟩,⟨Z1191,(R Z4781 u20 20),Z7814,Z1191⟩,⟨Z2361,(R Z5341 u86 86),Z2361,Z2361⟩,⟨(R u127 Z3154 127),(R Z6066 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4112,(R Z6958 u88 88),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),Z4891,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2541,Z5450,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6204,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4302 u86 86),(R Z7171 u116 116),(R u15 Z733 15)⟩,⟨(R Z1922 u102 102),Z5039,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u86 86),(R (R Z5717 u38 38) u102 102),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3491,(R Z6399 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R (R Z6456 u92 92) u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4356,(R (R Z7235 u92 92) u116 116),(R u15 Z759 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5072 u20 20),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),Z5750,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,Z6660,(R u65 Z225 65)⟩,⟨Z1037,Z4700,(R (R Z7538 u88 88) u99 99),Z1037⟩,⟨(R u108 Z2274 108),(R Z5243 u20 20),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u90 Z3009 90),(R Z5963 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3938 u38 38) u102 102),(R (R Z6844 u68 68) u98 98),(R u65 Z434 65)⟩,⟨Z1280,Z4807,Z1280,Z1280⟩,⟨(R Z2400 u102 102),(R Z5366 u86 86),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3211,(R Z6114 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4184,(R Z7035 u116 116),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4921 u20 20) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2606 49),Z5503,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3325,(R Z6282 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z6534 u98 98) u99 99),(R u65 Z32 65)⟩,⟨(R u79 Z791 79),(R (R Z4480 u38 38) u102 102),(R (R Z7317 u88 88) u116 116),(R u79 Z791 79)⟩,⟨Z2119,Z5116,Z2119,Z2119⟩,⟨(R Z2885 u40 40),(R (R Z5808 u38 38) u102 102),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,Z6700,(R Z272 u38 38)⟩,⟨Z1083,Z4744,(R Z7631 u116 116),Z1083⟩,⟨Z2303,(R (R (R Z5277 u20 20) u38 38) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3057 127),(R Z6008 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4008,Z6897,(R Z480 u26 26)⟩,⟨Z1349,Z4838,Z1349,Z1349⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5393 u86 86),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),Z6147,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,(R Z4232 u20 20),(R (R Z7083 u88 88) u92 92),Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4944 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),(R (R Z5619 u38 38) u102 102),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3392,Z6344,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3644,(R Z6563 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z887 u20 20),(R (R Z4592 u38 38) u102 102),(R Z7432 u92 92),(R Z887 u20 20)⟩,⟨Z2146,(R (R Z5161 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z5842,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z6731 u68 68),(R u15 Z318 15)⟩,⟨Z1168,Z4765,(R (R Z7756 u98 98) u116 116),Z1168⟩,⟨Z2343,(R Z5312 u20 20),Z2343,Z2343⟩,⟨(R (R Z3119 u92 92) u116 116),Z6036,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z507,(R Z4057 u86 86),(R Z6934 u92 92),Z507⟩,⟨Z1413,(R (R Z4870 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z5414 u86 86),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6179 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4272 u86 86),(R Z7133 u98 98),(R u94 Z713 94)⟩,⟨Z1885,Z4998,Z1885,Z1885⟩,⟨Z2753,(R (R Z5673 u38 38) u102 102),Z2753,Z2753⟩,⟨Z3452,(R Z6378 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3699,(R Z6595 u99 99),(R Z163 u36 36)⟩,⟨Z950,(R (R Z4620 u38 38) u102 102),(R (R Z7504 u88 88) u92 92),Z950⟩,⟨Z2181,(R (R Z5202 u20 20) u86 86),Z2181,Z2181⟩,⟨(R Z2987 u26 26),Z5882,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z377 u40 40),Z3868,(R (R Z6793 u68 68) u88 88),(R Z377 u40 40)⟩,⟨Z1198,(R Z4786 u86 86),Z7842,Z1198⟩,⟨(R Z2370 u38 38),(R Z5346 u86 86),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3166 127),Z6079,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4126 u86 86),(R (R Z6973 u92 92) u99 99),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4896,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2545 49),Z5460,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),Z6218,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4306 u86 86),(R Z7192 u98 98),(R u79 Z742 79)⟩,⟨Z1990,Z5050,Z1990,Z1990⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z5721 u38 38) u102 102),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3498,(R Z6412 u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R Z6464 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4428,(R (R Z7254 u98 98) u116 116),(R u15 Z763 15)⟩,⟨Z2087,(R (R (R Z5079 u38 38) u86 86) u102 102),Z2087,Z2087⟩,⟨Z2855,(R (R Z5792 u38 38) u102 102),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z6666,(R u65 Z233 65)⟩,⟨Z1063,Z4712,(R Z7556 u88 88),Z1063⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5247 u20 20),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3019 63),(R (R Z5975 u68 68) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R Z6873 u68 68),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4811,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5370 u86 86),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,Z6120,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4191 u20 20) u86 86),(R Z7043 u98 98),(R u15 Z633 15)⟩,⟨Z1606,(R Z4926 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z5587,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3333,(R Z6296 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z6538 u98 98),(R u1 Z37 1)⟩,⟨Z810,Z4512,(R Z7398 u88 88),Z810⟩,⟨Z2128,(R (R Z5139 u38 38) u102 102),Z2128,Z2128⟩,⟨Z2912,(R (R Z5812 u38 38) u102 102),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z3797,(R Z6706 u116 116),(R Z295 u102 102)⟩,⟨Z1092,Z4749,(R (R Z7648 u92 92) u98 98),Z1092⟩,⟨Z2318,(R (R (R Z5282 u20 20) u38 38) u102 102),Z2318,Z2318⟩,⟨Z3071,(R (R Z6019 u68 68) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),Z4024,Z6902,(R Z484 u26 26)⟩,⟨Z1366,Z4847,Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z5398 u86 86),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R Z6158 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,(R Z4244 u20 20),(R Z7089 u88 88),Z686⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4948 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z5635,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3399,(R (R Z6353 u88 88) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R Z6570 u99 99),(R u1 Z91 1)⟩,⟨(R u90 Z905 90),(R (R Z4598 u38 38) u102 102),Z7485,(R u90 Z905 90)⟩,⟨Z2156,Z5166,Z2156,Z2156⟩,⟨(R u113 Z2955 113),Z5848,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3843,(R Z6746 u68 68),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z4769 u20 20),(R Z7765 u98 98),(R Z1177 u88 88)⟩,⟨Z2348,(R (R (R Z5318 u38 38) u86 86) u102 102),Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z6048 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4064,Z6944,(R u15 Z518 15)⟩,⟨Z1447,(R (R Z4875 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z5431,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z6186 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4280 u38 38) u86 86) u102 102),(R Z7143 u99 99),(R u94 Z717 94)⟩,⟨(R Z1893 u38 38),(R (R Z5021 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2775,(R (R Z5679 u38 38) u102 102),Z2775,Z2775⟩,⟨Z3460,(R Z6387 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3708,Z6607,(R (R Z167 u20 20) u36 36)⟩,⟨Z965,Z4632,(R (R Z7510 u88 88) u92 92),Z965⟩,⟨Z2204,(R (R Z5207 u20 20) u86 86),Z2204,Z2204⟩,⟨(R Z2991 u26 26),(R Z5918 u99 99),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u104 Z394 104),Z3876,(R (R Z6798 u68 68) u88 88),(R u104 Z394 104)⟩,⟨Z1235,(R Z4791 u86 86),Z1235,Z1235⟩,⟨Z2378,(R Z5350 u86 86),Z2378,Z2378⟩,⟨Z3185,(R Z6090 u116 116),Z3185,Z3185⟩⟩,⟨⟨Z573,Z4140,(R Z6981 u92 92),Z573⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4900,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2549 49),(R (R Z5474 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R Z6224 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4310 u86 86),Z7200,(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),(R (R Z5057 u20 20) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z5725,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3506,Z6426,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z6479 u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4444,Z7279,(R u15 Z767 15)⟩,⟨Z2105,(R Z5086 u86 86),Z2105,Z2105⟩,⟨Z2866,(R (R Z5798 u38 38) u102 102),Z2866,Z2866⟩⟩,⟨⟨Z247,Z3761,Z6672,Z247⟩,⟨(R Z1071 u86 86),Z4733,(R (R Z7564 u88 88) u116 116),(R Z1071 u86 86)⟩,⟨(R u108 Z2284 108),(R (R (R Z5259 u20 20) u38 38) u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3035 63),(R (R Z5984 u68 68) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3988 u86 86),(R Z6883 u68 68),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4829 u38 38) u102 102),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),(R Z6131 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4208 u20 20),Z7052,(R u79 Z647 79)⟩,⟨(R Z1630 u30 30),(R Z4934 u20 20),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2668 u36 36),Z5601,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3353,(R Z6311 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z6547 u98 98),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4520 u38 38) u102 102),(R Z7407 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,Z5144,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3813,(R Z6713 u68 68),(R (R Z299 u86 86) u102 102)⟩,⟨Z1130,Z4753,(R (R Z7658 u92 92) u99 99),Z1130⟩,⟨Z2327,(R Z5294 u20 20),Z2327,Z2327⟩,⟨Z3082,(R Z6024 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z491 90),Z4036,(R Z6908 u99 99),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),Z4852,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2515 49),(R Z5402 u86 86),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6163,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4261 u86 86),(R Z7094 u88 88),(R Z694 u30 30)⟩,⟨Z1783,Z4953,Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z5647,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3418,(R (R Z6362 u88 88) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R Z6579 u99 99),(R u1 Z103 1)⟩,⟨Z935,(R (R Z4604 u38 38) u102 102),(R (R Z7492 u88 88) u99 99),Z935⟩,⟨(R u108 Z2165 108),Z5187,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,Z5853,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R (R Z6755 u68 68) u99 99),(R u79 Z346 79)⟩,⟨Z1184,(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z7783 u99 99),Z1184⟩,⟨Z2354,(R Z5324 u86 86),Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R Z6056 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4086 u38 38) u102 102),(R (R Z6950 u88 88) u99 99),(R u79 Z539 79)⟩,⟨Z1467,Z4885,Z1467,Z1467⟩,⟨(R u113 Z2536 113),Z5440,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z6198 u99 99),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4298 u86 86),(R Z7167 u116 116),(R u15 Z728 15)⟩,⟨Z1911,(R (R Z5026 u38 38) u102 102),Z1911,Z1911⟩,⟨(R Z2779 u38 38),Z5699,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3465,(R Z6394 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3719,(R Z6619 u116 116),(R u1 Z200 1)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z4657,(R (R Z7525 u88 88) u98 98),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R Z2214 u44 44),(R (R (R Z5213 u20 20) u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z2998 90),(R Z5942 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R (R Z6804 u68 68) u88 88),(R u1 Z411 1)⟩,⟨(R Z1257 u26 26),(R Z4796 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2386,(R Z5355 u86 86),Z2386,Z2386⟩,⟨Z3194,Z6096,Z3194,Z3194⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4154 u38 38) u102 102),(R Z7000 u98 98),(R Z587 u44 44)⟩,⟨(R u94 Z1542 94),(R Z4904 u20 20),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2574 113),(R (R Z5480 u38 38) u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3316,Z6232,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z750 79),Z4326,(R (R Z7206 u88 88) u99 99),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5062 u20 20),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2824 63),Z5735,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3525,(R Z6438 u116 116),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,Z6448,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4344,(R Z7218 u99 99),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5069 u20 20),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2840 127),Z5744,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3735,Z6626,(R u1 Z212 1)⟩,⟨(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),Z4684,(R (R Z7535 u88 88) u99 99),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5221 u20 20),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u90 Z3006 90),(R Z5959 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z423 1),Z3886,(R (R (R Z6819 u68 68) u92 92) u98 98),(R u1 Z423 1)⟩,⟨(R u90 Z1265 90),Z4802,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2397,(R Z5362 u86 86),Z2397,Z2397⟩,⟨(R Z3202 u30 30),Z6106,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4172,(R Z7031 u116 116),(R (R Z612 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4917,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z5493,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,(R Z6254 u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z6487 u92 92),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4464,(R Z7293 u88 88),(R u79 Z788 79)⟩,⟨Z2112,Z5096,Z2112,Z2112⟩,⟨(R Z2882 u40 40),(R (R Z5803 u38 38) u102 102),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z268,Z3767,Z6696,Z268⟩,⟨Z1079,Z4739,(R Z7596 u98 98),Z1079⟩,⟨Z2295,(R Z5265 u20 20),Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R (R Z5996 u68 68) u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z470,Z4003,(R Z6891 u98 98),Z470⟩,⟨Z1341,Z4835,Z1341,Z1341⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z5388 u38 38) u86 86) u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),Z6139,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4226 u20 20),Z7080,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4940 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5606,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3375,Z6336,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z6559 u98 98) u116 116),(R u65 Z66 65)⟩,⟨Z864,Z4548,(R (R Z7424 u92 92) u98 98),Z864⟩,⟨Z2143,(R (R Z5158 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z5832,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R (R Z6721 u68 68) u98 98),(R u15 Z309 15)⟩,⟨Z1154,Z4761,(R Z7687 u92 92),Z1154⟩,⟨Z2340,(R Z5308 u20 20),Z2340,Z2340⟩,⟨(R Z3096 u44 44),Z6032,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z501 90),Z4048,(R Z6920 u92 92),(R u90 Z501 90)⟩,⟨Z1400,Z4857,Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R Z5410 u86 86),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z6174,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4267 u86 86),(R Z7116 u92 92),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),Z4989,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z5657,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3437,(R Z6370 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3686,(R (R Z6591 u99 99) u116 116),Z146⟩,⟨(R Z941 u20 20),(R (R Z4614 u38 38) u102 102),(R Z7500 u88 88),(R Z941 u20 20)⟩,⟨(R u108 Z2174 108),(R (R Z5197 u20 20) u86 86),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2977,Z5869,Z2977,Z2977⟩⟩,⟨⟨Z364,Z3863,(R Z6762 u68 68),Z364⟩,⟨Z1192,(R Z4782 u20 20),Z7838,Z1192⟩,⟨Z2364,(R (R (R Z5343 u38 38) u86 86) u102 102),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R Z6067 u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R Z6968 u116 116),(R u79 Z551 79)⟩,⟨(R u94 Z1481 94),Z4892,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2542 49),Z5451,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z6210,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4303 u86 86),Z7172,(R u15 Z735 15)⟩,⟨Z1923,Z5044,Z1923,Z1923⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z5718 u38 38) u102 102),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3493,(R Z6402 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R (R Z6458 u92 92) u99 99),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4360,(R Z7236 u92 92),(R u15 Z760 15)⟩,⟨Z2083,(R Z5073 u86 86),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z5751,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,(R Z6662 u116 116),(R u65 Z226 65)⟩,⟨Z1038,Z4704,(R (R Z7543 u88 88) u116 116),Z1038⟩,⟨(R u108 Z2275 108),(R Z5244 u20 20),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u90 Z3010 90),(R Z5964 u68 68),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z437 65),Z3958,(R (R Z6847 u68 68) u98 98),(R u65 Z437 65)⟩,⟨Z1287,Z4808,Z1287,Z1287⟩,⟨Z2401,(R Z5367 u86 86),Z2401,Z2401⟩,⟨(R u94 Z3212 94),(R Z6115 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,Z7036,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4922 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2607 49),Z5505,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3326,Z6286,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z6535 u98 98) u99 99),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),Z4496,Z7331,(R u79 Z792 79)⟩,⟨Z2121,(R (R Z5118 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u104 Z2888 104),(R (R Z5809 u38 38) u102 102),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z275,Z3793,(R Z6702 u116 116),Z275⟩,⟨Z1086,Z4746,Z7632,Z1086⟩,⟨Z2312,(R (R (R Z5278 u20 20) u38 38) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3062 127),(R Z6015 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z481,(R (R Z4014 u38 38) u102 102),(R Z6898 u116 116),Z481⟩,⟨Z1356,Z4841,Z1356,Z1356⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5395 u86 86),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 Z3239 63),Z6148,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z678,(R Z4234 u20 20),(R (R Z7085 u88 88) u98 98),Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4945 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z5621 u38 38) u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3393,Z6346,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z6564 u98 98),Z88⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4593 u38 38) u102 102),(R Z7433 u92 92),(R (R Z888 u20 20) u26 26)⟩,⟨Z2153,(R (R Z5162 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z5843,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R (R Z6734 u68 68) u88 88),(R u15 Z320 15)⟩,⟨Z1171,Z4766,(R Z7758 u98 98),Z1171⟩,⟨Z2344,(R Z5314 u86 86),Z2344,Z2344⟩,⟨Z3124,Z6038,Z3124,Z3124⟩⟩,⟨⟨Z512,(R Z4058 u86 86),(R Z6936 u98 98),Z512⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4872 u38 38) u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),(R Z5415 u86 86),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z6180 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4277 u38 38) u86 86) u102 102),(R (R Z7134 u98 98) u116 116),(R u94 Z714 94)⟩,⟨Z1886,(R (R Z5003 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2757,(R (R Z5675 u38 38) u102 102),Z2757,Z2757⟩,⟨Z3454,(R Z6379 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3701,(R Z6596 u99 99),(R (R Z164 u20 20) u36 36)⟩,⟨Z951,Z4621,(R (R Z7506 u88 88) u92 92),Z951⟩,⟨(R Z2187 u98 98),(R (R Z5204 u20 20) u86 86),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2988 u26 26),Z5887,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z378 u40 40),Z3873,(R (R (R Z6794 u68 68) u88 88) u92 92),(R Z378 u40 40)⟩,⟨Z1202,(R Z4787 u86 86),(R Z7849 u116 116),Z1202⟩,⟨Z2371,(R Z5347 u86 86),Z2371,Z2371⟩,⟨Z3177,Z6080,Z3177,Z3177⟩⟩,⟨⟨Z562,(R Z4128 u86 86),(R Z6978 u92 92),Z562⟩,⟨(R u94 Z1529 94),Z4897,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2546 49),Z5461,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6220,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4307 u86 86),(R Z7193 u99 99),(R u79 Z743 79)⟩,⟨Z1993,Z5051,Z1993,Z1993⟩,⟨Z2806,(R (R Z5722 u38 38) u102 102),Z2806,Z2806⟩,⟨Z3500,(R Z6414 u99 99),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R Z6470 u92 92),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R Z4434 u38 38) u102 102),(R Z7255 u98 98),(R u15 Z764 15)⟩,⟨Z2095,(R Z5083 u86 86),Z2095,Z2095⟩,⟨Z2859,(R (R Z5794 u38 38) u102 102),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3758,Z6667,(R u65 Z237 65)⟩,⟨Z1064,Z4720,(R (R Z7561 u88 88) u116 116),Z1064⟩,⟨(R u108 Z2280 108),(R (R (R Z5249 u20 20) u38 38) u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3024 63),(R (R Z5976 u68 68) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3984 u20 20),(R Z6879 u68 68),(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),Z4812,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5371 u86 86),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3218 94),(R Z6122 u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4192 u20 20) u86 86),Z7047,(R u15 Z634 15)⟩,⟨Z1624,(R (R (R Z4928 u20 20) u38 38) u102 102),Z1624,Z1624⟩,⟨(R u113 Z2635 113),(R (R Z5589 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3341,(R Z6302 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z6539 u98 98),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4517 u38 38) u102 102),(R (R Z7399 u88 88) u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2130,Z5140,Z2130,Z2130⟩,⟨(R u49 Z2914 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3799,(R Z6708 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1095,Z4750,(R (R (R Z7649 u92 92) u98 98) u116 116),Z1095⟩,⟨Z2319,(R (R (R Z5283 u20 20) u38 38) u102 102),Z2319,Z2319⟩,⟨Z3073,(R (R Z6020 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R Z485 u26 26),Z4028,(R Z6903 u88 88),(R Z485 u26 26)⟩,⟨Z1367,Z4848,Z1367,Z1367⟩,⟨(R u49 Z2510 49),(R Z5399 u86 86),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z6159 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4252 u20 20),(R Z7091 u88 88),Z689⟩,⟨(R Z1736 u36 36),(R Z4949 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z5639,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3412,(R (R Z6354 u88 88) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R Z6571 u99 99),(R u1 Z92 1)⟩,⟨(R Z913 u86 86),(R (R Z4600 u38 38) u102 102),(R Z7486 u116 116),(R Z913 u86 86)⟩,⟨(R Z2158 u44 44),Z5173,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2956 113),Z5849,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R Z6747 u68 68),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z4771 u20 20),(R (R Z7766 u98 98) u116 116),(R Z1179 u88 88)⟩,⟨Z2349,(R Z5319 u86 86),Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z6050,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4072,Z6945,(R u15 Z519 15)⟩,⟨Z1464,Z4879,Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z5432,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z6188 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R Z4282 u86 86),(R Z7144 u99 99),Z719⟩,⟨(R Z1894 u38 38),(R (R Z5022 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2776 u38 38),Z5691,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3462,(R Z6388 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z194,Z3710,Z6608,Z194⟩,⟨Z966,Z4636,(R (R Z7511 u88 88) u92 92),Z966⟩,⟨(R Z2210 u44 44),(R Z5209 u20 20),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,Z5922,Z2992,Z2992⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3878,(R (R Z6800 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1248,(R Z4792 u86 86),Z1248,Z1248⟩,⟨Z2380,(R Z5351 u86 86),Z2380,Z2380⟩,⟨Z3188,(R Z6091 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z576,Z4144,(R Z6995 u98 98),Z576⟩,⟨(R u94 Z1536 94),Z4901,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2550 49),(R (R Z5477 u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z6226,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4311 u86 86),Z7201,(R u79 Z747 79)⟩,⟨(R u104 Z2006 104),(R Z5058 u20 20),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),Z5729,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3517,Z6434,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R (R Z6482 u92 92) u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4448,Z7288,(R u15 Z768 15)⟩,⟨Z2107,Z5089,Z2107,Z2107⟩,⟨Z2870,(R (R Z5799 u38 38) u102 102),Z2870,Z2870⟩⟩,⟨⟨Z249,Z3762,(R Z6691 u116 116),Z249⟩,⟨(R Z1072 u86 86),(R Z4734 u20 20),(R (R Z7565 u88 88) u116 116),(R Z1072 u86 86)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5260 u20 20),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3036 63),(R (R Z5990 u68 68) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z3990,Z6884,Z455⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4831,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3222 94),(R Z6132 u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4212 u20 20),(R Z7068 u88 88),(R u79 Z648 79)⟩,⟨Z1631,(R Z4935 u20 20),Z1631,Z1631⟩,⟨(R Z2669 u20 20),Z5602,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3355,(R Z6312 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z6548 u98 98),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4528,(R (R Z7408 u88 88) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2135,Z5145,Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z5817,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z3817,(R Z6714 u68 68),Z300⟩,⟨Z1132,Z4755,(R Z7677 u92 92),Z1132⟩,⟨Z2328,(R Z5295 u20 20),Z2328,Z2328⟩,⟨Z3084,(R Z6026 u68 68),Z3084,Z3084⟩⟩,⟨⟨Z496,Z4038,Z6913,Z496⟩,⟨(R Z1389 u92 92),Z4853,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2518 49),(R Z5404 u86 86),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6164,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4262 u86 86),Z7106,(R Z695 u30 30)⟩,⟨Z1785,Z4955,Z1785,Z1785⟩,⟨(R u113 Z2733 113),Z5648,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3420,(R (R Z6363 u88 88) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R Z6580 u99 99),(R u1 Z104 1)⟩,⟨Z937,(R (R Z4605 u38 38) u102 102),(R Z7495 u88 88),Z937⟩,⟨(R u108 Z2166 108),Z5190,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2966,Z5857,Z2966,Z2966⟩⟩,⟨⟨Z349,Z3858,(R Z6756 u68 68),Z349⟩,⟨Z1185,(R Z4776 u20 20),(R Z7792 u99 99),Z1185⟩,⟨Z2355,(R Z5325 u86 86),Z2355,Z2355⟩,⟨(R u127 Z3151 127),(R Z6062 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4088 u38 38) u102 102),(R Z6955 u88 88),(R u79 Z543 79)⟩,⟨(R Z1468 u30 30),Z4886,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2537 113),Z5442,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z6199 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4299 u86 86),Z7168,(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),(R (R Z5027 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,Z5700,Z2781,Z2781⟩,⟨Z3467,(R Z6395 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3721,(R Z6620 u116 116),(R u1 Z201 1)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4660,(R (R Z7527 u88 88) u98 98),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u108 Z2218 108),(R Z5214 u20 20),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3001 90),Z5946,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R (R Z6805 u68 68) u88 88),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),(R Z4797 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2387,(R Z5357 u86 86),Z2387,Z2387⟩,⟨Z3198,Z6098,Z3198,Z3198⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4156 u38 38) u102 102),(R Z7008 u99 99),(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z4905 u86 86),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2576 113),Z5484,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3317,Z6234,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4328,(R Z7211 u88 88),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2826 63),Z5737,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3533,(R Z6440 u116 116),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R (R Z6454 u92 92) u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4348,(R Z7224 u116 116),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5070 u20 20),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2841 127),Z5747,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,Z6628,(R u1 Z213 1)⟩,⟨Z1023,Z4692,(R (R (R Z7536 u88 88) u99 99) u116 116),Z1023⟩,⟨(R u108 Z2271 108),(R Z5236 u20 20),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u90 Z3007 90),(R Z5960 u68 68),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z424 1),Z3894,(R (R Z6827 u68 68) u92 92),(R u1 Z424 1)⟩,⟨(R u90 Z1268 90),(R (R Z4804 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2398 u102 102),(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3203 u30 30),Z6110,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z618,Z4176,Z7033,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4918,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z5498,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z6255 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z6490 u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z4468,(R (R Z7308 u88 88) u92 92),(R u79 Z789 79)⟩,⟨Z2115,Z5098,Z2115,Z2115⟩,⟨(R Z2883 u40 40),(R (R Z5805 u38 38) u102 102),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3769,Z6697,(R Z269 u38 38)⟩,⟨Z1080,Z4740,Z7629,Z1080⟩,⟨Z2300,(R Z5266 u20 20),Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R Z6000 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,Z4004,(R Z6892 u99 99),Z472⟩,⟨Z1343,Z4836,Z1343,Z1343⟩,⟨(R Z2477 u44 44),(R (R (R Z5389 u38 38) u86 86) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3235 63),Z6140,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4228 u20 20),Z7081,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4941 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z5607,Z2700,Z2700⟩,⟨Z3378,(R Z6338 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R (R Z6560 u98 98) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4552,(R Z7430 u92 92),(R (R Z885 u20 20) u26 26)⟩,⟨Z2144,(R (R Z5159 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z5835,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3828,(R Z6727 u68 68),(R u15 Z315 15)⟩,⟨Z1155,Z4762,(R (R Z7737 u98 98) u99 99),Z1155⟩,⟨Z2341,(R Z5310 u20 20),Z2341,Z2341⟩,⟨(R u108 Z3100 108),Z6034,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z502 90),Z4052,Z6931,(R u90 Z502 90)⟩,⟨Z1401,Z4858,Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z5412 u86 86),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6176,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4268 u86 86),(R Z7117 u92 92),(R u94 Z711 94)⟩,⟨Z1791,Z4991,Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z5660,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3439,(R Z6371 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z152,Z3688,(R (R Z6592 u99 99) u116 116),Z152⟩,⟨Z948,(R (R Z4616 u38 38) u102 102),(R (R (R Z7502 u88 88) u92 92) u98 98),Z948⟩,⟨(R u108 Z2175 108),(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2982,Z5870,Z2982,Z2982⟩⟩,⟨⟨Z365,Z3864,(R (R Z6779 u68 68) u88 88),Z365⟩,⟨Z1196,(R Z4783 u20 20),Z7839,Z1196⟩,⟨Z2367,(R Z5344 u86 86),Z2367,Z2367⟩,⟨(R u127 Z3163 127),(R Z6068 u99 99),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4122 u20 20),Z6970,(R u79 Z555 79)⟩,⟨(R u94 Z1482 94),Z4893,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2543 49),(R (R Z5455 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),Z6211,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4304 u86 86),(R Z7188 u88 88),(R u15 Z736 15)⟩,⟨Z1977,Z5047,Z1977,Z1977⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z5719 u38 38) u102 102),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3495,(R Z6410 u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R (R Z6460 u92 92) u99 99),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4368,(R Z7251 u98 98),(R u15 Z761 15)⟩,⟨Z2084,(R Z5075 u86 86),Z2084,Z2084⟩,⟨(R u127 Z2850 127),(R (R Z5789 u38 38) u102 102),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R Z6663 u116 116),(R u65 Z227 65)⟩,⟨Z1046,Z4708,(R Z7553 u88 88),Z1046⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5245 u20 20),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3012,(R Z5966 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),Z3976,(R (R Z6855 u68 68) u99 99),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4809,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5368 u86 86),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,(R Z6116 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4189 u20 20) u86 86),Z7038,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4924 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z5506,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3327,Z6290,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z6536 u98 98) u99 99),Z35⟩,⟨(R u79 Z793 79),Z4500,(R Z7341 u92 92),(R u79 Z793 79)⟩,⟨Z2122,Z5124,Z2122,Z2122⟩,⟨(R u104 Z2899 104),(R (R Z5810 u38 38) u102 102),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z284,Z3794,(R Z6703 u116 116),Z284⟩,⟨Z1088,Z4747,(R (R (R Z7643 u92 92) u98 98) u99 99),Z1088⟩,⟨Z2313,(R (R (R Z5280 u20 20) u38 38) u102 102),Z2313,Z2313⟩,⟨(R u127 Z3063 127),(R Z6016 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4016 u38 38) u102 102),Z6899,(R Z482 u26 26)⟩,⟨Z1357,Z4845,Z1357,Z1357⟩,⟨(R u108 Z2492 108),(R Z5396 u86 86),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3242 63),Z6155,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z680,(R Z4236 u20 20),(R (R Z7086 u88 88) u99 99),Z680⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4946 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z5622 u38 38) u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3395,Z6348,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R Z6566 u98 98),(R u1 Z89 1)⟩,⟨(R Z889 u26 26),(R (R Z4594 u38 38) u102 102),(R Z7451 u98 98),(R Z889 u26 26)⟩,⟨Z2154,(R (R Z5163 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u113 Z2952 113),Z5844,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R (R Z6738 u68 68) u98 98),(R u79 Z328 79)⟩,⟨Z1174,Z4767,(R (R Z7763 u98 98) u116 116),Z1174⟩,⟨Z2345,(R Z5315 u86 86),Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z6046 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4059 u86 86),(R Z6937 u99 99),(R u15 Z513 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4873 u38 38) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),(R Z5416 u86 86),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z6182,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z7135 u98 98),Z715⟩,⟨Z1891,Z5008,Z1891,Z1891⟩,⟨Z2768,(R (R Z5676 u38 38) u102 102),Z2768,Z2768⟩,⟨Z3456,(R Z6380 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3703,(R Z6598 u99 99),(R (R Z165 u20 20) u36 36)⟩,⟨Z952,Z4624,(R (R Z7508 u88 88) u92 92),Z952⟩,⟨Z2189,(R (R Z5205 u20 20) u86 86),Z2189,Z2189⟩,⟨(R Z2989 u26 26),(R Z5914 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z379 u40 40),Z3874,(R (R (R Z6796 u68 68) u88 88) u98 98),(R Z379 u40 40)⟩,⟨(R Z1203 u20 20),(R Z4788 u86 86),(R Z7850 u116 116),(R Z1203 u20 20)⟩,⟨Z2375,(R Z5348 u86 86),Z2375,Z2375⟩,⟨Z3182,Z6087,Z3182,Z3182⟩⟩,⟨⟨Z565,Z4130,(R (R Z6979 u92 92) u116 116),Z565⟩,⟨(R u94 Z1530 94),Z4898,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2547 49),Z5462,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R Z6222 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4308 u86 86),Z7198,(R u79 Z744 79)⟩,⟨(R Z1998 u40 40),Z5053,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z5723 u38 38) u102 102),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3503,(R Z6416 u99 99),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z6472 u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z4436 u38 38) u102 102),(R Z7256 u98 98),(R u15 Z765 15)⟩,⟨Z2096,(R Z5084 u86 86),Z2096,Z2096⟩,⟨Z2860,(R (R Z5796 u38 38) u102 102),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3759,Z6668,(R u65 Z238 65)⟩,⟨Z1065,Z4724,(R Z7562 u88 88),Z1065⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5251 u20 20),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3025 63),(R Z5980 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3986 u86 86),(R Z6880 u68 68),(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),Z4826,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5372 u86 86),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),(R Z6124 u92 92),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4196 u20 20),Z7049,(R u79 Z645 79)⟩,⟨(R Z1627 u30 30),(R Z4929 u20 20),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2652,Z5595,Z2652,Z2652⟩,⟨Z3351,(R Z6304 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z6540 u98 98),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4518 u38 38) u102 102),(R (R Z7401 u88 88) u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2131,Z5142,Z2131,Z2131⟩,⟨(R u49 Z2917 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3800,Z6710,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1101 u30 30),(R Z4751 u20 20),(R (R Z7650 u92 92) u98 98),(R Z1101 u30 30)⟩,⟨Z2321,(R (R (R Z5284 u20 20) u38 38) u102 102),Z2321,Z2321⟩,⟨Z3075,(R Z6022 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z486,Z4032,(R Z6905 u92 92),Z486⟩,⟨Z1382,(R (R Z4850 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z5400 u86 86),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R Z6160 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4254 u86 86),(R (R Z7092 u88 88) u116 116),(R Z692 u30 30)⟩,⟨(R Z1737 u38 38),(R Z4950 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),Z5640,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3413,(R (R Z6356 u88 88) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R Z6572 u99 99),(R u1 Z100 1)⟩,⟨Z917,(R (R Z4601 u38 38) u102 102),(R (R Z7489 u88 88) u92 92),Z917⟩,⟨(R Z2159 u44 44),Z5175,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2958 113),Z5850,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R (R Z6750 u68 68) u88 88),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R Z4772 u20 20),(R (R Z7767 u98 98) u116 116),(R Z1180 u88 88)⟩,⟨Z2351,(R Z5320 u86 86),Z2351,Z2351⟩,⟨(R u63 Z3137 63),(R Z6054 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4080,(R (R Z6947 u88 88) u92 92),(R u15 Z525 15)⟩,⟨Z1465,Z4882,Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z5436,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6194 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4284 u86 86),Z7159,(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),(R (R Z5024 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2777 u38 38),Z5695,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3463,(R (R Z6390 u88 88) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3716,Z6615,(R u1 Z195 1)⟩,⟨Z967,Z4640,(R (R (R Z7522 u88 88) u98 98) u99 99),Z967⟩,⟨(R Z2211 u44 44),(R Z5210 u20 20),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z2995 90),Z5930,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z406,Z3879,(R (R Z6802 u68 68) u88 88),Z406⟩,⟨Z1251,(R Z4793 u86 86),Z1251,Z1251⟩,⟨Z2381,(R Z5352 u86 86),Z2381,Z2381⟩,⟨Z3189,(R Z6092 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z579,Z4145,(R Z6997 u98 98),Z579⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4902,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2551 49),(R (R Z5478 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z6228,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4312 u86 86),(R (R Z7203 u88 88) u92 92),(R u79 Z748 79)⟩,⟨(R u104 Z2007 104),(R Z5060 u20 20),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2820 63),Z5731,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3522,Z6435,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R (R Z6484 u92 92) u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),Z4452,(R Z7290 u116 116),(R u79 Z785 79)⟩,⟨Z2108,Z5091,Z2108,Z2108⟩,⟨Z2872,(R (R Z5800 u38 38) u102 102),Z2872,Z2872⟩⟩,⟨⟨Z258,Z3763,(R Z6692 u116 116),Z258⟩,⟨(R Z1074 u86 86),(R Z4735 u86 86),(R Z7566 u88 88),(R Z1074 u86 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5261 u20 20),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3037 63),(R (R Z5991 u68 68) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z3992,Z6886,Z459⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4832,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2454,(R (R (R Z5385 u38 38) u86 86) u102 102),Z2454,Z2454⟩,⟨(R u94 Z3223 94),(R Z6134 u99 99),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7070 u92 92),(R u79 Z656 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z4936 u20 20),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5603,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3357,(R Z6314 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z6555 u98 98),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4540,(R Z7409 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2136,Z5146,Z2136,Z2136⟩,⟨(R u49 Z2927 49),Z5819,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3820,(R Z6716 u68 68),(R u15 Z302 15)⟩,⟨Z1141,Z4756,(R Z7683 u92 92),Z1141⟩,⟨Z2330,(R Z5296 u20 20),Z2330,Z2330⟩,⟨Z3086,(R Z6028 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z497 90),Z4040,(R Z6914 u116 116),(R u90 Z497 90)⟩,⟨(R Z1390 u92 92),Z4854,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2520 49),(R Z5406 u86 86),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3253 127),Z6166,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4263 u86 86),(R (R Z7108 u92 92) u98 98),(R Z696 u30 30)⟩,⟨(R Z1786 u36 36),(R (R Z4957 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z5650,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3432,(R (R Z6364 u88 88) u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z6587 u99 99),(R u65 Z126 65)⟩,⟨(R Z938 u20 20),(R (R Z4608 u38 38) u102 102),(R Z7497 u88 88),(R Z938 u20 20)⟩,⟨Z2168,(R (R Z5193 u20 20) u86 86),Z2168,Z2168⟩,⟨Z2968,Z5863,Z2968,Z2968⟩⟩,⟨⟨Z353,Z3859,(R Z6758 u68 68),Z353⟩,⟨Z1186,(R Z4777 u20 20),(R Z7793 u99 99),Z1186⟩,⟨Z2358,(R Z5326 u86 86),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6063 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4104,(R (R Z6956 u88 88) u116 116),(R u79 Z544 79)⟩,⟨(R Z1470 u30 30),Z4887,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2538 113),Z5443,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z6200 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4300 u86 86),Z7169,(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R (R Z5028 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,Z5702,Z2790,Z2790⟩,⟨Z3488,(R Z6396 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3722,Z6622,(R u1 Z206 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4664,(R (R (R Z7528 u88 88) u98 98) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2219 108),(R Z5218 u20 20),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3002,(R Z5954 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R Z6812 u68 68),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),(R Z4798 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2393,(R Z5359 u86 86),Z2393,Z2393⟩,⟨(R Z3199 u30 30),Z6100,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z590 u44 44),Z4160,Z7015,(R Z590 u44 44)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z4910,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z5489,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3318,(R Z6238 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4334 u38 38) u102 102),(R (R Z7212 u88 88) u116 116),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5065 u20 20),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2829,Z5740,Z2829,Z2829⟩,⟨Z3536,Z6442,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34533 ok34533)
