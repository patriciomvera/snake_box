import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 9003074085033454960744) (lf 57349)) (node (lf 221207) (lf 8855274908481676066840) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 8265069186607118663734) (lf 1728707) (lf 1728707)) (node (lf 131957033566408) (lf 7748515291257270468616) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 84122371432581) (lf 3473755) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 7084387479601361141788) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628045) (lf 122604942229516) (lf 7315628045) (lf 7315628045)) (node (lf 17248952557) (lf 1098955282677465100) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 109955994943523) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579221) (lf 900825483422728232) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 105015708975160) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 8560280123490093989908) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 9298023783451228373008) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 1008916274136809516) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564941984) (lf 1062972122370768988) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 8707746009480191049784) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 8043744270026546003992) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 9298239979323086733370) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 128654538793098) (lf 9298059818845317169180) (lf 128654538793098) (lf 128654538793098)) (node (lf 16174932169) (lf 860278798225293332) (lf 16174932169) (lf 16174932169)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 6862873421732043227152) (lf 12013707411) (lf 12013707411)) (node (lf 12416622741) (lf 1135020364117164072) (lf 12416622741) (lf 12416622741)) (node (lf 138003542139083) (lf 107764957872188) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 9002893904764476096550) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 720660063086346376) (lf 8855139800492854706200) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004372998013082) (lf 9297969756748374245422) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 76974940848136) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1044946171204288572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 10805813401) (lf 963856087935942684) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857281671176) (lf 8265123239698251857992) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 138554573168874) (lf 8707529812508821061644) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720901) (lf 3277173) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452175) (lf 117653515894824) (lf 11745452175) (lf 11745452175)) (node (lf 63228026183699) (lf 1004423673115541524) (lf 63228026183699) (lf 63228026183699)) (node (lf 974935) (lf 93468420816916) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 783705503087001616) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 1135002771930857516) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 945863686705791044) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 8560181056392919564330) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 810731499300421656) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 8855256909476329340980) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 7231871349203642138632) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 8560199085085080240196) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541129293831) (lf 3440975) (lf 22541129293831) (lf 22541129293831)) (node (lf 1867956) (lf 1134992876326191132) (lf 1867956) (lf 1867956)) (node (lf 129207314800843) (lf 105012487749640) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 97865930522636) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3473789) (lf 9731956871) (lf 9731956871)) (node (lf 32439150206995) (lf 900818886352863272) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482309) (lf 1004403883382341674) (lf 16443482309) (lf 16443482309)) (node (lf 1693418338862825528) (lf 1062930883168141332) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677910035) (lf 927820693310373904) (lf 1677910035) (lf 1677910035)) (node (lf 3825655833) (lf 1135007169977434156) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 14093639762) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 111062620389426) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 8855220865286147522584) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 9298059832039456702516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274569) (lf 9002812823478508863496) (lf 7047274569) (lf 7047274569)) (node (lf 3309863) (lf 9003056051943247773766) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 548869) (lf 548869)) (node (lf 778255) (lf 8265006119719660945432) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 8855419040162426601526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 8707745983091911983112) (lf 7315742795) (lf 7315742795))) (node (node (lf 900799099506311300) (lf 3375457) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333122668064743462) (lf 8855274910680699322396) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1495254456089477132) (lf 945860934504169484) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 2105585) (lf 8117450174931155845132) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 131948912074796) (lf 1187981) (lf 1187981)) (node (lf 64324987412501) (lf 1008911876090232872) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 891817741928415288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 7231889380094826070054) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598996) (lf 8265042144118633463824) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 1008919572671741996) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1099008064269221996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 127555697705016) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 9298140881439586730008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 8265042170506912530496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 9003001974662858768392) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624369291) (lf 3309933) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723179) (lf 8855401011470265925660) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174932113) (lf 1004403881905946644) (lf 16174932113) (lf 16174932113)) (node (lf 2007157) (lf 8707854071681992327180) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 8043465042451602014224) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 122609640030268) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 801734196187250730) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828750302635262088) (lf 810731499300388888) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738222026781) (lf 8264979110216524578862) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 9002641686692668473352) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 16375513148) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 10805780625) (lf 1134992876326158364) (lf 10805780625) (lf 10805780625)) (node (lf 15638012101) (lf 9298239987019668127816) (lf 15638012101) (lf 15638012101)) (node (lf 7584211051) (lf 6789149493632830849036) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771571798154) (lf 3375481) (lf 85771571798154) (lf 85771571798154)) (node (lf 8781505959233624260750) (lf 138546786959400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668770955282) (lf 860280998456541222) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 7231925398996240449556) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 864770297587630096) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 900818886352863276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1062957277017636932) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 134151828045866) (lf 974959) (lf 974959))) (node (node (lf 33537319477269) (lf 927825091356885016) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 7231889363602151653384) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 127556503011396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293829) (lf 3162451) (lf 22541129293829) (lf 22541129293829)) (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 1004410478170505224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 7231952416195958210572) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 1080962874132037672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259268) (lf 12819185706) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389615731) (lf 8117450179329202356244) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 1134986279256424464) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 1008908577555300396) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 1099000918718709842) (lf 1843423) (lf 1843423)) (node (lf 1056893) (lf 127555295051826) (lf 1056893) (lf 1056893))) (node (node (lf 121506840682637) (lf 7379508360984463310872) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 9298122882434240004148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161865) (lf 8560117987306438590472) (lf 7584161865) (lf 7584161865)) (node (lf 3162411) (lf 134153975529546) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 1319055) (lf 7896107267041817853976) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 7600923351756606799930) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 9002902895471056437256) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 8265006121918684200988) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 14966423564) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 108861046964236) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 1080973869248479267) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966136882) (lf 963880277192015912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398278219) (lf 1004418177973239864) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 8707664934791293583398) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 84122774184073) (lf 8265123208911926280208) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 1080981565829988396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 6272523563778688778248) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 909834881834975292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 4362346525) (lf 85764860084252) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194605) (lf 6124985642184786214924) (lf 7584194605) (lf 7584194605))) (node (node (lf 15944059559947) (lf 3408241) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856059404) (lf 9298239962830412316700) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16175079569) (lf 882810540257738772) (lf 16175079569) (lf 16175079569)) (node (lf 13724936101522781798452) (lf 6272640663966070390804) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944596496403) (lf 702640709391581200) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 1135030259721961512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 122610311200828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 11408998442) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 900803493189976088) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 8265042160611307880494) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 666607515668217864) (lf 16443613413) (lf 16443613413)) (node (lf 3522835) (lf 1099005860212703292) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 13355786375) (lf 13355786375)) (node (lf 15100813457) (lf 837755296490553372) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 8707610877302113878028) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973579) (lf 3473785) (lf 1140973579) (lf 1140973579)) (node (lf 16174817425) (lf 900815587817930792) (lf 16174817425) (lf 16174817425)) (node (lf 16309248211) (lf 882810541465698342) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 828743699323617300) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 1008885487810969616) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 1080962874132037676) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 13288333382) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 882803388063383602) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 1080947480969183256) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 8043645206227906461748) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 8117333079141820743688) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 8707854102468317904964) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 8264952078723155656732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 14966390792) (lf 7315480645) (lf 7315480645)) (node (lf 1657395039200723052) (lf 8560117989505461846028) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 133602945179827) (lf 900819985864507432) (lf 133602945179827) (lf 133602945179827)) (node (lf 1098999269451923604) (lf 1004403883919212594) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8255332443) (lf 8560181044298291658772) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429659287) (lf 8043591143241168617488) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 927847081589604396) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 15571083368) (lf 1843297) (lf 1843297)) (node (lf 1056881) (lf 882806686598266936) (lf 1056881) (lf 1056881))) (node (node (lf 990879889489084564) (lf 7084369463003828371480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 8855446060660679245876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807456308923179341512744) (lf 909801896486076424) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 9003074068540780544074) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 1269903) (lf 9298059816646293913624) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 8265042167208377647162) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 9002920909869565952008) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3195235) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532267569981440010) (lf 7896107269240841109532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1062926485121916940) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 8560199054298754662412) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 684626311150501904) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025331) (lf 1135017065582231592) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 1062954527768805432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 11140562982) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715631349909) (lf 6715317487938654404632) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260044443) (lf 1135026961187029036) (lf 138001260044443) (lf 138001260044443)) (node (lf 1089999768121016514) (lf 7231754255613330292744) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3318163) (lf 1062957271447273532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 6509830169) (lf 837755296490520604) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 8265069196502723313736) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 7231790286609372577804) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946296333) (lf 3506545) (lf 1946296333) (lf 1946296333)) (node (lf 11142328850567594852390) (lf 102258474057768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131956429406352) (lf 12819005460) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104664461493) (lf 6567806583544469602324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836931263069331474) (lf 7379400270195359711248) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669491) (lf 900815587817930796) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 129757338239036) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054703836) (lf 7453367404769078444074) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550643867) (lf 1008889885857480728) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977645) (lf 8855446057362144362542) (lf 35738221977645) (lf 35738221977645)) (node (lf 2007269) (lf 8117233999950018412552) (lf 2007269) (lf 2007269)) (node (lf 3293461) (lf 8707755023276515573828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 352291) (lf 963856087935975452) (lf 352291) (lf 352291)) (node (lf 7181262859) (lf 1826879) (lf 7181262859) (lf 7181262859)) (node (lf 16175194343) (lf 8560054939110678544396) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3219847) (lf 5301723147) (lf 5301723147)) (node (lf 131954281660560) (lf 1135002771930857512) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482323) (lf 1062954526560845862) (lf 16443482323) (lf 16443482323)) (node (lf 7852597305) (lf 909808493555843092) (lf 7852597305) (lf 7852597305))) (node (node (lf 10537312389) (lf 810727101253910544) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 900819985864507436) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 990902975072010314) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 1062947375842558002) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 7379481339386699038744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 7600959377255090946100) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 801715504489578504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 127556637229126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126456052433063) (lf 7084369465202851627036) (lf 126456052433063) (lf 126456052433063)) (node (lf 7315480589) (lf 1004384090159480844) (lf 7315480589) (lf 7315480589)) (node (lf 16175194349) (lf 9395732492) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 900803493189935128) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1089971177462849682) (lf 900822184887795752) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12618104422856248672278) (lf 909824987639660594) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 8560235087493820203028) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 7084369458605781860368) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974297) (lf 1135012667535654956) (lf 101717107974297) (lf 101717107974297)) (node (lf 12987084341976450695200) (lf 15839518828) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 1062950674377441336) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 8264961083723387158552) (lf 270363) (lf 270363)) (node (lf 680003) (lf 8855274924974350483510) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 1044909887320457224) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408175) (lf 134155988795496) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 90117) (lf 90117)) (node (lf 221199) (lf 9297996766251510611992) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 8855364996966898057270) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 3490139) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999399) (lf 7379535384781250838556) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495245658788495372) (lf 882810539720867852) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1974509) (lf 7305793435686459179020) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 109955995164712) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864371) (lf 927847081589604392) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 122607895019576) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250203) (lf 8707908119275567382548) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143619751945) (lf 7600959357463881646096) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717040857240) (lf 1080973869248479276) (lf 101717040857240) (lf 101717040857240)) (node (lf 843877) (lf 1099000919389798492) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 108863999754296) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 9298122867041077215256) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 7600959383852160712768) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 128655344099466) (lf 8265069172313467502620) (lf 128655344099466) (lf 128655344099466)) (node (lf 13893181585) (lf 860280997248581652) (lf 13893181585) (lf 13893181585)) (node (lf 16846315731) (lf 129751768203276) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 7084234350616960499728) (lf 14161191059) (lf 14161191059)) (node (lf 16443187381) (lf 1008923970718318632) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 122608700391484) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 127554489745446) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 828750302635278484) (lf 9297861658262689251352) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227823600260169882) (lf 8264961095818015064110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 8117197971152999383048) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1062960569982206012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 10805813393) (lf 981870486713860124) (lf 10805813393) (lf 10805813393)) (node (lf 13490512069) (lf 8855419050058031251528) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 9002677717688710758412) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 3309941) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 119852807585832) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668972421186) (lf 1062972117538930708) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 974903) (lf 8117333085738890510356) (lf 974903) (lf 974903))) (node (node (lf 99516071190675) (lf 810727101253877776) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 819754091852234796) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 13154115652) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 8707755008982864412714) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 819738698689380376) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 91268592222216) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 8707773037675025088580) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133315338247) (lf 3457359) (lf 40133315338247) (lf 40133315338247)) (node (lf 1867908) (lf 7379481341585722294300) (lf 1867908) (lf 1867908)) (node (lf 129206509461643) (lf 74773166522376) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 8560090967907697573900) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3506557) (lf 11745239183) (lf 11745239183)) (node (lf 63225878454323) (lf 927840484519739432) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832672917) (lf 122606955495466) (lf 14832672917) (lf 14832672917)) (node (lf 1693423836555182136) (lf 7305793440084505690132) (lf 1693423836555182136) (lf 1693423836555182136))) (node (node (lf 3691192343) (lf 981863889644126224) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542185) (lf 864793387331960876) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 14966997074) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 8707773027779420438578) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 9297942723055982067736) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 8043708256622689763380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274537) (lf 828737102253850632) (lf 7047274537) (lf 7047274537)) (node (lf 3424553) (lf 120959835799626) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 86441664369572614215221262) (lf 8855301930079440338968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 9002893888271801679880) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803497552822404) (lf 3408225) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 9297996768450533867548) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 9395757068) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8560172032700990390284) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 138546787147820) (lf 10805715081) (lf 10805715081)) (node (lf 33538930286613) (lf 1080969471201902632) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951382) (lf 909832140437930040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 8707628905994274553894) (lf 2072701) (lf 2072701))) (node (node (lf 10330428896601853558792) (lf 8855337954478412857360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 1080977167783411756) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1099008066416705644) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 129754720993336) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 1318945) (lf 8855446045267516456984) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8855337980866691924032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 8707908112678497615880) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624500363) (lf 3211631) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 8265123215508996046876) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079625) (lf 81368088805396) (lf 16175079625) (lf 16175079625)) (node (lf 8389566579) (lf 8707908114877520871436) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161240211) (lf 8264825971336519286800) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1080983764853276712) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1564732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 8707664936990316838954) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 819738698689347608) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 8855274920576303972398) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 6124985639985762959368) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 1062970465587003452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 12953329817) (lf 783712100156801052) (lf 12953329817) (lf 12953329817)) (node (lf 13490495625) (lf 8265123242996786741326) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 747674507984289804) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771370446980) (lf 3408249) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953444497) (lf 810743593928343592) (lf 12953444497) (lf 12953444497)) (node (lf 14698602707) (lf 860285396503117862) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 7453286327881157722132) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 900799095143464976) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 927840484519739436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 1062972120760156228) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 8707854088174666743850) (lf 909407) (lf 909407))) (node (node (lf 33537050976269) (lf 963853888912719896) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 7379562419573154644020) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 7305676339897124077576) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 129755526299716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338245) (lf 3195219) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724216359) (lf 7379508363183486566428) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 891787499385962504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 7305739392490930634764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 1135006070465789992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960373522580) (lf 11409285162) (lf 120960373522580) (lf 120960373522580)) (node (lf 8389615723) (lf 8560172037099036901396) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893331) (lf 7084360451406527102992) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 1080966172666970156) (lf 3825639465) (lf 3825639465)) (node (lf 1827035) (lf 14764728412) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 129754318340146) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 8264952076524132401176) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 8265123228703135580212) (lf 12953526433) (lf 12953526433)) (node (lf 7584161833) (lf 8707691939896383438856) (lf 7584161833) (lf 7584161833)) (node (lf 3195179) (lf 8560280153176907939914) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 1564833) (lf 8043681219631762702360) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 8265006138411358617658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 111059801817096) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 58827831894059) (lf 8855301932278463594524) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 990868890211549196) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 8560181039900245147660) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1080973869248479299) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950966136852) (lf 981894675969933352) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 104576584825608357357961290) (lf 12819300408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 828753594928267302) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715094462613) (lf 702645107438092312) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 1135024762163740716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 6567671468958578475016) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 13153894460) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 6509830173) (lf 783712100156768284) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 6272559594774731063308) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946263563) (lf 3441009) (lf 1946263563) (lf 1946263563)) (node (lf 1351139265865949196) (lf 95660598984744) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 131956429406408) (lf 1004410478975811604) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980549875) (lf 6567788569145960087572) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496389) (lf 702640709660016656) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 1135039055815114792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 127556167467068) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975724) (lf 1044928579018129450) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107389979) (lf 927825091356852248) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 8855337970971087274030) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 7231790284410349322248) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 1099008059235991612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 15101075617) (lf 864776894657429532) (lf 15101075617) (lf 15101075617)) (node (lf 6107553867) (lf 8855446081551400173658) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 6567806579146423091212) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3506553) (lf 1140973575) (lf 1140973575)) (node (lf 12886327440) (lf 927837185984806952) (lf 12886327440) (lf 12886327440)) (node (lf 14698569875) (lf 11140849702) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 101165002326036) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876933) (lf 1080943082922639376) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813353) (lf 1135006070465789996) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 14966898758) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 11945869362) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 1134990677302935576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 8265006135112823734324) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 8707908145663846449220) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360903) (lf 8855247889082935050268) (lf 100617059360903) (lf 100617059360903)) (node (lf 5033730061) (lf 1044909887320743944) (lf 5033730061) (lf 5033730061)) (node (lf 1657395039200723048) (lf 8707691942095406694412) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 702645107102547992) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213615283) (lf 1008906378532012072) (lf 133603213615283) (lf 133603213615283)) (node (lf 134155184144532) (lf 122607492366386) (lf 134155184144532) (lf 134155184144532)) (node (lf 8255332411) (lf 8560199058696801173524) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 8264952072126085890064) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 963875879145439276) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922204) (lf 15838576703) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056865) (lf 891813885987225656) (lf 1056865) (lf 1056865))) (node (node (lf 990879889489084556) (lf 7379517368183718068248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 945830694041911304) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457325) (lf 129756465823826) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 1564827) (lf 8265069170114444247064) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 8855337977568157040698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 8707809033486695284744) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 8043681221830785957916) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893165199) (lf 1062972117002059788) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 8707773006888699510796) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 6420151563962208682000) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170901) (lf 981897974504865832) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439179) (lf 1062972119954849848) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 1062940778772791334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101715094446217) (lf 7084252369413516525592) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 1080987063388209196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 13288128572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3293509) (lf 1220741) (lf 1220741)) (node (lf 4362346513) (lf 864776894657396764) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 8855365006862502707272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399416036) (lf 7453151215494289850380) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3020038157) (lf 3539313) (lf 3020038157) (lf 3020038157)) (node (lf 11142328850567594852366) (lf 105557411594280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429357200) (lf 9932890132) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980549813) (lf 765693304540315668) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 8264843985735028801552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 927837185984806956) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 134155384815676) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204256988) (lf 107763548586026) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698127515) (lf 1080947480969150488) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 9298167915131978907694) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 8559955857719852957704) (lf 1876165) (lf 1876165)) (node (lf 3326229) (lf 9002902928456405270596) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 981870486713892892) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 666607518017028104) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 9002776796880513089548) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 3375485) (lf 5301723143) (lf 5301723143)) (node (lf 16107700368) (lf 819754091852234792) (lf 16107700368) (lf 16107700368)) (node (lf 14832787605) (lf 1098983323579875366) (lf 14832787605) (lf 14832787605)) (node (lf 1693423836555280488) (lf 9932603412) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 12147990677) (lf 837748699420786704) (lf 12147990677) (lf 12147990677)) (node (lf 4362543159) (lf 927841584031383596) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 1062960569982378058) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 107764085456946) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 7600842268271616311320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 8043681235024925491252) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 7231925392399170682888) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 129755660517446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 126455515504774) (lf 7379517370382741323804) (lf 126455515504774) (lf 126455515504774)) (node (lf 7315628101) (lf 860278797688422412) (lf 7315628101) (lf 7315628101)) (node (lf 16175194345) (lf 990868890009960460) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 963853888912646168) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1089973376486105234) (lf 1008908577555300392) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12618104422856248573974) (lf 12819251250) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 7379535378184181071888) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719513) (lf 927851479636181036) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585337444088922144) (lf 16375513183) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 7453367412465659838520) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 8855256894083166552088) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461640) (lf 1062924286098374664) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440943) (lf 134156257230956) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 155653) (lf 155653)) (node (lf 188431) (lf 7379562404179991855128) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 8855401025763917086774) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 8117450172732132589576) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 3539291) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112241161) (lf 7600896313666168111132) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254454881517580) (lf 882782499154460684) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17248952553) (lf 7453367388276404027404) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 123151745310760) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 963875879145439272) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 882810542673657912) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 9003074038853966594068) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 7896107262643771342864) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897432) (lf 1135017065582231596) (lf 105565532897432) (lf 105565532897432)) (node (lf 942181) (lf 1062977068226936936) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 111063023042616) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 1564815) (lf 8265123213309972791320) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 7896107289032050409536) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194667) (lf 134149546344456) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422538) (lf 8855364982673246896156) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16175079631) (lf 1004400583371014164) (lf 16175079631) (lf 16175079631)) (node (lf 16846315699) (lf 134149814779916) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 7379382255796850196496) (lf 12013723795) (lf 12013723795)) (node (lf 16443154581) (lf 1080981565829988392) (lf 16443154581) (lf 16443154581)) (node (lf 138003542139035) (lf 111057050353724) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792886373586534460) (lf 129753513033766) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 828746454143238280) (lf 83565836828696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026805) (lf 8855256906177794457646) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 8559919828922833928200) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 15570108476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 4764803079) (lf 4764803079)) (node (lf 12953329821) (lf 1008892084880736284) (lf 12953329821) (lf 12953329821)) (node (lf 15638012103) (lf 8855446071655795523656) (lf 15638012103) (lf 15638012103)) (node (lf 138554573168868) (lf 6272640659568023879692) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3342709) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745419407) (lf 123151745122344) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 1098983322371915796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896983) (lf 8560054943508725055508) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876947) (lf 819734300642836496) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 837768490630152236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 14966882372) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 127554758180906) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 864774695634173976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 7379535397975390371892) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 9002920942854914785348) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209159) (lf 3490127) (lf 40133852209159) (lf 40133852209159)) (node (lf 15302295684) (lf 8855220867485170778140) (lf 15302295684) (lf 15302295684)) (node (lf 1053962173398212802) (lf 122604673794056) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 8707664920497642422284) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3539325) (lf 13892722831) (lf 13892722831)) (node (lf 32439284424723) (lf 981883680853491752) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443482261) (lf 882810541734133802) (lf 16443482261) (lf 16443482261)) (node (lf 1693423836420964408) (lf 7453367392674450538516) (lf 1693423836420964408) (lf 1693423836420964408))) (node (node (lf 5838675991) (lf 1008885487811002384) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 900822184887795756) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 1044950575089516626) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 115460666966066) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 6715425574329711493144) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 8855364995867386429492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161893) (lf 7231952413996934955016) (lf 7584161893) (lf 7584161893)) (node (lf 3457321) (lf 127556905664586) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 9298023787849274884120) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 9298239977124063477814) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 108860778528776) (lf 7181262891) (lf 7181262891))) (node (node (lf 900803498022609030) (lf 3440993) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1333122668064743432) (lf 7379562406379015110684) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12322848423038629232654) (lf 12818939916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 8707745985290935238668) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187977) (lf 900825483422728227) (lf 1187977) (lf 1187977)) (node (lf 64325255864341) (lf 1135012667535654952) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 1004413779926663224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 801731997163995174) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598984) (lf 9298059812248247402512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064422427) (lf 1135020364117164076) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8707908139066776682552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 2214830105) (lf 9298167903037351002136) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 9298059838636526469184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 9003056017858387312648) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 9298140883638609985564) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101141137) (lf 105013293056020) (lf 15101141137) (lf 15101141137)) (node (lf 8389566565) (lf 9003056020057410568204) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161436819) (lf 8855121781696298680336) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 1135026961187029032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 778300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 101166478721066) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 837753097467265048) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 9298023799943902789678) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 6272559592575707807752) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 1098999263142838332) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 15100813465) (lf 810733698323677212) (lf 15100813465) (lf 15100813465)) (node (lf 15638012041) (lf 8855446074954330406990) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 3424633) (lf 85771571798148) (lf 85771571798148)) (node (lf 16174817455) (lf 837765192095219752) (lf 16174817455) (lf 16174817455)) (node (lf 16309215443) (lf 860288695038050342) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 97866467393556) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339658901) (lf 927820693310341136) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 981883680853491756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1098986074036666436) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 8707908131370195288106) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 981868287690637336) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 7600923348458071916596) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257831) (lf 7453250292487068925960) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 134153572876356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666164741) (lf 3277139) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540203047) (lf 7600869292068403839004) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 945830694914506760) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 7453313345080875483148) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3473791) (lf 13892968591) (lf 13892968591)) (node (lf 102816619602099) (lf 837769590141796392) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259220) (lf 1044940128319766570) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615707) (lf 8707745989688981749780) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 7379508356586416799760) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 1135009369000722476) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 14967079004) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 134152364916786) (lf 8658067553) (lf 8658067553))) (node (node (lf 720662262378037388) (lf 8855247886883911794712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17248559289) (lf 8855419039062914973748) (lf 17248559289) (lf 17248559289)) (node (lf 62129453998121) (lf 882780298319200264) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 8707854105766852788298) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 1826977) (lf 8265042148516679974936) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 8855301948771138011194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 8560199052099731406856) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 9298023790048298139676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1044940126306500620) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395719213236274) (lf 111060070252556) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570207763) (lf 5756068777307456864272) (lf 5570207763) (lf 5570207763)) (node (lf 12416622771) (lf 1008916274136809512) (lf 12416622771) (lf 12416622771)) (node (lf 104575551798932480008470554) (lf 14966784056) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 101166210285606) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094462601) (lf 702645107706527768) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 1008926169741606956) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 990899676335603772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 2214797329) (lf 810733698323644444) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 7896134315027861192776) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 6567707499954620760076) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 24740152582149) (lf 3457393) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 98959536521256) (lf 1433647) (lf 1433647)) (node (lf 123159128375440) (lf 909808494965243924) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104664576181) (lf 747678906030800916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 6641530507245635469328) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 819750793317302316) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 129749620351036) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606975708) (lf 1098971775351881770) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 963853888912687128) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 8265069182209072152622) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941733) (lf 7305577260705321746440) (lf 1941733) (lf 1941733)) (node (lf 3195157) (lf 108864805060676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 900805692213264412) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5302214667) (lf 9298239996915272777818) (lf 5302214667) (lf 5302214667)) (node (lf 110620845065368920025317422) (lf 7231889365801174908940) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3154255887) (lf 3539321) (lf 3154255887) (lf 3154255887)) (node (lf 16107700398) (lf 1008901980485435432) (lf 16107700398) (lf 16107700398)) (node (lf 8929206034056095482002) (lf 14966636582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 882786895388966932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147957909) (lf 1134986279256391696) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 837769590141796396) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 13556768842) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 990889780730888242) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 6641611576436974796824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 8855301945472603127860) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 8707628889501600137224) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 9003056050843736145988) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 9297969746852769595420) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628107) (lf 1098983321566609416) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200706664) (lf 882782497342455820) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 83565836787736) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 837769598330101906) (lf 1080963973643681832) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761367) (lf 882810542271004722) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 8707773011286746021908) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 8855247882485865283600) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 1008911876090232876) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457348640) (lf 15839256684) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056833) (lf 12348522552) (lf 1056833) (lf 1056833))) (node (node (lf 990878240020267148) (lf 7600878297068635340824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 9298239976024551850036) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 9127297032) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522861) (lf 129757136912476) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 873778601320824964) (lf 3440955) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1826971) (lf 8855364980474223640600) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 9298059835337991585850) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 9002956938666584981512) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 102266259726474) (lf 8265042150715703230492) (lf 102266259726474) (lf 102266259726474)) (node (lf 8781650092016033906830) (lf 1098983321835044876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 9002920912068589207564) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 6641512492847125954576) (lf 10134659219) (lf 10134659219)) (node (lf 16443154611) (lf 1008919572671741992) (lf 16443154611) (lf 16443154611)) (node (lf 138003542139091) (lf 1098983324787834936) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 1098969576328626214) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715631349897) (lf 7379400274593406222360) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078634) (lf 1135030259721961516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 7453115184498247565320) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 1044943972181000252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 6509830161) (lf 900805692213231644) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857281687620) (lf 9298086864632337252424) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1135039063399416036) (lf 81373255860236) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3020136461) (lf 3424627) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594819598) (lf 109955994976296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 14966489108) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 7231889370199221420052) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182836931262867980292) (lf 9297861653864642740240) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 1008901980485435436) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 909834889686761540) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 8560172049193664806954) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 1134990677302902808) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 9298239972726016966702) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 8707529810309797806088) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 111063828348996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 15369412741) (lf 1008892084880769052) (lf 15369412741) (lf 15369412741)) (node (lf 58829174300683) (lf 1004384089891045384) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194287) (lf 801717703512834060) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 837768490630152232) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 1099000915765919782) (lf 16443400389) (lf 16443400389)) (node (lf 13872528069060857757752) (lf 990873288056471572) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 12147925125) (lf 864770297587662864) (lf 12147925125) (lf 12147925125)) (node (lf 31339772715033) (lf 1008906378532012076) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520860) (lf 1062972121162809418) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 8560172053591711318066) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 8043564126041450856472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 8265042163909842763828) (lf 1564847) (lf 1564847)) (node (lf 7584161895) (lf 7748434226463977652232) (lf 7584161895) (lf 7584161895)) (node (lf 3211559) (lf 134153707094086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 126456052375686) (lf 8264961085922410414108) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241689613) (lf 860288693293219852) (lf 6241689613) (lf 6241689613)) (node (lf 1974511) (lf 1044912086343712780) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 2953117731) (lf 9731956877) (lf 9731956877)) (node (lf 1089973376620322962) (lf 1080966172666970152) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038389123694614) (lf 14966734898) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 7379562399781945344016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 963880277192015916) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248821469) (lf 16376389748) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 107764488110136) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 7379535382582227583000) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 128108541542600) (lf 1098953083654209544) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457327) (lf 8707908158857985982556) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 286725) (lf 286725)) (node (lf 516111) (lf 8043645190834743672856) (lf 516111) (lf 516111)) (node (lf 13490495621) (lf 8265123229802647207990) (lf 13490495621) (lf 13490495621)) (node (lf 8255283307) (lf 8560172030501967134728) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 8264979100320919928860) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089526284) (lf 1004413776973873164) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1974505) (lf 107761535320076) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 131948911886371) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299827) (lf 981890277923356712) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 1004410481391730744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 765703200144965670) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 8043681215233716191248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105565532881048) (lf 981897974504865836) (lf 105565532881048) (lf 105565532881048)) (node (lf 827427) (lf 1099005865245966440) (lf 827427) (lf 827427)) (node (lf 17248821441) (lf 8707773031077955321912) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 1826959) (lf 8855419023669752184856) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 8043681241621995257920) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742765) (lf 8707854069482969071624) (lf 7315742765) (lf 7315742765))) (node (node (lf 11476885643) (lf 3178861) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 8265105201110486532124) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101190289) (lf 860288693830090772) (lf 15101190289) (lf 15101190289)) (node (lf 16309182643) (lf 8560280119092047478796) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 7600743184681767469072) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1135024762163740712) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 122609103093820) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 8707908129171172032550) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 828750302635278472) (lf 783709901133512728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026797) (lf 9297978763947629002798) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 8707493781512778776584) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 15838576700) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 2617368583) (lf 2617368583)) (node (lf 15100813469) (lf 1080949679992406044) (lf 15100813469) (lf 15100813469)) (node (lf 13490512009) (lf 9298167929425630068808) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 6567788564747913576460) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3252619) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040452263) (lf 131948911886376) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 1099000914557960212) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798647) (lf 801722101559345172) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 837748699420753936) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 864790088797028396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 1044942878508122180) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 129753781469226) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 900803493190008856) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 8855274923874838855732) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 765686707470549000) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 120959433146436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 13745036271621) (lf 13745036271621)) (node (lf 15302295684) (lf 9297942725255005323292) (lf 15302295684) (lf 15302295684)) (node (lf 981897982089117834) (lf 882810539452432392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 828739301277106188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 63225878437907) (lf 1008905279020367912) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443285653) (lf 909820589593149482) (lf 16443285653) (lf 16443285653)) (node (lf 2056315) (lf 107762072190996) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 1080943082922672144) (lf 3691175955) (lf 3691175955)) (node (lf 4362543157) (lf 927843783054671916) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 1098993770618060882) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 120958225186866) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 7084360455804573614104) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 9298086853637220974644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258153) (lf 101164197019656) (lf 7047258153) (lf 7047258153)) (node (lf 3522857) (lf 129755928952906) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 1319063) (lf 7600959361861928157208) (lf 1319063) (lf 1319063)) (node (lf 56630687899719) (lf 7379562422871689527354) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803498022609028) (lf 3473761) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 7600923335263932383260) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 9396019212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 9002893890470824935436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319057) (lf 900825483422752832) (lf 1319057) (lf 1319057)) (node (lf 64325524299797) (lf 927851479636181032) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 945860937456959544) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 7231925408891845099558) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345582600) (lf 8265069165716397735952) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550665754) (lf 1008923970718318636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 6124949611188743929864) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 891820483057057852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 2214830097) (lf 9298239960631389061144) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 9298140903429819285568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 9003074032256896827400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 1351139264859291660) (lf 8855446047466539712540) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16174882961) (lf 81370236289044) (lf 16174882961) (lf 16174882961)) (node (lf 8389566517) (lf 9003074034455920082956) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 9297843639466133225488) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1080987063388209192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 1826876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 882798990016872490) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 864774695634141208) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 7600959373956556062766) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908965) (lf 6567707497755597504520) (lf 1908965) (lf 1908965)) (node (lf 3522833) (lf 1062977062656868412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (node (lf 12953329809) (lf 819740897712635932) (lf 12953329809) (lf 12953329809)) (node (lf 1044945627757707400) (lf 9298239990318203011150) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 16174669969) (lf 864786790262095912) (lf 16174669969) (lf 16174669969)) (node (lf 14430134419) (lf 105014501015590) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 8560090972305744085012) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537345173) (lf 981863889644093456) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 1008905279020367916) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1099000917779185732) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 9003074050948594499626) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1008889885857513496) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 7896071253637961613364) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 93467615510536) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 8560280149878373056580) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 8043591149838238384156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738821) (lf 9127583752) (lf 6241738821) (lf 6241738821)) (node (lf 1657386792662171752) (lf 101164465455116) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 864791188308672552) (lf 100617462112403) (lf 100617462112403)) (node (lf 134154513055892) (lf 1099000916034355242) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615675) (lf 9002893894868871446548) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 7600869285471334072336) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 900825483422728236) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 15570108511) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8707908135768241799218) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117288054694580748428) (lf 9297969744653746339864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559265) (lf 9298140896832749518900) (lf 17248559265) (lf 17248559265)) (node (lf 7047028777) (lf 891787497708158984) (lf 7047028777) (lf 7047028777)) (node (lf 3326251) (lf 8707908148962381332554) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1138823) (lf 1138823)) (node (lf 1269911) (lf 8855337958876459368472) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 9298023806540972556346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 8707773004689676255240) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 7600959364060951412764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197967) (lf 1062954524816015372) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 8117477196528920117260) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 684626310882066448) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740181) (lf 1080973869248479272) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 1004423675531460664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 882796790993616934) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88520954912905) (lf 6420169582758764707864) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109979) (lf 1080983764853276716) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 630578718649188360) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1044942872669356092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3195205) (lf 1155205) (lf 1155205)) (node (lf 4362346521) (lf 819740897712603164) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 8043708267617806041160) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 666609714691473420) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 100059182366760) (lf 61026049777679) (lf 61026049777679)) (node (lf 131955221397648) (lf 1004413777510744084) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980549861) (lf 7231871355800711905300) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182728842672787832836) (lf 7084252365015470014480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 864786790262095916) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 129749620613180) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910172) (lf 7305793452179133595690) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361547) (lf 981868287690604568) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 8265123225404600696878) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 7453151213295266594824) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 8117459212916736180292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 927827290380140572) (lf 319523) (lf 319523)) (node (lf 7181393995) (lf 9298240000213807661152) (lf 7181393995) (lf 7181393995)) (node (lf 16175194347) (lf 93467883945996) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3187075) (lf 5301739535) (lf 5301739535)) (node (lf 16107552912) (lf 1080959575597105192) (lf 16107552912) (lf 16107552912)) (node (lf 14832787653) (lf 1044940128051331110) (lf 14832787653) (lf 14832787653)) (node (lf 7986913385) (lf 891794094777925652) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516339626117) (lf 783705503087034384) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 864791188308672556) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 14966931530) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 1044932977064640562) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 6715398552731947221016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 9298023803242437673012) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 9002776794681489833992) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 9003074065242245660740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100067236438150) (lf 6863008536317934354460) (lf 100067236438150) (lf 100067236438150)) (node (lf 6241738765) (lf 1099000913752653832) (lf 6241738765) (lf 6241738765)) (node (lf 132507192107241) (lf 909804095509331980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 83567380365336) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1089973376620331187) (lf 864793387331960872) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 47834326425623) (lf 1004410480989077554) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 9002920916466635718676) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 9297969740255699828752) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 1080969471201902636) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695200) (lf 15838576735) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1044936275599523896) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489035404) (lf 8043600154838469885976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 614467) (lf 8264979114614571089974) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 990866690986704904) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359023) (lf 129757942218856) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 1237135) (lf 9298086838244058185752) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 8855364999165921312826) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 120955406614536) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 128655344124075) (lf 8855337961075482624028) (lf 128655344124075) (lf 128655344124075)) (node (lf 15101190345) (lf 1099000914021089292) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 120955675049996) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 6715299469142098378768) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 1080977167783411752) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439131) (lf 1099000916973879352) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 8707745999584586399782) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6789122479188201341064) (lf 8264843990133075312664) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078618) (lf 1135039055815114796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 7748263089678137262088) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 990902974870536252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 6510092321) (lf 927827290380107804) (lf 6510092321) (lf 6510092321)) (node (lf 1477237857281687560) (lf 8855401035659521736776) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 131957302051044) (lf 8559955859918876213260) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 3178869) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452199) (lf 113254932512808) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 990873288258060308) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 79167790317584) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 1080959575597105196) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605853) (lf 1004413780731969604) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 8707746001783609655338) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 783709901133545496) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 7084369478396991160372) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449944167) (lf 747672308961034248) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 8117477227315245695044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 13745036271623) (lf 13745036271623)) (node (lf 1474692) (lf 1080949679992438812) (lf 1474692) (lf 1474692)) (node (lf 99740291233317385788735498) (lf 1004400582565707784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 7231925394598193938444) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3416479) (lf 9731956875) (lf 9731956875)) (node (lf 32439284441139) (lf 864790088797028392) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 860288695306485802) (lf 16443400341) (lf 16443400341)) (node (lf 1693423836555280440) (lf 1044916484390223892) (lf 1693423836555280440) (lf 1693423836555280440))) (node (node (lf 6641530511650192507012) (lf 900799095143497744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655849) (lf 1080963973643681836) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 108863597101106) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 8264925054926368129048) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8855337974269622157364) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 97865662087176) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260711) (lf 8707908146763358076998) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981531652230) (lf 8855256896282189807644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315431437) (lf 1004403881369075724) (lf 7315431437) (lf 7315431437)) (node (lf 16175177961) (lf 1062926485121630220) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187983) (lf 4496654376) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 1135009369000722472) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 1099000916571226162) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 134150351650836) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 8265006115321614434320) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 981894675969933356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304993) (lf 1062970465587028060) (lf 15101304993) (lf 15101304993)) (node (lf 17249050849) (lf 8560172056890246201400) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 8264979098121896673304) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 131957033582792) (lf 7453367386077380771848) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506479) (lf 9003074078436385194076) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p30677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229444387a0a1db09240d350eb87ae092c1f8504581aa0f4c3278777211a19cc3fbd0450fed43a606a82bc87430f641d050e787b21bf41d050e5837207ca871c61f01560a8a870c7690d5e1c7a86fc5b9063a099a7ecc25901260a5a7dac44f093210c274bce971f9210e47da4e97887610dc7ec4e899cde061471e4e859d0a3a5c74484711d513a5e7428e9708de3a3274dc43b0b42101274bc4751d0b3a6c74b847b1d09437680690dd06c20dcc5df50dda01a27941ad89e6a1b700ec0af50d982e2142a7e8c47708e63f4286bc20d042e068286ac25901320a5a41dc8871075434e1068217034d09962dd803d04c91ee62dc86bc8d0b221c3dc467b8d0a19ec3b350d1806e097a867c03704cd433641e87bb904a1eea865c03d04c543262c985950e11431e2c6858f0e1140662eb9018a18b1d7c3ad875904ea0d3410f82c8a1870f5c3c3825307e143063c08736a17f193c1ea80d5057542f646e88df116142ee327862f0ce142e63b783e48af315843bb8578a16f0c940d450b590061eca402c68f02261ac440282ea9007235c40150b38c6218b45ce50b1864206a601d8264834b069410781a8a15f04b426a433187a60cc2841c3cf210542b602d82c704f542ae0508466a15306ec0db8466a14f15b40ba801d036a08a2852c827214723a43fb50a18ac215e40ea909f91161f2646f87c8a13b05c40d350818d86420284dc7770ac2193424886732133411442e40cd8df21bdc2cc40c98192004406650978b5617e284ac20301ed424e37d85530e6d42460d78518a11f193c339508d8c9e09ac15e508b814211aa844c82f1123224c44850878b5e421601b8262a10708fc1f4508187a609ac32782bd040a0cca83fc16f04960dec0d3507d8cae1d9a83dc5690aae160283cc56b07b21c1c3b35069807613ca0fbc6a7025a0be20fac1f5041a07da833c309022604f282cc5c5009210623cfc8d90f3d1e363c69058a0b70424063478da0ce379c82d878d1f0a16d47c585bb08e23df2830c6fd0ecd416e01290688f1b416c2c8858d0f1a0fd47c1849308d1417e3be87308f1b1e34834483f90e623a43de478da0b6419c6f3843b20c220d43c6883f0b22163482f8468a0c3166c202505ba0c2416a83bd03d1069419e82d906720c316ec8308f7ca0eb11cc7c25065805a4192833c5b51f1616ec7be906720e711fc7375067a0ce1644018801d0206030c12f8085028e407c838c241034541be080808ea0db11fc7c5506b855a3dd2833c5bb1efa16d47c5800f08fe419a834c5bb1ef9419e73790658202031a831c58d0541415638a86b08fd341543f4506188e211fc7c280a11cdd417e24584931f06170402284168f2b1e5446086b0a0bb1b4c0bd8348a0b716d47c550598b5e3e2282bc10d0111213e427905591ae20d20cbc197032208a2829c6a50e0e0bea828c1150279413e369817b0a1541361fc868d022a13223dbc8ad0f6d1f4e105887d11be1f4a825c039081141260b286c1031a40ee37190398f86224c469503387a6058c36183330dc6203c47488c8a0171bec2964ee98b5e0982047c09f01850236047800f0119047e1ff811e90ab0cec3f5c05704f9047e30f80ab08d10476382839c8043047c08e8228800703c4033806900060084819801f004a008c3f5806b1dd91fae00f80cd03d61faa402c80311ae22fa3f5c01f04c6007c2dc85b51fae3f4439c8f990e2e097c0a689bc8fb740ec3ed4021a0660094010801f1d1a01ae2da826280070354035806900ce035c07880cf0006215239dc56f0cca127239cc7390e9e1cea003c31f2015000e402903320720094011801f019a031c00b81b7013e028475e8ee500063adc00382630fbb162c13e4007800e11d4774479182de0de40cf4007996632c40f48ed504520aa40b789a4800716742e180070fb61f743c6879111421fac2f88631000540e600f80cd04be05344d8825f029a40e2402d0331009411e3f08847910e211a402c01f00460094402902f1dd52016012801f019a031c0f580a104c616bc40284751f9d21568198854a08b23a4457504391ae213a42ac0250042008c00f8e392086215481886d91cd1410e01280210046007c71c8e8f20830c9481fc5b904cd40f63c6883e800f001c00085c304dd40ee46b88a0a07326cc4d28631094226ea14ac8d70fd1000e00380030c160a5281bc17104513ce630586091e7121b63ca886ca06b170420b5033803e40962dd826291471e4445145ad8b5a4092403c795100d21063c88840a0630c8412f502f8b5e098a42ac021004a007c42a502d91b21f72815c5af0b7616d47e9502587f611242044855a04a098a3ccc79910a940a63b886dea04f235c3ed48058b5e16ec7e047ed900a231c3f650258b5e16ec745502381f61eae4478645916e1eaa0bac17502f20072320c6450b1a1902810c17702e6007280fc16d02d6007280ec6fb037614b280dc0d501f1406602d827ca02f081c10186ef07221c8480ac81911d2236a1f3c3cf07cd404e18b901182420be2807c36706aa0dac577500d86ce0db41aa89f0a017048434e82f89f0f083c10b81f29f0306dc0dd846a9ef73e047c3847f1ef53e0623c84731f01402623f8f90a00f401c73f847d1f55401e23f847b1cf5383621a843b1c1940168028ea308fa3fd2802c47f08f63a7a801c23f07c9) (ReplayFast.packedGroup 6 0x45128c4c64501f1461e45a8672a30b06b40ec51838142032a8c0c1d9213e15da8bfc6fb0a5d45f641888baa2f71e2c41a517984a216028bbc25111b145d68b3857aa2e7091c2c047c38f8620ba8b8c40d087d45be1018390a2db4434044516b8c9a19ca8b4c57722cf224445c5165a12203e28b1c85d0f494586086808ca2bf17b4847515d8ca60af23f3c7e71175456e07c90910ce5456607d91578c8a1f2a8aac86d1071454e3768516a2a319a416d514f806200ec0d2514d843e069a8a5c57722931c848a3c8ad111545163d580f8a26b0f9441788910aed1f5e3f787d6a22f00ec2d78266a04708f405d90230aed4436025804d045143fe3cb87d48feb1fd447250e98b5217e284ad09503b142ee8119142a173082c44d50a181ee19c4848c7af1175420601680c320fb005c0425067848244d281ac41d0a1940ce37688b6a007035c07c4fd18062097a74dc76d0a8a15da478c28f072123be09686a705f523b6117910c91d70ffc87f480584b62012474c2332141239e1af908091bf1dac85d48dd86c240ca46cc569222d235e23c8fd0919f009474d48c78df241f2460c3d521d122f61e790b8916f158c848489387ea40d2443c02b20cd0fa61e783e885770f5415d429784b20a5a14cc2590531117e1fb845e910708ec80d441387ea104a20cc3f508310cce1e9833284e3095c138426f84ae09ba15ec3d505790cbe1e9832e865b0f4c19642b987aa0ae2175c25b05d520ce1e7900287cb0f3c1f243e3879e0f8a1f0c3cf07c1131e1fc84c6882b0fd420a441787ea105a20dc3f50835130e1fc84c2898b0fe426245158ac6145228cc5630a31123e2b3848e8a27158c28947b190661ec208dc833023520c64198830904320cc41048179066205a400c83310011fd641987f48fcf20cc3f347c590661f123d7c8330f5d082e449820a8f9b224c3e6485b9126216a432c89310c9209644988828f5b224c3d647c391261f0a006c82500191e8e41287a28f2f221c3cb486f910e21ba45ac8b71169218e45b8862909b22dc42647fd916e1ff23f9c8b70fe51f9645b87e48d2b233c34a480d919e203243ac8cf10e9212e467884a915b237c46e487d91be21f242cc8df10b1206e46f881a8fe3237c3f8489991d222623cdc8e90f3521ee474887a90e723a4439485d91d2217240cc8e91031203e474880e915722b44604851918e214232ac8d90ca91f6646b87d88f17235c3c5486991ae21a23a6c8ed0e99227e478874c913b23ac3a6489b91de1d3244cc8e70e991a5645e86948cab22ac32a45899136162244bc8990b111f6644b85888faf227c2c447d5913a1622105c7d704151f463ea820a8f631f64105479b8fa2082a08dc7b1023500363cd800c8f2f1e5c00647938f2600323c7c78f00191e2e3c5800c871f0f441c7439187a20e4228bc5630a2d13e62b284f889fb159427e44fb8aca13ea246c567091912462b3849089930fe426445778ac215da2b9c5610ae515d62b08574838315ac0e05119847e4462887c3d9221d402e2b5900a914b0f5c45250f78ad243da86cc56d21b143be1ec90eea1d70df48755143847a15e2841c77b2105435630690d4a1530ffc85450ab87fe42aa857c6a7215d422e1ff908aa0f7091c83d505987ea4162825c3fb209504761ec811ca03b154c80e5031807640c2164c3dd059112762b7849c88130fec204452b8ad614aa236c3ff08d9119e1ff846688cb0ffc232434787b60d1a1a5c3db06950d361ed834c87470f641d1439d87b20e721cdc3d90735135620084d4885f0ff4217450d8ada1432285c56d0a150d161ed834486930f6c1a4443187fa10c2216c3fd085910a61fe842888570ff4215446987fe11a2235c3ff08d5141e2b685068a1315b428443f187ae0fc22c0c5690b0114c62b585308a5b15ac296452f8ad614ba7c0c3ff1f0116461fe8590a28316d484250b78b7242da827c56d209d41761ed905c8b5b00e42d6513f8b561af289ec11305d242d409e513b831244e644687bf919e1efa89bd01904fa17342275135829e0682856c5d7215944ce0158404a26304f4897d0cd080944b608a9104a25716ac2fc91298b2a1af23f1c8cf0fc544060b89101034121de44988769023233c4085127837207b2892c83b1185448e0899104a2430b0405182a0a23f1a14461511d8c6e18e42cc41c18382402a88dc04f00b6113a2c8c05b0bae10c2075c0eb01ce0072202c3f30809005600a859104c544662b0877b0aed445e2aa8580a22b1bec2a98734a20705c488150f3806243cc889c58b04c544462d485fc8f9f20cc3e750fd847e43f2887c6fd0739443605b909503a915ee2b0857aa2170afc13d80170539195e32c86570b3127c644688cd919e23324d5c9f1221626bc1ad89aaa2170dcc1b08aee93e30dd41af837113e1441e6fc8da5039636ea6dcd1071b72073c0e88d8c9b7336e40e58da2a21317342fc51079b62365c0e68df69d3b11c423f8e9ca19716ec865510587e600ac09d90cd0809440e2b686cf08421432880c56d203243cc367850ca1ff113c2498430a1fb15843bd857721120f9a1cfc3d9073d43ee1068217033d43e6018804f010943de12685808fdf20943f750f580320212879c04f04f917462ea85d10ecd0ba612d82e8a1e309040cf50ef8dfa0e7a83ec77d20f922963c083f08f43)) (q (ReplayFast.packedGroup 6 0x31ec6678cc919963334109821b07b60f5c6688ca1994207b40e58a4f14a60d5c5184cd199b6332c666803b205e1b6466b4cc9855a0a9c6644ccb85ea0c8c18a8321199e336c6658ca125ce31ec66c90cb19a133660e5868f02260bd417f88870f66200c175847f0716332666c91f319914b9e1ee83d702120b4a8f9c3d907ba47ca972c69d05ed433e2da90cea5c7027c14e430388721704022841886031a4c08c84c685eb493496f8ccb04ca334418083db07ae336c1818ca105ea00ac9718bbf0d1e0ba44048685027605fc1b9837f19994b8e96f830919954b8608682d285eb0f641ed811102260bd4665430186020f6c1eb8381199a0d6c1af8ade8607336c1ed83d70076099c2d78cd707021b64666430187b60f5c96f8ccb0602336c181838119990c0696f8ccb0442084c1ed83d7216e16e46508267060200c466681a106fd40fe018903ea5bf0f641ed92dd85ee0bd42c792db8026099a8e2c3d10dde22625e2c23b23891a965358be1076e2f12350c6a50d411c863778720a5b33a840e58efaa433037490c4ee788fe3b9a96bc17103414b5692e871aa5a708e4968c1890f7e22342bd52cf83861c1c29640df81be038400e4081836e06d4040807d003946568ca83e8a59b06b4965c6ef071d4b26368834ca58f08f491c52c5847a15ea364c6c902d20cca961c1650d8213e2960c54723830edc8e052bf911a223c46688b5257b1b8c3a4866c902f205c44a42efa04200741778348a573193433850b3a57242cc5cd52af86c24aba95dc36102c61b0c19952b9a16618cc62b52b78bd22cba8b5c5eb22d54ad6376914aa56708e40c652b18d821b7a957c16325353fb60da81ec9f7f3a1446b8fbf08fe3fb2093c12b024e08a2956c4d30ab94aae7f38ea308e63f2a954c9d30c5a2742953c631145d4a962658506a54715042a189a2a543056c0f6529f8c5a3fda802d0051f8d4a7622685fea5371dcc8f0c23923c14a6611b83bd0ede0d941f2529787b206e4114529583720e82949c071245949a60b49268a5230c6c0d4528f903620a28c8c23f232146fe37a91bea44706e487746019132488a2ffc5ff0b16180284ac22f0f5a1f3484a528b81724a2a946c0d7251708bc944ce9b250f1eac07b52378eee08f491b4145828a054c00e5227a44e03da8edc23d23b603e2061c02d01854a16265850aa2b345640e95283808609c2940c071031949fe1198e9aa4fb1bb4390505385f6414c353852ca4f700bc043527990c6223a93bc8b90ce149d609082f4a4e705ec286527182e21432937c235246d236e14888daa2971db48a5526d837207c2935c20501f149a63648330a4cf1f3c0ec51c1835a1bbc8e081d8a2df18bc8b7503582e240d2932c8a3112d498e265904e836306c41c75261a3a60fa292fd10d010949768a38576a4b71efc41583e8a4b3174c2175257897a13ba92ac7c903b1494e0b781a2a4a3139c39c524f837615340f951778efe45da926c5b904c1492e12f82610022418a924c0310b6a099a923c8751119491637c82a2a48722d433752418f5647fa91fc87d111548f61f381d924771f34417523981ae03da91bc64d01ae428291ac62d240548ce444857aa46316bc2fe50a78182429a8fac1ad23e94236327908d0fee19c2917c1b5036e00728fac3b723e948b60b1818ca45706ec0f952298bda01cc337909101f50d0611483410591489e32287d0a44b21f442f5223915e19c28efd1df01f148860dc90e6a43f09040a790d703d9484e0da814903e144e62bd9139031d213e4278404a17f193c06a8889111e428c32288b5217e484c07b51158ea21d6439b44dfa22a137c0f851e98ede0f048f4521d8d961d9a90dc4532433194c24746a18d421d9a90bc6530575485612290e4a4270aac33852119f021272907c82f241b22442bd520b899614b43ac850aa4131bec2a58736a33b1dfc8ce52078efe2362902c3cb1cfd480e06a864f214146ce1e191b2a2c7458c07b5201909610fa8e4c22f1d360edc8e451ff81aa03da8fec761059147ee3b68576a3f3223c45a86451112428c06a864f211e230414280f8a3ef06b48fac6ef072147ce30a829ea06f15b481b51f18ede47be1f391ed8e4247ae4568828a3d308ec05d91c4909b213444751e78296050400e51e580e203e28f1d1750ce147862bd91390319477e3df87a8a3bb01c407d91db8f5615ea8ecc6f523af114c28c51d587ca474e3e1818ca3a340841a551cf81ba1242298c7070a61473644782030c8a03da8e5c6c902d213ea8e4c1ad0a8a08cc44587c9017207628c6c64d2319471e01a80c4a38b0f9c8ca80f6a38745f433851c18e421f3e3e788e4a2af07648ab80f6a37f06cc28c51bd8422087c0d051bb82de0d2a8dcc04f04f546de8ca83e6a36b05940c651b38ede0f9a8d8c017085d46be2da8260a35b06ec29751ab8c9a123a8d4c07301f1469e2eb842ea34b06bc29f91a38dda14628cfc241029e07ba8b7c76b233e450a80bc6ef11be193c14888af214620648b782ba91b71bbc390901711b6428c15d467583861c1c297466f8cea1d0433751a18462466a8cfc88b111e22b445a9198a33b094c46c519b8ef20f9a8ccc7210e8e19c28cbc64f05220aea8cac7ad105d15662ac9172a3270f9c15987f3105946463bd83e6a31f1e2c3d9813aa31b035c247518b81ae) (ReplayFast.packedGroup 6 0x854818875507e200ec82093971a36340c154939119c14e5e2b493970a7230c41df86d91a754e5e54a83711491330e64f86d918fd33060c487c307c932de19281a90ad615bc63c8cc3198242ac23a8cb6a72304240474d078ad215ac9c88a60999b00dc666432583520c948a08c78864b341c19290cf1921341e3aa875d0e6a4c020d4cd07267232f40d48d78a72b170c2e08cd4835306a423f8d448353139c6b893930b7606a29c9c32126f94e465ce853917314e2e08c82eaa6ff043425c45df8bbe1f62683d37f197a4e2c6bc84e308fe35c485b8d4f20621b64683538f8b86010c142826ea62710ec989538d9a761b64681538ba70a32f29c4cd690db234429c3c61505454e1601d806aa707043425a5381847e1dec1f49089223113063c584c10fb14dfe6b684771aad4df66be86d91a294dee06b91daa6f316d48584cd58ada15bc66a85911aa54dde027808aa68315b42b59340a6eb048417d53738076097a9b8c6150c794dbe8b38670863f1a74090831f05f54db617f903ea1eb004c87a536b8ad615bc85553698ad215ac8fbc72f0ab92216081808490ff01242e28416904308e43b985770d2327c437140478d1e1eec2d383f30612221c08986b1045a06bc34882eb05d214fc28b83b702c621fc442881110421ec495d804723ed4d9e0b282390eda44ec2bb536586ea41229b1c58d05454d863ca8838a623162c988535f8b1e06a29aec59709a94d6e1bd83f0a6b3139439953578ad615bc055861f08d91d0634e82fa81b712443a0857681b3036406d878aa6ab15b42b590aea6a742dc39853518d761cd288fd11f0d614d3e2199104a42f037490b534d8ad215bc25a534b8062437a9a4c1eb01914d1e81881a0a30f461c1f45345a2ce19ca984c77907c5461e8c3882ca4df20f43d1926f26114d0e0868084a683048c26a533f8242436a676c68f0226101441a883d1072200c3dd8ceca15f1004857533d806201aa937c837114620f43d18835207a17046b280450be249bc03c533b8b6a06a299cc56b0ade4cde3098464a66b014421545598efe1562999c6c102ca1dd41b983e910561efc43a88cd031a13ec21c86e2a6631c1c0e183a0a3df1dbc37691ee8d231a4437782eaa65f150436f932d93e215da8d3c05b234d4cae4f886dea0c31df4830532982261a3c184813b216b42d41755327809209ba980c6830c814b7e2cb82a2a5bb21a43d9486f90de202291ed2f9098540b637d852a9b13185431f4d878d0618fa6c2c61308d1359e30f846a9acb170421c8045082d0a4e18782930396230c34290509a670cd413e4d1d8dfa1cca68cc5c32505343e253842c8f1f40b43c74d0b8eb21d44684c6b90e6534062c6858b092610b400b846899db22ac66fc2eb110e0edc3584ccf8eea0f9464486de998b08c491e4ca78212032264ec1190d261322005c00b05d532561d58b46991320c446a437f87b60f5c1bf4c7d8eea1b7c46a883107d131d63ba83e8808f095c04b804700192eb6009801b20b52e9e0e380ca85b31e2c3d9426d87b20f6c96e82d919964c9c66c82f504ae0bfc18a8c7504da34146538d0f18fa34041f9802b0d1a0454664829319be22fc461860b10d21f6441d84c70b7a171420284f51a1211c421984290926342a136cc7505fe0b6464b932719b20bd412b826d190635046908cc907f21a341498ce5117e182c3ec85c3210e351a136c3f30eae188c3af873305fe0f6c36c8c890d1a3234664908719da34cc154871505262e9c45f826d06b62d825d3c3db07ba0f5c5d6835b174d32266b29087191131d618a82ff192e332c99383dd07ae4c046628c9d1a3a359c8438d87192a333c63a4c95830a4caa16ccc97192a327416c8d88992f0f641ed9328992b325464b92751a32421c36c8d84992b0b6464a8c7d24eb0c5496f4ccb87b20f6c18d9274992b332c36c8c94a65710ec8825327a64e167c2d38d47210e320a993c3d907b64c042d0932726531a7418e82f6a64f32748438d86a6030b74980831d1a994c96009801b018d4c8e00b80c6a5e300b497853218026006c0624d678222359a149c68d20a909b617a825707b20f6c1eb8b5716c609b414987d8a63f18b48504cdb8026006466d531d8026006c08480c48f4301e43d085f0a63716ec84251138b8217c26b3c11507b20f6c66c82fd0d3a359a152c093012a33941528d3c85eb444c17a5319908e1f5298bc83508094c563ca88448faf18343eb90d4a6270a1c012883d0f460d8403d511387b60f7413b800f07b60f748898278a623164c321530f801e098a986c58b0b2618fa985d03903114c26022807aa60f165c35e530587b60f5c1c05303808a061403d530187b20f6c6a692e519e94bfe2458892854b0f641ee861f01560a9297ec60b0fb14bee2c98468a41b483440a52f990da211297bc56701ba082a97ac8410f1d4bce309908aa5e3021c977c01701890b661ee83d70d06042416c52ed8926047a209c5c108254bae28d908aa5d3014421752e38066112c2044cdb821a021a66cc3d907b6335e09686a705f93346309863a99970f741eb867f05a90bd617a908705ea00dc6658ccd8b72098a665ccd71996333436c8cda999f04041694cc987b20f749714ca1853e0a7463dc58d0022098a17acc7b1996333417a821304360f6c1eb8ccf199233441928ca099a3))) (q (q (ReplayFast.packedGroup 6 0x2dfa89dd13b0ae94b4609a836d0ee6506c968542b85da4172a14c17b069944e63b99138a84f08e411a8950a13f427c55654258e3a1d1436f53bd8bd24ef2a11c13503115086106852ca3af06bc8eb48338a8a0f0c41953bb8ee24eeaa0fc16323c150560b29414a83b0bb4877541b840223a2a0cc0bd0a864612a0bc1632731461611983b3230944d62a191349d2f1dcc74b5415881a504e36084fa919722b44654e9784723a5aa08c7770af5503e3bb85728a5f152c297540d840a124274bd20d2575383674b8e0ca81704d40ed54098876371a739c6c306c21b8a736cf7b1ce639a42388e6c9c2b38ac70a84791b49106e2e2841a898f0454263540782f60d2a7efce2b1fa610dc7ef53278b8a4c9aa02c80f0665500e7f78eab08e63f4aa00c231078622f29ffcff71d4211fc7e453fd90fa20a29fdc1af24ce49f20fcce231f9610dc7ed41dd826a061a0edc1db03f20772684c75b0ea634220c7c4cb259d062e0c781fb03154fe610081d6a7ef0dd450553f593762c2c1ac8af4a3ab08dc8ea53f391de0d329f8c7730d210e8e0e183a2a7df016c13d503b8d8640ec94953ed8b864e3c3edc7db0be14fae1f293e999121b8a995c6af265615ea716c6af256138367108e0d1c0538467088e2d086a382a9f3c2390d86058c3b9857b111a1efc40888cd2732062418486dea7cb1da435786dea1731b0c0b190b8a7c71dcc9f0c2390af54bbe00792eea0b30db455a48478fc2211c82c53df88f2123a9eec82b10221b22900d20110c12126206917109f621cc424484d909a15ea9dec77127794f2611b93c8a7b70d841ba8ab6a7b30d541b38b56a7af18b45a953d584661a429e9c40d09f54f4611f93c8a79f2adc1b089a4a79b00840af4b6d96da23429e5c55b0191446621c843b1f7120ce88c908910654f263bd920f10654f1e36c8ffaa78b049c26a46918d2215ea9e1c6c30dc54f06226808ca77f27c42bd53bd8d864eee33686e3277323344594b6d916a19b25b1cb63077a0e945b64b6396c60ec45bc4e779cee11c473a53b788e639fa7f8c09f018d0b6616c813c8f3b3f5c7f884731d5d01e6012843b00864e3c3ce8078a76b090c0f653b3958e18cc59953b180a210b29d7c80305d54eb659983c116154eae347811305d54ea658683cb1475157e089855ea74f2b2451883c315754e9600b82a0a747029c1504d338b1e162c19a8d3300320bf23ebc3f70fad44e611c9138a3bb08d48ee42938b460a4a95ac53725694a4e11a9292a02f0ed480b4805861220129b4c12926d14d2e119934aa68308f49a04d5f8a72357a09bc5a1026d41861ec9060a5ef0f5497b521b81ba486a8ecc1b323b14c1619093049a330a1468c52cd876e4b328d9c2312365493e123924ea743093484e48cf87e6233a419c77b10654e7e018902ea1d71e04875501d8ad640729cec51b08d549ce3699272a737171c2e48766a72715449c953998d860cc29cbc57724f212429c9c4cb271b06ec296435d80ea0d74959538980b210aa9bfc217041e07ba9b6c5cf0859015602a8228a6d7035c2465369843a086c9afc6a105f54d4e11b8188a69b0ff42eb80cca69714e42bb4f9f846208ec11b89149f233e4423d84711f3d3e467ca84751f21197e32f8598a68303549439142a607035c3268490a5fb094c3c38580a44f02a4291846aa177027c151506f8a6a450a820c24507e1357e0d78aac973308cc0eb4aad8466076247cc77325611a6e6af935719dd157e34782e8826f10d489940b1816204dc64884e11ada11dc6ab9339090235e209bc0b109c235b409b8b991af104de9b584751aad02c62ed81a9026e02c46a285a119aa2ab42af8cfd02264db4882455fa69602c227bc37b0345104634d84d4826f02c46a28cd5155a16840158405106e228c09b93950be20dd46868d14826f19a405885690ade4dfa058c0b118e206146c18d14816304bc10a82230342335420585db089e351455685a10056101441e87a30f7620d42b4856d0ad615bc5088a13141e285447c904120de02c408a8d62816310441fa855f026e03643c58233035e31646388d6300ee13dc0589226a0df13646b65041825e15b42b585330a7213ac09b869b022213526c1c5b906460982442c02d110936062dc832304cd221602788849a7716e468b4d3180464c0a68dc10d2699345e01882629a2300b48374d0d864640fa683c02d02020222670c1cb1325330e19a82f9003234ca3dac02b080a20d4401811305d24aec882479f8f3e1ed265bc12f035131fe1cf82a28f3b409c3ce4c79813e0a82617cc91173315a42b78683064906a60d48cbc864b042425c41a983520c946b881eb1732433c9b4939297330c940d481eb0eba1d542b4856b26b21572556c4351a8906a619281a918f240c46b88c7f09ca1b6464f4719847a42ea288c2590b3a4bf2192c75d0eaa0c9465b9353196e0c94288803b20822ab46c58d830e3234ea556caad0e261c5c69c4aad9b021c546984511996e00ec19281a91ae2410481885111b061b6468b4511807641048188d7119862ab45cc8c2f19c24e242888d710db24dac6af4ce19a224dac2888d0c985f4d040ad935e97330854818875507e215ac5cc8c2f19c2340c1dc815b17dd33862b5837116592ab610a90310eaa0fc401d90410ad6341c6708aad185e0efc9c64ce19a0e) (ReplayFast.packedGroup 6 0x1bb433688b9104a219428c950f8406123aa86c3ab1471542e51d8b0d076e2bdaa56c3ab1561505e2f6866ea80f09240a6808103d90a4e013829298631dcc61853ef846a52b299fc31b267d14be37d852ea39f0d84a0b48d9849a23628d6c653239d134637f84d08d971bec8d644cd8d961332997c6d3280d49be2eb93eea11b10e493744c187f213027dac769265d39ae1ea908c86830f741a043fb87f63ed2734ce711cd610d473454ff8cca196c16a54cba99650425fdd4ff06be0dc45fd550982aa13ca9b6c49926d93f1e7e38e9f08e63f8aa83c38b265154160ca82288b8f171c3335503883a49ca3e1c7c307c1540610b852c8a4f02a429381c49a1319f468453bb8d8617ac9dd4bfd86e22ff29b7c77726de503a8b4c77722d219c2a7fcb0106b62bc2a7ecb0106e626c21fec3fd297953ee176910e8d6b1ad458554f996de4e045c054f796024e0458a4d8f9b4a0a0c6c754f582aa0692a70cabb06b62adaa2ccabb06e626926e2d4591c560a0c6e25459850e0a0479354578b5e515a684d4e11a125162a79c5cf0932199a89dc2392275304e2da863e950f2a1c60954f1948e0efc56354ef961229141df8ac4a3370ff48cd4bfd86be2ff2a76cb0906b62bcaa75c23f046628eaa74d46f0cc5539e03a818ca9cb08cc11c8992a8b31aeca2c54e39b3610d46d24fe1887610dc7f05333846e4ccaa70c5b50cc50ff68be83fca9bf52dc5bb54dd83823612a6dc24f114953662d39104a9af0dc41af8b5680f30a1403c4ddd8d1a1a3c6ee54d58d1a1ac284fc233213d1ad657e83a9148d195e3ad87530e66342435a8656a9a73c547c482851bcd534658093d11629533e2ce85a51f91304e6098a90a967531c5468b6f0766303aa43d4b3290d53363ad87530e6d532e3bb9344a993428c90b4c1398260ecc5ba54c7a98e0efc1d48b64a98f29541d38a82a98b1ddca6251e38eee08e48f1548d846e0dcca5e5487a91a521aa5bd4b714be0e9c54454c58c62478aa61c6311d455306a0885e9268952fe2f48672973306bc29c8b98a97b1de41f4432f8d860cbaa5dd40f2973459c337520fa41e420a749c4371d250ae61998813057152d63bb91e2a11308fc3bd857b21124642543d4b5150e0e9c52e54b7877e0ea45b554b5877e0ea45b45469a21e51a487743fd8ef219c21fdc3fd07f6113aa59d48d046e08c44cf412d825a13baa50d2850ab94cae3b094a09f7f1dcc99548f98ee64efc47c4e85a73208041c747318a9e1cc2138c23d04e1235e7428fbf11ae120423e8fc2a28f451c87042718172150c8c04049809209c2a58c15b03e94fe61b693f8a3eb152497e5015a02a47d2a57c5550e6930c63ba8c3090271ff440941d78792075aa1fd43f27c952b611b822d126d52ae11f857aa26b1dec89a5279a4f215daa54c7730d821a42a53d4a706ce0db449154a792d60dcc48e54a5829a43c2a40c2ed29020e7a20dc0490835021e0168086a94708f49f84fdd886e3f72a50c49924e1527e09184e8a93b0ec4541549b9d2210e4750538b8d1e4e2a618c769186152667c18f89086a3df2a4bc46f08fa3a6292ec54524b921367c68e7108fe3dfa21fc84d087d0cb60b1832ca92b173c218549388e63bb29f5c77527d5524600c8430a91f30ac1b98a16980b1b043618c04a91b08fc11982391335522e7d28f93087637d2a37c58b28dd52266198a93076e3052a43ca09045a2a42353c1650d4d100634e84009f6b3ed42e7844ea8df1634333523b84620eeca37923b03a5521604e809b045103be007801101dd5036360840d281a13eaa41c0a70451520610b834888031004277547f88763682a3ec011054151ee3b485410aed405680a872083af1bb429f81af03ad510635787732881186630c829ea8f321dc417530b8d82059498586e2811f00dc04754778a8623a2268c55109a151d69108ab88d9309ac3645473874a2ae2a38c40d0af649e48e7544d849a12ac32c865b0ea61d84938944d0b0151be11883bb07c951b606a8b3a8f9f16542cb866683af075c3e790e0907f20fc961546b86920d1c0bb827aa7470e749d1839ea8d306fc15053f98eda04d42a293f8a8cf1b048e24b6d8ee21abc3168b6d0db9519610b900aa8c712f49615461883a141a0afc03502bd517e307863ca8bb06e4176839ea8b727c437054598eb61d4c3318732a7f308b42bb888d11161efc3e493f903115106a208576a8af171c2fc46638c1e18fa32fc6630cbd515652f83c3173d4ede7d193b71f3141ce1e48a5289a313449c65039a0724d4a660cf8b20e63df2353c237026a0eec660440188021a9c2cc545383c6032aa28c35b2785513e37a81b30a2d3b9e2f485ef158d133626690d88dcb3bf47738e3c8dc31b9439f86e0a89b1d849d8842921b2136c96b54478eda511aa25c0ef0451510e3578773288551261198936a26b08fc1dd9134a88f15042b9544582e24a129eac6c30ee64f52a21c5732883223444588cd115a1b7ca1fc74521c1427e84f8574a87b1204743543ba3b2489490d435d82c60d728eac16523a9497692e8720a87323344569424a7930dcc9e4540b817a502aa12c6af284950de1e18a5c888317bc22051ad8aa646b2a1ac0bd026a18cc2a381db0f9e1c92a19c773078e18cc35785410e4950c63b9857aa85f02e452a542d80360064077541ba436)) (q (ReplayFast.packedGroup 6 0x3d9267dc4811ecd33a62408f670b7633a49718dde99d30a9421984e1022a11e467d80451eda3d84674846b08d21704287848b082e4be47424cfb854a110c7af4ce988923da266cc23b077e02dc8db4ccb8d82549a65cc3c90d5e1c9264bc361277907660d683b703b1323611985390af248fc28b4b5586b248b2195c4e103e1089611290cb04d908961958cfb044a32e464680af16aa35d48f98ce907b2084c10d8d2b03da0a9c0e5838b14a10cae1128403192e3364277422596aa35d499d8c8d16aa35d48f98ce91a560a9c6658cfb07160bd411083d9044a084c10d83db06420caa646cb551aea45046464b55a5ce562a195cb550656344aac5c47f19192e9e5d38886a43b15b490e55698a82452aaa7c6a105f94c7e3b5931e8c77163c31d5483817a33129cec4f3273a13baa02c2c504f54fde12181f081f700bcab440f581ea07f407d53a58ee220ac41688cd116a54fc37147b187a6058c3d85345842608840d046298d5a18a438d5305842e0e7a970c76f035e14fc66252758a6a114c28c42f18d9a0d2c1a682f1070d14662bb923f0a31426e06b909aa4b70a0414286e2a31f1bf48605039817a18cc1594f3584f209dc2c993a49a9b0f1c8b74d49a972450a6a3cfb305563cd2188c3b10621350614e80a3290534f61b890829a430ddc9974d058eee4d14aa14cf58eee42fcaa148dd8ed209ac46e4317862e0e1a672c5eb0515062e0c582e9846e496a08cc11905d1335e2d285a10b4e4002658c5a915de18ea641c37127ed319e2c690b095df164c2c685f88bef164c2c685f695db17aca884acfa4e649bc9974a778eea059481c95488f1f48bc0f642a5807a16ec204426f8f1e09ba136c3d704da33d417a8a771a0a0cac1ec83db054a2bb45778d41156d29de1ee83d705a604241368cf5260a32c46908acf0426086c64181ed039629dc1c58ce523e634f46a44a7785ea0f641ed8a3904d629da136c26d24ea3412567c3dd07ae2b3c9708c66959f0bd41ec83dd07ae2b3c66b8acc959f0bd41ee83d705aa1a1c6a38285159e2acc6a0c3a71a41335e14282d50d0e351a152c2f505020a0c633939f1a8d09b617a83d907b6335c1368c97199635041528d4d19620fe408a8027061a463c633933d1a925014690518f84ae010c0c2918ea80b0f641ed8cd7192e332c6a08d4d052632c269ec3d921c6332469e8479190517c62e185f0a78708dc11d892aa6d31dccaa748c982de0f6c3b391bb069a0de41cb93688d231dcc2f7835f04d64f0c34888c903f65012ac4c03b205d561e12c80930f151e7e09d879f00f550e62d4867f0c7922f63b78367117a20aca1c88289d0b1a34264480b9376291c09a8ae886230d5416f86ef0d5e3a144058310ab0b09340d14e85901e206474255838376091c2a681f0a30308cc8c055818b9610a2ab7c02d2add55fe0528468aafb05c4abdc24103410c7618e839ea4cf499c38f55798bd235ba948ca9d142a04d45ee51ed8b6218ea81dc377218523960e18707073d0f9e472883107cd322664486dc87ff0ffc2d892908e070d8481d43e5a3da0f92298c1c30a611bfe37f87030b31130e2d384c2a523184c2cc4cb5a52232d233cc6790ecd55de2b385630132183422f55758ace158c2b2856118a210746255573814200d406355718142031a8aac4db1ac1130e20291550985022e018808a89871a342b18565098555be050801caadb21b4262556ba5f21312209c5670aca104a262c5630aca0454262556982460072876c04508290ba634982e880fb01f487653138b86010c41a9313204e4a0a923d411248e13eaab3c7150b4618d28e1c0dd23855596018804f01114d9611a806f26c9359e0558d66aabb016caae4f379e6e3cf421c8dc8aac73a1c74884351d4150be05d942eaac3250c03889a8aabf27a4037896caabb175c216555b80ea01cc48e55598b2616342fe5557947a01bc4ce555595f227f603789fcaaa71a8c34f87669197232c87051a98d321a5c3b3515d845e0f2c05b81d88e0b422c382861f0741055e11d91a8828f051c0ab80ea9a2b03748ae4d139a2a344c11455518ca609ac460554f905e2244962554d87d2081441587bf2501552e30a90baa32b08ec8ca55498d821b8aaa3c23b00de46568ca80f8a8270594a095545a2ea423a940c2352501550e3bb92c4aa831dc4962888d111e233445a86db2a7f1d24339553d86e6420aa9dc5a7110e1a3c88f553986e22dbaa9bc5d30ecd54be06e952e9fbb4e6c2fb414b9f9a3f747124141829605041ee80eb045206dc8f355358bd22ba2a99d0e3059147f68fe834c882313cc20884eaaa6308ec1f347f78c9e0af43fb94beaa5f193c33887f7057952fe3b894beaa5b0a44a8a51c38ca648648e182bca81b19343b885e90ce622cc45c8875281954ae8ca80f6aa53232c38e419f82de067aa06c8652819549e2f486e2aa4b0ee41e38c2caa4719348cd51b7a36e03eaa90c14f03e1325686182da968b2d1464a8b52aa3f014404453e9a7d20fa29fdc22f079602dc9fd551d8c36119246ec5ef11b917d62ad87388be717cc2fa80cca9831dc4a6053f382f649cc827926f27e5546e2ad95198d761ce2a8bc775047e483aa8ad2172432470e43287fe827f02c46b841398ef2470c1f14005827e001409c55138b52164c2fc551188a619343b5862d0a76) (ReplayFast.packedGroup 6 0x54de0d782330a314c6698c8416899304542644801900223528d1c53b0c9a468aa14c76b0c5a49f2699c2332851099e18a8d3304cd03ce06b816500e24f4c07953278a9216041079284a2cb1504acc5047846a01c48b294be908f211c02445cf8b9e54da21fd047264d05063b9823900ea10fa00ac015028103ee00a80faaadf0054ab746ff802a1bfa3c7c0150f1d429e00a90a6a45f00549174147802a051a8e8c01523a117ce00a85f28caf005432b465f802a197a040c0150101037e00a80de85df005417751e7802a479a0a2c0150289447600a911c819b00540665021802a408280fc015203d05d600a8174803b005400e4599802a1662b0ec53b0c9a18b43b586ed2346238c38d561b8a9a4bf2b0cc6a30a3a1352ae4c21b2b914976119925c8803163c20052358ed648d2819c53b2065528e36194a299971dc466552fb84724bea989c28126251cc637d873082af035c0ab46a78eea1a9aa55c77b295548b61bd922c80fb05b403e53c3847e4f0a204c443081103ae00a80ea808f158c02350b987a642e2a12c769284949763b6925c880316542005435878e50d2968c23925a13ed611c8fb48d4f0dcc35347d784b21f5a74dc22d1d354a4e1b09292a8a31dd4a2853e786da4f9a928c75906993e060fa81f31f02494446b551588a65452901c777240548263bf9208a323464485282bcac2f1e0c83d519f837615448cf552184825482915c245245558562f58672ac27035c8ca56118a6652c2b07c23b2979490e92188d0a30f0dc42f59186ac1b053c1c3554786de551a8d5c4532355582e3c3907aac13083c1f856078f0a0fc2b02c23500de061a330c66105911c963ba91948e471c9439e8722ac070ddc82055a78eb21d44ad3839ea7a7103442e887309221d249e956018e724504a585407802a0404a0355ff873e0e6c30e8c78abfb0afc16a55fb93da18bc4f755f983d657de05091c6abeb469c974d2e9237500ce01980889bc303148e3802d25ad37762ae84108d2737746f086931c3925fe1198231045e25faaf9c0ed01ca0b4aaf8c2d10709461e3bc9186abdf57bc6f684391f2d57be21b84351bf157b62d38404a40708f4901520f8ef6483a8efd28100e2477aaf5c0cf093957a6432921aa90702ec07b4fc5849e0fc27a0c75b0e69225e21d8f408dd7092c45246e98dd61ba444b46df8d860d6c36f4fa38eb21cd274ecfcf1d1611dc7e04e8f835e14f41df94828f3b1e7474e8fc508f23a3a7c8cf911f463e642378faaabcf1dc42f48702abcb08dca5e5241847a4b9c05d9240973304d45cc518b847a462c97354a38bde0d7ca5155e38e8e123aaf0c4330975577e3b9934aa62b167c98a8892861709c405c830b11d1502e1e2940a99eb08f467a55dd847251eaaedc64f298151c63299470aa1f1e1482051a390ca2094229950f234503ce3d280f2abb31d3c1f855d78372566a364c3530d914b861e192e0abab09040f695d3842e068aae8c0e50939573e3b79194ab9b10348d655cb86fa430a819c45320651c7e376876f0e3d4a3e94792cc998b02dc66255c9843a1d9a86ac68305b51fb61c582eb0fda4352ae3c1b907354c167cd84351f494aae006885708bd3f1e95593051f7a11e47434e959f8e3a547de84771d0d4c162389304ab8b11cc7504e9588de11f474a530588fe3a52709c2ed068e0d143ac93049c0739341568f188b8b380c70984711c4501262e28048ab870f7c16d55c1a16e07d2adfc7590e6556f632794c4ab7714d4a1d55b9847a03daadbd21b10bf114c42f8859090d56d611e9287a50e15da46dc3b511b556ce326863122d1456e3b8915aab6319144478576a2b7035c32685eb22b556be3269168ab5b0cf413e55ab847a45a2ad4c24b06f62292ad3c20d07e1569612288a4a6cb1dc42f59364a44b1934a5a51aba356489445b41d981720762ad1c88f0c8a4b1aad0c1710a1123663bf88d8ab3f085c10781f09f6f3f3c70284391f6d1cee076873aab3b09040a681f0ab3709140f855998c5a45a2a44d4592911565e1209296ab2b0dd41b88a0cab2716c431f55918e5a1ca43b35015876e4052ac7c4931b094ec625293b0a5d3174c36992e8a40348048d646918d861a428c0c1ad0a860ecc05e9180887f17bc21f558d8a8a08cc8a547098a3a1c22307c60f0c221d9a959c16306c24aca9cbc0dd0ca64e5aa25d4852895562e1b68adea7f30f249fc493d877e24f2ab2c72b0e5a13caa56d545137552265628abb146220cc5644a89a91252b454483c3184152b61d494aca60f163498353c7a78e3fdaaa2c36d15d1050612081410345549e26784eea8631b4c1c14d1d8f023472a17c55d0a3613ba4a2c94906b62512005c38b00160a5a8f6c72f23d932360d78c8ca85318c42a1916881b7035c06d53bd86be2efa97dc5ed25f31ddcaa252e7847a50c2897c16f0fd500168978004a47f48fc973893f00ea2462973c07300e2269291fcabd12be01bc4e3523d8da650a2916c24b033d46de91e8302a04b1a1c81250b18b5e42c2812c5af22113d7ea17895e99d333a423f8f5a9d0b0434ab240ab8156187c1504ddf814a125c23345218a4254726bac6870bfd33a66748ecd0902138c7b344099a02124c2048d2b801e004497d842c99d333a4008902499d30a94674858d080e098a67dc493085933a66748cfb09ae)))) (q (q (q (ReplayFast.packedGroup 6 0x497a3cfc0472c6d173e02385ce8ecf011ca824679808e19e23b1c04727991d76023944a8c1f011c3074755808e565a362c0472b21005602380148d43011c6a0469b808e553a33dc04711911836023935e8ba3011c7ee4587808e52122c1c0472aa515b602391a88ad7011c8b64197808e065a2b4c0472735136e023867a88b7011c8304417808e1a821a0c047252d049e02381268453011c1a04227808e4432111c047118d087602385d08043011c0104215808e1d9a0d4c047045104fe0239553278902c62ad86bb2c01024e02380550859011e0238433082d011e22d80b10126089c1118215043a105c223844d1aa635c42d080471ac606a48968137106a409c2c3813f1a1a344c141836100910c960819348808f105c058844d1ae2111c6a98c5908b6017404983251ada15a42b6856b097a136426d93551afa32f467e802b026e160c41a883d1072200c3dd88ab0db2011c2af8887255e058c1168c51107e06322c3c45b025e161620192568b07116c1928d6d09b24d546be826719f912fe25f86c509f115be13591c288b7351405885690ade112c9c144179a3602c21fcc58f0bf1099e2d38cc681631a6c05882270446085410e8d1281631d8c34d875504ce088c10a80b106960fe2058c69b016240949be8d7087f30fc44d542678d36088c10a81a6816331c434d82270446085410e8d13064a35b426c8d63016235c41928d6d09c218342728c5d0d36024c1338043050232f48c881150f3d099e34d83251ada13942708c5d016235c4306826707f2024c2b5856f197a464466a8115220a011409d85870b0a160c2d287b31af240f4434878b266e105c264845b1aad02c634d82670162089c1118215043a31c446793131a251d0618a90d08d37432c6a2869b228232442b7856b266e11cc6ab469b9b061d0410a90b1043a07b41928d6d0eba1d542b4856b0d351d062b5856f2156432c6a28d7908e2355a34dc7330ab91a2e2d7867f15de18fa306c433267254ec6a945b993a24f9c5af4267864a35b42708d44812734bc1928d6d0c1a024c26c935519fd024e3068c691a5e0bfc0498cff1a1a317c65b8d71027e099c1328cf684cf1d8c1118269069a0a14b1d8c69216234bc652802305fe10ec467883d0f4601ec0bf838281270bfc774875d043a1a6c1d0860d05fe099c13281a9004e1a2c6b885b91ad233bc63b8d4f07f2045412c80932c7645ec467468b85fe3f42133c2ff1fa21d7410e869b0742183417f82651ae24e5463482ff0b7235a464f8cef18ee353c1fc8037219e233c1338d8b106a33748138511050a4a0c345832905ed16e617f85b90e811a6e30682ff249a3194147869b193e0bfc13284731a9d183665b81a9061e18346408c6585fe4342306c56b0ada31a48588ca9215e32dc0d4830f1a52045434683f91ae2167c9ca82ff004e33c46718259012618343ea87972c76319413292491a4611fc69c460d8ad615bc305860d1a724cdc6934cf1996e06a418782ff19e209946914cf1996e06a4187935708e6349a654cd2f19e60c3c6524c6998d20bfc6788d1f1a060c3c654911703511fa63f484049a63006c1514cf198d234bc678869d05fe1d8c1118cb7027e09a41a58d308e834b6c3a04d2f85fe34bc1828ee9035131a66348cb785fe3ba2659c00f04f531a617f8d71196e06a4186900d027e33541328d4f086a04dc41e87a31fa20d3c6348cb318ed40361a78763044609a41a58cb70eaa08540d183f12019437e98988ce9a97446c13e4d3185f2004c86f4cc78612448a659c287004601ec6988d4a98d3347c663818518ed3176634802b004a3172634ccb3004631a29e0c10d278146461138223042a08748c8553b98e210dc6a250b1a16232da99cc56d0ade5602002c02b00092d365a68b4f0a6e2d4a969c3092a7546466898c71030a32f26aec0dd0ca646426a5c04319a934fe080802d26460222643c017011130be0b292d28c43165c2c7863e864b0c943108d5708ee30ba192c3250c434ce4b1c43258c4215a42b78325190d18862b5856f0c4211946a58683190e357498d8d3eac77010c0228cd49a971a0c2b7856b0c4211942378475190e4c6c6a54c9b8d5e2cc2310c6830c411d9600793228c431d943ae96390c42321c64d8d3f1aba11bc6a54d3f88f611d469f4c9b8072163482584af1fe1321e6438c9b08ee3572643c48108ea321ab1cc56b0ade42ac6bc8481192158261a5834d06f20bea079c23501e5569e2a093808fa706bc2b180d70fa640caa40d1d910f62224a23468186ee569ca4083490e9e582233cc6810cf154160088017014e02140ce9504ac6f00b492f56358d1e168c38a860b0d6222fc14a8803001514c60e1870726620e7c05581f70a612fae2a0853b17d555a6319823d2ad14a2605b9288ac67150487e56318eee19cab17c62d07f9500629f940083b308bc2a381d8a7cb1b041b693e4ac5b058c0b28846a2bb1f248ae53fba03e068202ac05900a94c2629f93faa12b02e484a51eb8ed61abc1b3871d23d64c22b15c0b717894d463c09350a4a35174176902124a158a6979846b0c361cdab13c895106254f226fc2450f0206ec80e855309bd589628b962389824c5a929c37924a558861df90fcac3f090410b81ed017e030480f55998aa206eca90546589964a142a79464a80306bc8a993fd2801) (ReplayFast.packedGroup 6 0x58061ba8371140957c67cb8edf1f62099c7ab55ef8b3e1e8278bcded050a3c5aad6c217015a4082aa9d33b14d20f0453a4f758a6a150c5214cf38a82554a0dec3a1037a33cc1ce4f2d9eea39bc1538f2cab2f156c0fa49f993be09ac4fc559184d63452ac0cb290a7a2912aa9c54714890e663418398a01f0dac80744218d9e1082807c37506e2279a6aec26b1ab934661ec81a880ab403c02a4a37946e0d6c51d47db8b861f6c68c554f8ea254ee1a5834d062a0e1a831c00f002e418c131547d8b16164ca3e8262aa13008409384ee9e0f0a14783550585563cca9aacd2f03724d529afd021203e0e123d0c2850f4132ce130825f0b1632ca54ac42300392a2e30e829e95034d7c5458a81076a2a5272ac2a91ca953d637d87390ab60712a71c61d042952961b88a08a9372c04a8b8b14a8d7114c2b7545fa8fe39de8048e76a72b2cc48448b0c873312bc2548109059e1a1c168867d0d12432c9ca839904c2097c2c6801128a711a47e34399821e03fc08681090732514ca2f946aa9031b4c0bd9480a8d7432c7e38c7b266251aca598fa71e620aac73c546ba1524ed2a2fd031216e00ec18d82630b1651ac3ac8d0b073a4d5479b5453a196409a1ccd0cb28be05ec369839928a65574a40c34b062a48f21ccc3991941517e865842b27b14e56168810909524e54a2f903107020c8ca404d2ba9363eca680cd011a56098a728ceab1b4e0a147284e45855a0aa4a428d91050a3912804c4792011526e7cc8ee104ce3d62a49cf991bf610ec7d75485855a0aa472c442b885210ac987c58b261d52068658fc718f613bc28d9508a8ff3c6c6fd82851f5d517e086944aa8a73a0c44b82ab1b95512e0d293c58076055412f5395a72a0b4408495f127894f36130825f0b1a00442344c7b88ca31ec23353c593563de67968f8b055639ba733cf791cce11fc7b85395a196043c344867d01fe04341678ca124964e549e2831506460c849e653d99d06372c1568d62a79b0f6486b92d7073e1c1c09f84eea78b53d492553958952047c86582d1021257c49ca439987b605ec36981a9073208529dec9a906ce26ba9d4caeb06da26f202ac05506e24ef29cdc54327014e564d58e6ca7070e64ae445038a0613ba9bed61909dd4d9e2e486d495170e9c1e08a8aa6bf0efc1e583b3182d4d569aa8c2d076a303a9abc77d0e654d561e083a718394cee1dc83c5078e2a5299cc6370c720334366531d843e08440d14ef59dea2622989c0a7054516a62d4863ea5b72bec3778b30a5931dc43714c578ee61da462b52a78142127294bc56d0b0613ba941c54313413f9e2378fe6a4cf049c26a50a7817e429a1d1c7070745497e2d893070c7949662c58430a4af011c2185249826a075a8e9c239288146a661686af17954646398846aa2f73a8436c8ea48f7315b43dc516d808e10ba749c05704ed1b3636682149d073a0ca71843b1d2544ce12f826100224d8a891ce231f9610ec7fb47dd84be098400787dc82bf4c740af511f8a8a4d9a88cc21d04f93a0e7418e8b0872366288bc33d0429443619d81a89deb3bd44b64fbf8d860d547df45d98ed24c22210c4210bb1433ea4d8da0a01b00dc7f84ef5927226349fc89249de312842c84eed8a825202771d00d1c453a267448da09b7b3c0c776843b1b793906a498ef49c7738e472084711c7536d631992a6885b173c21646d18da23bac6dd84371de11b46368843b086a36d2368cdb308723b8a366c6d10d9a1662866c0c702fa161a858c61b042941c62cb86d49fbf163485d46158c2a166263ccc790b1a42126a9ce7d1aa639d260acd0928bd141602c850495272a4c1d98c149e6f3dd47d286d91f51383e12081ec9ba7447c09e4dcb9fbe446470484351c1d225e79b8dd3112e372a6e9c435086e374a830c0bd017624e27c7c0b71519358eaf78d631f1d36fe750947f1d0d35f66df8f171e1a3ad46be8f1c8c87183c3628642a06f1b543075027823e3f1a0a3c219042207b40a3933aa04b4234467493d8baa56b249bc93d126d40360c28efc9fbb061476d4f9d84d20bd420b83430c1e16626c5c09d28a50bbe369817b0b0e0bba6bec02518bd35e610c821103e134be6b88d2f151935c61e083bf154126060f481e3035124f61e0893c926f24dc1e589809adb4ea41df83c1149135a601c8ff09ac73e7421d8dee9aaf090481b4d538876365a6a7c72b0ad9351624e84b89a8316cc31f4d398072031a697c3cb185934a60ce81950b0d349e0ce819503511e8602185c30f41348e2c380c69a3f48bc0d44105820a03f40d44d1b835e1bb49334d13a03e41c2681d3d916860d6c5a34cff8032135267ec6ff0a5533de092817c814b02a4052819699e7105c17c4cf18a52186c2364cd599aa2562677c155064d338e37d81c499bb06a40dfc1bf037a0072282c50524b133565a78b4329462d22663c3db02de06a265ed62727c532a60a1815101d53296037823506de474cb074c9f86f25292340c2ed0d0132463bf854b0b0132061268c7782e2068a638c0eb059131a615f80aa80af015c02981a882e74b240b984d498cb169c899455f8612157a62fc887219a57b262ec6fd0e69316605381a883bb08c41b281dc98a3091489348c991922e0c3168b84919318c43198c48918f111c2864055a01e2b6c1ad8ade808f011c02a483f808e)) (q (ReplayFast.packedGroup 6 0xe7253cc35f14f137966f2847f1bd54296852950b07860ea457f50a59492543451d43e58ede0f92841c7690d5e1b72292c5250ab941ce5eb903317a140269b382149f0705d42854de3848615440f94b458a822d12208c4111b3a11c46d3441188fe11cc70b412789d6049c2084b8fa6fa13ca5b9ca6b17960f0c5f04b458eda4524a2348dd8eda4b5245ecb6f06b62d62400c6d324e11e461de8ac88c7318e43be911d019a48723bdcf891f061e34a4c843925c6379a298c6cb172912c65a9877b168d12be5b18b4486c71bf41b144a99bc641cc5bc4399876e49721c6c237077a22f21a8c77d0e6d0b4601d831b04bd0b3e13c930f04ed067e5c0951716dd05e60548466818302fc060801c829b273c5ae8b9d1702237459e407d96821db403e414182f2429a03ecb3d166a26fc59c8075283d01de1cc82cf05a201dc03e8abb0282067c0a68ac9071a2dcc5c78ab5037251ca0cfc14107320b4403e8abb00ee0b3c4d283511592067c1c6ca3107520eec55c8ab50dfa1e4431b8362833f01f41cc835115920b4455d82cf156601dc25884a9158a2afc0cf8ab5074a0d9455c908324424984413419f87320b4403e8abb09622b14a9e807d07320d445648d0909522afc3be82d1157608dc0a083db059e2acc417882710ca428c0cf816515821b4c10a86fb24362b0a1a8c14107320b4403e8abb059e01dc1de83c307562ad45188ab9048606e417695ff254105061cc807d2c7601f41cc807705a22aec0a0814d15922adc1a88a3107520eec55c8ab50dfa0d6c3be86bb0e6a14cc9c0435180fa0e6403b82d11576050455b82cf156612a455f9009156a0e941a88ab9210614c441795e91585053612483bd07860eac55a8a31157205341ec81b92c3e42920a0c4b10281067e1cc82cf00fa2acc03b84a9157e485c97b828f071a51d20a0c39900fa2b1455b89a505a22aec1ac839900fa0b44040d517157501f6258868702820e6416782d1033e200403e816f168e0dac1248077095e2dbc2f78f890102294c9a3810103364b62040c16f010101f65a3836b166e2d5c1c0826b00fa09dc78a4b8f849203fc6634b7382de501c64f48018732067c1688b75059e2cdc0a08249095e2dbc3488b57021a05bc1bc81a68f230bb4a3443638d764d5a0cfc0770732067c1b883632a2e2e3a1b1c19f06e20504124807707320d8ca8b816f169e0e945b480ff0681067e257819f0282092403b82d1073234244008b7302aa0434a8b879129ad2dce5c08a8714ba116c11883710eea17bc35f93e8900312bc0a0824907320b4416784a9029a501c3c894d716e6545c59e8b5d171217bc135945110023452930c28f2991067e03b8399033e49846aec3712a2d067e0a0807705a20e640cf8371029e566493c93811ab949e62998b4d27ee06e45b1419f8282092403b839905a20b3ca03814d2c3e1e44a6b9517167a2e740cf83ab16d206e4852c105224d02060a7808120cd40261249407029a587c0d04081820202047074363895201dc16783992012545c1b18357168540265a783a516d214c4a354b7397022ce45ac8b7b210609ac852477b878629320c5c6fd26ad0506343839905a20b3c0a084a9095e12c40c589c5166e2dbc5b88b750ee62dca0c5c10d096212bc0a0839905a2062c3bd92792011424e37d8214a013273c4ca85432c724e023bdd637170229542a194f883171a2408684b10d0612bc254814107320b44167818b212640243bd927986de01d42f78de88ef726fc4e789c9139a1dec11f921b0a6a49e2804d63717022dfc29a94f88317043c08484b1095e01dc1688399201258e4a1b807503154026b1b8b812b4e2e125b9c23928e24f845b98889278a4022a1bd517139d4f16134826b265e2d5a89cc54113a5204e135881325752e3e5a783bb14b9050603b82d107320d3c1c28387095212bc258810d021219f40878b8f0da605049e289c516de2dd452985ef00ea44e40979106a78b545c4e78b81150e01d422d818a828352c429992730ab653e42059619031627140a08b748317545c0c54b8f85a20b3c1cc8b8f138a2cdc5b88b6f16ea2dcc3b9823928e12e3ea8b8b8ea4c350dc5ce418b939e062c5ce4b8f859e0e6459e89cf171e49843ba82370d820fa44158827119a428c92d8d1509522e22930c9cf171e1dd411b816524c1062e1e1876f075629740c58b69025e449a804d0a31a293c4e5c283c314a9378e1de83bb14c135765ce83bd169d067e1ed82f504d62d7203bc077073258ec1cc82d100ee422455d40778d0e4024124810d1aba0e64168807729ae4f140cf40779aba0434865900902fe0b3c0788de31eee3dc4142802508763c4c9378f73008a01dc3d1883d119d4026343810d095e357486582d1059e0e6425486830212399c804963796de0dbc4e35009a012358a6aec2d1059e0e6425484af0962043408786872c6e35740b79346ac6f1a1c084810d09621a0c257834f05a20e64b1b85ef1cfa37e47d784812c3105463ba83e2828705440a1801ca01349bca3f90cb1a0240246a94d5d9aba432ca454d5d96de2ce45ac8b811aba2dea852d0a51a2958ee2588ac4ac730dc41ba89c49027204c68a421d85ea0872b1bcb6f27a22e02a35cb3d158a2d745c4946b1729589e5c28b6f14aa4b845bf5619ac324e044e78075158958664e280751575) (ReplayFast.packedGroup 6 0x3d1c1538fa69e630ab41558f30a767395c75182a91cf14c8e7118da10556373a92fc0ed0591488648b83731291456e1b08af085df01dc3c294b882bb432c6669085006e162c991827d02ba0bbc27981e904a9363e4c480b7153927ae4f58d8f050e0a047274f3589de456c279429f806e01dc33e8689201a032406390410136497a14ec2bf1e6a0b4c340829f24420a72778cef1089d27ce1af89f2a4bf0b24169415d82b6057412a82eea4a316d46c45241914a08348734f35857e3cd28adc4ff2941442e10a85cf0da9416600b81c500ad35a60848d689c9317ac50b4ae3821212ea4f5ce711b2a0a14724427fa21657f415f868120c609fa17ec12505f9275616d89d505a52796037823522b5275607f82c8935318bc3b59308844f41644d4807715c6089c928900f06d60b3448e89eb24822752113cae31352089c4dc877300ee245c11e84a10af627944d94ae3935201dc113925106ea12841b68ae712862b8c9f189e58176568a4d4d059044e4ecc4d490cb04be49341308ee926e6113c007858b0b6a494480789e5278e4ea492f95fa935326a41ba9250a7674ecc4d4525f8f02497a9d4c2cb09462b3c218535fab4a0b6a92fc2610b6a163c12f8013249a432c277873109aa3bfe20e84b893534944a56925f15ce4d7c926900f2b4a28d43c089a915ce52b49d483b307e22b741278c5d1a3a250c2998623016e352438c86d9030a3a940af8efea7533ba479b535fa95a4ea4926862f26be54343208ffaaa1b1b6438b94baa6bf3cdc6588fa6a4bf4944807935f24be56944c983c5249a54341868fa8aa1b54349b98efeaa1b1b6412f8ee900763bea92fd3a9078e18bc3578fa924be3e9aa85d5a5132552e682080c8a94b0a4457d543385962acc3279164a6ef52e4aa1509fa97215e270fc63317e92b2e0648d94844f416411385331c3e427c5738ae113521dcc11c8577111e225432288312a7a2b7c565807726ed2b2e4d48ae704722b842ff8ae929323884a6080710c9e250c1658acaa13f387c113853324a2403ca52807706da26e448b8773258a222c44788ad0c8a50cc9d495a513260f1405b909f040656e2a52d2510fd6387c92685ff26be26ec2f48ff9061a4dcc77d535f86da494270fd3b324a21fac2f78e1f00ee556c9af4e1f8fd617bc80785ff1c42387caad53b386d649429bbc943059a01c480d8acaa0b3416492847eba94a0dd41b589e88a13413c80c85070a1217543f54227a49a089a9afc6871c414986317866ea4a31e3413050698c9e52d282cd05906ea0dac4e04e1f85020b2c6598f229bbb049417d4d0d8d0e0b6a685c6312765336e6d08e1f0902388a113d0cb20d2097a085cda11bea0a9c6e7408b806234348188d1721963f44169858f07ba0e14685808d19b6022c9bb810b290244a41134d0b821a0e141698fd1062a345c2c690cb206200c499e907d21ea0b6c87c926126be03ac25594811a1647f415188e524a23772a5bc4ad09560b6a933c55d24ce13c2672c4ef0a3613ca16acce5185a0f2454642d385aa0b4a8a5d51716ed42962f58c2a99cb0ef41dd8aa0951330b46148537184d234685285eb1511079e1da914a83c300bc0f381e1107d1f9667285eb0fca234496442d580ee0b52a12c2c90cca5252898c0bd056114560d78514841f085c107512989e650942774adb8b1644a24f2c9e515b60d844d44deb805644c2092c1251bd52a4ea5b8a9329bd53f603b86c50c815326952875927254326864856893cb0dd44f254738bde51caa52cae106da26c2720cabd0bd62e0a71dce3b1c8211e423f8ee4a73b185c232535d89de13cc9ce851b26b9346609481251a320bdaa4cd49915c217ac5ef54998bde54d2a12c51f09a942c630b846a8c7713cc2aa863b27ad416682c89a4a1271e0484946178c2e42c284bd0970f021c9c2b453bd919a22b4a12500fa01e4ef41b9958a825b0f2c1df8bd68243048409649e586be2792788c5572961391e7238ce91e2151d62a18aa0a8e717a458545f78e8e47c22d4c5f70b5151c67898b6e8d9b0f6c366546991ca359a362cd090d8951662a981f4a86f544c2d44c83990626ec1b98b0aa85350dc4e2541f8396317a1fcc59507f1478e10981ec9eef193c8f14f738bd217bc5234399948e2ccc597839915f93dc67b98f77086a3dc2a03d60129f94fce2d8872b0c1e18fa8eac77523a94fb636986c48c77165c31d53d789e613bc2a484d49f933f94ae28fc8a78b1dbcb09420f841e07b29d8c3bf2c554df629c9536a3ab0dcc8ea536782de58229a3c3072c694cee0ad960ca61f12ac9d852ab8c624f5a254d33b0951305603b8c1498bf00ac62f50398a7650a236fc7750dbd29de1e590388e030dcc53b44018b2e1002179c70105e5315e3b88c56993f05bc64f4c5d8f02317210ec269043909be1fb92aa84af095c137430b8a860c2a95fc771257d45ae3b8916aa5ef1ddc3384cc5877e331296cc3752a89036e11e80da8c531dc43144cb98ed232e296ac6d327e549e614293eca4c30e1483e803121f24d7ca9d507d802241f2924d63928b11d9e0518766832f028c0538196a43b13bc279855109a9321e0088c8690df08b49244119993a21bc08c5149a43a452292ec78b262d48862c9801704f548761ba94a4a2932c241b989b8a14f157428f84ee9bd704a40d442f385e6))) (q (q (ReplayFast.packedGroup 6 0x18c4a0382ef2196372a214d55d08513386141810b04a2338425380771b86373e90386409b873de408f90cb1cd93386084828285df0a0c0858077095a17fa141c10b0506430cb0b82da85070bbc085828319c234362aa873899c31aec926428385060bbe08590c321a90a0e670810b2186370c1418d6d1e6d0a0e08590c305b6338406484a509560bbc14189ab2c02432c99f905d1a1a522a6e1d0b705df338408590c305b612ac0648dc305de432c141900f1356580419382ed1502522a141c10b21860b4c7bc82bf0505370e08590c305b6338406484ab1ada432ca4594071ccd0bbe67080c905de4932686c42b126e02ec7414ce18216430c6864cdb9d7638dc1558ee08a0b141424e4af18496581a25ac0770969088656a8b1d2a2a2ca2109c2130442069a372c27305a5199e55b83551569172633284b8863b2bc41aa8ae0853708448a6427f86e20dac5e5405582aa0152113c29b0591042ea25810a838708542b48666821709fc0e1810b044e492418e408181022b1218ec78d2196098c84282db1efa175c0088e6f094633042398d851f09089e13f81c30216089c18e8ac5134a2b1c2b087770b922af42f493e11f12388444493db247e1a04a6d82cb15722b245598acf0c9e519c56045c982162b144d2823904fe2b1c3bb8561044e1b949ed868115721724a6d82cb15922acc567864f15821b048e29232935b432c22748eb8cca1cec07695328dcb09fc3c685c929b6432c84286411981172613f810b158e269456281c3127e550c446888910ea2174865844f0816504c9818ac1083a2afa18ec27f0386042c14190cb0b92175c4d686e51c4248fc165831c8dcb17b472045d79bce3e247be843b1c8117260e190cb0506446c22785d7226e4ea413f810b044e1b944d68cdb0b9223ac67085eb1f9133868659085199a4c94064858f02b6487266dc375123126b61ba89d08dcb070c14190cb089e175c88d827f0f1a3df48428e6f1dfe23ac83a45c9881610742f58375139e426c4e44591888649ca13fc10b04fe49243c690cb210a3df4737868320d90a0656289a5197a2aea13fc0770386042c166827f247e379c140828321960c769378e0d06ea271a140d23f158a269449f942715664f8c06a914484ff1e1482082cd00ee070c08590cb089e49bc1418ac5134a509c5598a310ee6113c250840b157e150c9cb41c384fe50dc0e1427f8cfe070e6ba902f00221a1c222827f09460b6c16b80ed0e7619942d79589210e432c112810b044e44242fc8aef0592172423590e321261c1c62881c3063a50bc1408cc10dca061466d4281939e44e4802427f8d0e40bc008908721962bbca29415da7b60d7c4e141478ad21662085d0cb19c209fc140815d044e051c14e89ad044a042c7968dc31d1201ac2da8287001e004401d8c151b9e26c4227913709461904ac7859127da3a524d6c15d2bc226b2744cdbf2916042c6e182a708763cea4d6c15d05b6089c0a3829d19c209fc140810b00d6003c01d8f2d1b860a1c6e789bb137226c43b891370d0226b432091812a15373e7968e890215370e7508fa5054e3d120a3cce104fe0a040ae82271b9e051c78a84331c1a03fc6e182d313564cbc709842929fe27544f993870b1646c2214d32f08524e242e9834a9e2b051c113815d050209fc6708dcf1e2a16d460a8dc313a93c566e189ab280e4cbc709844f270e128c6c4801724b13b069128a3e828f057416b82db050209fc6708dcf0b6a051c452821113e7362433182c8828f09fc035803b0b6a057416b8281050633849b8863d02161984076814713e63a267448fdd030a0a9c7604e03817a02ec4984dcf9bce3e247378f151efa01e415a82d705a6370ea6d864099c304240ae827f05b61904ad28ca684ff089c13f8dc3050209fc8658cc119c23fdc7118fcb21be3c92670d0cb04fe3304670815d1b9e0b2c3188c829b9f3384113828104fe0bbc0ae82d329b6342a670c227050209fc0ae82d7056a33846e1c29d1e6133868658f8b1c0633846e1843b1b9d3e2e7fb8e231f963a8c7928079817601e2701d4cf19c2380c6e18ee38c6249e26e7ce87055a3e4a6e1cda1055a37d2670cea1055a3e924f9c9b9122e264c4d992e7016e568a177c283053a4c8c7bc828713e64eca141c28329a509fe084822702ba0a0413f82db210a1e346668ce1278d09fe842878d0b160a0c13f93b305de0a1c6e782a91be90bbe7a282a91f490a0e14182ef1b85338606495a51a150a060ae943702ba17fc865902f0022421c57782810946514a140c15d15de421c81780110b5e17e47c585c922125624a2b90cb05b63cc41518c51050241ac7d38ee31dfa3384751506b850205741128fc71a16424c6b34e4d8d525502140ce4d20d60ab471182811e4941ae6fa82811e3139366d082811c993e2e737906b1f153c8e332925e93e73a841558f4482bb1a0c0ae428385060a0471042ef850e0a04791415d82ba1a1c11382ef1e62432c66089f3224736fc89182ad291527cea0382cd19421a044f9915b136127ce1ba89f285df057479886872196113c0ae829fa5da3f1a0aec687219601dc1128227210a162c3c6829f05de5284a038e0d02ba469aa50c0770f0a0b3482092ef04f50bbe113829f0d0e432c03b822505de057477853b39fee0a1c7114f4780ee0322798d3b31e62) (ReplayFast.packedGroup 6 0x1da438d4beb97d614d45f74d959b2a2b9a7d6d38917a533ce67991eb14913d5676e8f551f5929c62a0854714e14d1e2ae851d221547ae2a18b30832f065c0a24ca98aa252c2108c211043e32a40d151d387b647aa8afc36d23a50bbe97782ee9ccf047c7334de38376378a5b1c2a9268d1a8e3bb915e82b305645b146118c221a8a849c57118ad089e1eb909281cf039c1134cf1815233c29c2c53311ad4ce637e94f4a2af08bc8ab531987ea4c628f5c77d267134062498d009a3714fc68d514b847253123e9c22f0fa541a605096289e270ef48f54bfd97fa53b26b8cd711e25325664a857a967741a49128b3aa15b085c10f90ac982f452c5cd43af875e2ae2306c3d71e8231743c0860c82b30ee41d683c7182d05260ac81490039495e9a29256a48343ac16d49f3a70a27ca7cec0bd017624ea4f9c64113e6467416d49f3a86e27cc8d7930d0c4219042da90cb267a033416d83d70f020ddc7ce4395872a08524f9d1af064e16d4035801305b63624331930d0c820f5c3c09241114a1a6c10889f305ad4ee63bf94ae95bb28d455a83b315b9495e86b844f25ae495a7cec44f0972126420e910a93e73e744f94c95847232529d9c0bb12694ea603f878e945314d451453a181064e5e03f801ca71308f44b5537589724dc6222849ca6df08f4a245349889e127c218497986e20d7c4bc41398e8e04e26a2cd4509754c8e25e9400a6431dfc06694ae9a8b110c6a2531f87b60e02982d3051f254afe998846a85df4c84ab7427b85de09ea944c4e925121352953ca8d0a7a309a2e8c7270e561742944d49f09e5499e3a39168a4bf08cc2bd4ecd9d9a0c3c1848f529d9b3b341838eda9eab0c247aa52598ee219c286dc3d72126153c7d1412389e613a409190da82e716548578172a487429c2795233843208440f64c1d8bd219bc9dc92c8872f0cdc19c83972b9206a2352c6a5183a52745504c1d87920ebc60e41f78ee217ac92186dc800f001c0fb84eaa443193c9b7505fa0be499a8e3c60f29e608527a0c7531e810496092869aa1d33dd4ac04fa38ea23e8a7eed4dd266d2b4e327864d15a51c269138fdc8d471ca43518708a15b02b40ba46cda03242b436645698ad243a28d8c0cd0e690e5e0d483971bb945f69d295e4a2b751e4a09514d8bd22cca86fd0df29793fae2f5866e9d4f3f3c75384731fd5446e5f58bf2a1cb3c8c25c50138bd64afa13bd11b04ed0be680982f902d60682293c1f521ca4dd2095c12b0a4d451642c8488a23302e407a4e4f84d6393a878c64d263d437e8be866ea137072c7b94d199a320be283ac37906ee022a836cf2320321cea7f7c14f21e13f86239847f1fdd1d760f481e30eb93a4e13c821d0dfa338e13482f504f209dc749821d002e00646714fbb87660f2c60e4e119c223f847dd84391fa91876a048f32872b18741ca8d310d3529e655e8633163128de53c8a36a0d728ec05c8948a0c302dc53cc37114f1417e10c839aa0b3259405c8a5c9d333a642388e8a9b1f08f49444c599f1e43f46c74b4385a619f416446db8ee64efc3b986da8147028c62c46678cce0dac1af8b42a05f161c8e34fb79b963a0c240847f1f6d05760ae93ce9a5f34bca384f5fa0c23d7a128c2512441401e35d905e9fbb125c0d44d9596120ef459847919b2a2ad43c88aba9f931a3498a4f8f9f1e25f27cacb792a2e2e727c5ca55076e2d925b9c617211521fe04d92a6887f10fc43f42d585aa2dca664ccc929c642ea7c4c2ad1f0b072c5304f7d843e56b279dc95d06e6246279ac0eb035136566ca8b0d07722baa797d4a515a93cb652283cb16613c560fa90b70e713bfe9ab87312a393aee52980b912b93a5673a8e899e5e0aac7cc4e67a1ce4cc40bc4de5a00e39d47cc84811f29370eadc92c728d936561e383c115bd340e117892a992b08f41198914968b0f2c1da8a38909b18cc3778b448f9f1acc35b85988baf13bc2808f3486cf56e496380d515a509fe2aa951884a30dd41b88922821709fc580836715c1015608580550bae32541288dce8baf1a0c02a4429849a138c2c04055a1960152177c01920b1015621485d70536434c085824d198e015417785e7a9ae5382177c5d70bce10a416d810b049a069c9d087cf05de015408484a727121dec720884c8baf0bbc2f387cf0852015492485d68f9f042c2568c950bcf042c02a8dc3034a093414d90d3198e430c2f381551a05179e085805505de12ac6e181a5049a0a6c8698cc70f0616040d384a527424e243e790c305a60ad403b86691b2a1dec55e895f16de2d645be8775047621341f485e724f24f726e1c42900aa01dc08584ab247e1e0c9248d9520f603226cacde51b293386563862d15910bbe1778d7499831cbc32047cf82124d22214d0c302150bbe08590c3296d0a0e9eb87cf027d084e58b862f1631015614190d30426042c126829b035205b466390c305a60bbc02a86410efe160439491190b6a27ca02ac10b21860a0c14d824d21a6331c0d280550216430c17782db0852129c6e142ef82160a0c12681a50f061604271810b05061a0c8698213049a0a6c0d490c3085252dc9d084a527120bbc6638cc127b22fea214c10b21860a0c0d28109049a0b6c3c193490b010bbe08594b71ae90a0e141810b04a201dc6e782830216129c86184ad19c226ac21480771906)) (q (ReplayFast.packedGroup 6 0x6840b692d70862162c72c82490342054425192d702da10c42c58593292a05bc865913702d6435c03b8c7e850739dc9db4151849206840b591bd268a4b5c865817f00ee39540a8837d059617fc1f68401235e0984926924b0b1e2e3c14187330d4918ee7838dc682a3395412481a102d6435c9a292d7069e432c0bf807705a6398c19183150bfe13cc5c7839f02a2481c9eb857d0c764a5c16188d11afa376a468cd0311a22324695415182a2376c70694b29cc7098412f924d0b1e00449ae93d70e7612ca72ac249034205b486b934525ae432c03b91a722da4db42c585931caa39661be82609cab06840b590d725ae31fe13089d504c60c8c18a8011171e31fa729c5a726c1376e6b195f09afb19646be8dc388fe39647568b631cc535f67a68eab1e0640047b780272a0d340e7418d031ac5352e23f8f969a633ebc781830f200105462ff86b302a2526c7418d03a1361b42622d02b170f3f8475546a5970e232469586a52662417a5c3c8971d06358c6e58e1116c633a2141c4f300ee129c2a4857d050613ba200c1a102de100417c4b1b81fe06a24abc2250351250653a854317e51ace2c195170bad0546a6886b316122cbc0a885e927491d76320930d23611acea7593d10d650bce17985988d672c14a3994a88baf51cc85245838bde17ac62244219e8a3fe45b18f6887bb3e946fa82851e310d8ea8b92b6867f04fc9ca93d10c5a2c2a13bc64f1a6505ce446888f119a22d4a9f86dc827f2cbc077c62d1661039e1168d0281b7036c9b980db0c2a03bc279813f0efa1cc42ad867d01921df4250861505a60e040738fc6827f13cc07784a10956036c343813f0aba0e1c98f8fd102e504fe33e86890d0e13bc27980ef094212ac06d855104ee4c7c09f833f089d04fe09f82d2867f13cc277851d042a132c2e98431001e097a13bc0ef01b60e1a09fc3dd06c503be25080db0c2a0f5c3c284ef067e03bc68e87310d0e19f41f582cd252e04fc96a8277070610847e89256827f04fca1684d4867f13cc3c283d70942036c0648765264a19f416692970eba48740b8817b070503be27784f30f0a0f5c25084ab01b61a1c33e83eb059a03bc2ae8c51246604fc96a838302e6020c78740ef81b60b341f5867d0d0e13bc279878507ae128428f851d042a03bc27984ef0a3a132c94b910b1fa2113a077c33f035203bc12f4339a0f20ce44724173848255f48de92572a12165490e40e787b64e742338465067a039a095c12b038a148c27840db8d0e1a2406d815502e609041bc837d0cfa0b4c11285832a4e55f4880807f0106425a2c1c22502aa4a5c120921d264a3fb20b9c68902e50d8e0ce819501060d8a0b9c0db02aa13bc0b984cb0c2a0324250822198f63f1a0b9c61501b6055427984ef06fa12ac33e82d3044a05cc0ce819501060d8c398813f1bbe08821b1d0a7255a3cd20b9c15509de0de48de844f1de20b247c186b306c61be46988b8e81b71a1c344894120ea0f6c2eb815b09de036c25086150cfa160c0b9817b05a60f6c0ad84f30aa231eca4082c513023f1a0b9c44f09e615442778ef1243a05cca4845d78c2a175c3be84a11dfe08822ebc0db094212ac4a083db20ea113c190825509e613bc85385d7255a011c5c784310d12173a4a0c38501b71e14250861501b6546477f855b044303247e340db8d0e128430a80db20fa41941108ca908ce3f1a1b3c367054e0ab47958c5f1e7d0d9e1b38c5f1caa3a321b3ce5305523992110c0db07d612ac1eb80310642490c41f40db86ee0b3413b867d0f0a185425084ab0866113c866815b09e61544aba815b09de13cc1f5837707ae0c5406d80370eca1d742808f2e81b7056c279855118f613bc25e853307ae071c205923318a24a8409f8ca1035613fc10a86e712ae35f411080db1282251c4a795bb1299036e05d83670f4a191442e887b111e036c28b8b1a92af255ca358e3b0f3a08f46a58b871b86376c23f847318be3d8a5c3c7a50c8a217443d888f01b6145c5c350cd889e0ddc33e878507ae12ac8188f83a52e47aa797c765264a0ddc1f590cc9ca33914a2f4d7d9c8a392ca3f8d7d05563ccc1428dc69c8b391479782a71ca13cbe7a68f0b050a3752110cf2f04413c26725947f08fe3c22725ce4b1cf92da652e8b9d076e2da2790ce231e4a0a147fb4f0fa43e09049d44f099e2e19626edc6591bb6382c1428f209bb7376c1428d7d1e1e3c245b18f1e8cb319647cb4ddb9c12376c6f6896596c637224b1ce2f08f638a232ccfd51eba3cf45b18fd2899f38246ff84791b31108632c84208037006c2678f8292c303240f48d22825b04b4aa9495ba272273a1f2c3c107c9255e4ad895712c2258cadd89649e1b3ad41848f0ca68f0c1c1878eb2a1cb12ac3204e4b9b2e0a147255097803a006c3b38c70a06f0f5c1bb903683cf1bbc0f34d4b934a2b245598abf158a2adc3b680d50ca642e2658c26b1d2d185630a90d48d67160c88546158d064c0484b8cb10e5e4bf46a5837b0b621a0c16b90e50d661852872c6832619352e98090970e5e4bf434182d707ae352c1c185b1097236249f9833d1e45352e98086bb212d18566a5861521c9425e34189f299630f5c84b8cb0a3d7175c279934709dd28e61e283ad1471446e5598ab9157e50ec5614f9f9f3e266a5f5cbeb22352fbe03f93fa8e37) (q (ReplayFast.packedGroup 6 0x5365859381165d049654b80dd14c501f66858ce080f301e408481f50ab601e40849233276a06ec03e837705a63c448658315036e083c1218fed02a2049414e82f1290244a2092c0770f1247f419e90b11f8d01f603c810903ea48cc1219127069e05441c282cb066e01f418a90cb059e156c79893b503ea14cc0dd8125094642a419f412580ee23440928339029a35f454280751c5504963bf8abc80fb01e40848f1080f301f41bb82d3062a049403c8d0900fa0424071815104420ddca4387390a660d3c03b90cb04ee043c140836709460e641418a87075256cc5494399823e100488689d486cf0544a43853300ee0d9c1418a87152615d4318901286cf438c7834363aa0a3eba140d0ef221e1bf410b829d2a9e1cca13bd0cb024a01e4684807d0212038c1108377069e01dc08782770866128c1cc90cb06ee1ce419d95fd035253ec20082831c761e74a7783a90d6a0d9c3268d3284ef432c03b8362824b01e4684807d0212038c1bb87390a6608841a790cb024a043c13b84a305020e6681382c885030ddc2998077067657f40d494fb08020a0c54985eb16cd09de0a8807711a253e4a148c17274a01d4af2910714a504960a8828080fb01e439c85331a1208841a78151070a093c16587811a3a338c3988733021203fc0928a8b219601f421984a318f60cfc13b8e4528fe392c155863b1e6509de03b82831c761e74787836707662bf413b8acc867f51ac88d8f09067e10ac5c38658867f10ac0a6cdc30cb101f68658733151601f43998a8b1e6101f603b869111a2441c32c807d1e1235f46e18075150901f64688691156e4f54562407984420d3c18a90cb00f20ddc16582cf021201f4251814d07321084a3f833f1c89108603b90b3151e18cc3188c0d19622ef21ccc43300ee432c68584211e5a3f1c63d88e5168a0e6456c82771491108673f8ee11f663d647cc80bd18bd053616790cb029a4ffc21090cb1f8e31ec4728b690857054403b85eb16be27446588b3e884351fc725847f1e2d0ce6a3f8d4b1c95053603b8e5480fb0b3c865807700fa053419c833f81563284472855d11ad0ce630e8e45119251fa0a6c07d219601dc35293d91a024ffc158914d07960a0a03ec15100ee1a444688339029a424c03e925f111a223c3f188b50512423c1358b5e867301dc3bf86a480f3432c18a8221069e054403b83850f120b4c08480ff021e0ad42108433094610ac29280790672047c7228e9528fe11fc72543399ca2517c46b82c315020ce42ae407980ee34ac19f8faf1bf639fc78d80791f3114960a8807729123e5460b862d0bd63dbc7e98eab20023ebca0f8f0288570b4c03b878902a20e1419d8393035233c429288d68843042403b834f06c70d8c9ff42219a1a10ac08482cb06ee12b42538077054a0c54167842111922a146228c7f11ca0882622cfaf1cfe02f41584a8596b2234459c8abd04d63c9a210c4ad054a01dc210948b1b7e0ab46de81cb05623fda210c4ad054a01dc4688e6329161084831947d1509225e05e92048eff01dc55b8ac9158e1b0c3168c1c885734340848151070a12b42538077054a0c543bf8897247a10ac74186d11b9638446228d62912f57f4aae88971cc73a0c3688dcb1c22398c6b1477f8efe23247d34f0f95f62c7456a943b16513c1e03b83631f4a10862108ff69de34ccc5924ee78b1a11a23faca930bd21fd2756ca93075248945434ea7a1de23942ae451d89e613bc94b855d0a3a132c8044db58e924fc2687c4751f79016602c817c986718c46194c11847256f219bc20f0d42083c1a040a7866e029a0bdd23d02f6029e05381a8951f054403b8db4950b12b468744d5a8aa2dda1d4c3a909aa2a141d38a8e89ab0ecc1df8c1082eb13cc27795090aa226040ba84d49d3b008caf74cff96922e145ac831116c90686277844f034233fa74ccce51acd33fe67f84308d3f13fc2e9869f0da93a268f381a28d672f843168bde86c71acc1b1949a9c831d1436e477fa96634bc37e877f0e65133e3bf9178882310442674add93e24b2251cc5eb18851fd675394971d391c8e24e80a981523904ae44363a8e61acc1b142b19ee628f42f58a9e80b71c8c3fa82b0803b016c00e43af95ba28e41d78a309cef18c4a5d4e638e2a3e1272cc0a908d139565648abf158a28c4563864d04664592720c52908d52d9e54394df281e1ddc44788b50ce619341d4cb7114ae0ea45b3461d9c8a18726a9cd0913a9225e44b8d628c3b524c6a982ab0c3a3a220cfc8bd033d225e44b82a71d050e4e1639116814f029c1c992df1bb90546086810902a1376e1848fb082a3487c0a84cd786f646ec3a883f08953335c2548fd50b463f4a254c59d0b3e3f5a179c11d05e504b6254812c94e329c452a83bb16dd34ae6b680808427084c55e4d03878a2342538c3b9078a2a324a0ca71128112c623d8fe682a304240a8412d825a12c263fcc7f1f762a841da8a8298ff3e2c5c24c458e2a3e220a8c10d02a20152468cee71c811a965688a3d162e2c5413b8abc8d23292c5188a5514ba1a445274151821a40c40a845239e82436a200c52302f109266228e991fc211e47e041a189fe471a0b6c7510eb24d6488a4151a196092403b81510802113c0b6837d1dd105b62d781a102de05b489b816b21ae4b5c577945718fd10060a884a30492) (ReplayFast.packedGroup 6 0x28c21a9ca3102ae2654527835321d6294c1ab951686a7293c5188157132a29341a995170e7d1ebe0ab899502a224cc11e8a5128211cfe0b98a528d9318b47f545078816141a1b7c88f040a46220abca3106ea055c52e8773047215ec44688cd06de297c2f592c90e92532a1b7c15714ba1dcc11c857b111e1914518837500ee24cc037926b23c10a2e34781131ba505ee94d820523b5055e0ab836f1265055e0bf80f102ae0d3c145861082af055c1458a5482af055c52580d5046a05ec52c816523bd1a460b292808c8f08dc360837318f90dbe2568a551462055c525807714be193c0bd8a5900ea17b4253873f14ad0a2e25586c882af1ebc499828b14a605ec52c816514620dbc3488a55250232943e08a5f0c8a055c32346918f5e0a2c8a886908f5f0a2c529823702f6296403b8a5f14620dbcaf2882b0f7e1ebc2568a548f5f0594a73428b85160b34364ca5f02f629649b28a3085170b2c499417b82f6295414586918956297a27dc64d2c5d0a2e0bd8a55095a24cc24f8a5713ca28c20bdc28b09f624cc2958a5304a605ec52f82cd1496194c323c4a514ad05ee1eb893300e21d24219817f0cd217a4af3864f0c9a293c5258a5701da28c404685ff06ea1f946f4826906ee05ec79144fb80ee297c2f4864f149612441658a5289230dcc8be428b851624cc03b8a5f297e22cc3f1807714be17a45b3428b80e208d42958a530516293caf3929314be1f0416686452036292a145c52b14a61e1c129849114ae13ec1ed828b04d24cbc91e8d21082e0e5c0679047094a297a145c52b14a601c4219864701aa292c1668a5f14622344a5f83750fce0a2a323c52b14a608d4038904701f2297c3d282cd21462302295c23500e21dd41b9954d2329124611a807101ae400c3d487a50f7e217494984910a56293a27dc69114aa191c52f80770cb619744998a57149613ec4ca8071046a400c3d487a50f7e21d442e9293282a46b45278a590a57102c93944fb8c8e297c32e8a4b0cb6295c03b89330d2229542958a5d0d922964360840d2b9a218443388750f5e13ec0fd884920051b26323944d14bd14ae3238a5f0cb6295c03b852a8c8f1a4452a86470ec252fc45c886516d224cc36489950fee503456693028d932da449986470d222954a5f88b90f5a01c411a9047200603543644b698c8e1a4452a94bf116617a40a889950fc62d9e518807506ea0a325adca55109301cc518473f82ca45c4424884b0e7e22cc3394b4581ae400c9e987a4966b1524b0e8a5a959b296420592708d231a445668151166a297c2558a5d0a56295a59ac691159a295c3a986470ee22cd452e90f711b215245308a5b0c5a468c93b4b358d222b3452b81510a5714ac49948bb81ae08d459a4691968a297c4ca8691093e295c32384ad126608d406b88bb14c246745298b3586e652341fec3fd105e1eb443293df01ed22ee4ca8691093e295c5a28a5f0ee2191c3168671117222ec8d1883114b6523459a4b45932a12ac3484acd8ec240d45664b35a3ea294a46bc49f14ad1a4652e88d714be196c3488a5691af08e432394c114aa2cd4499852b11ad2cd611c807714be28c459a84a314ad2cd63bb917522d52b3652c848b0cb6127c52e8a5f0d82235c4998151132a4f8c4468a31119a17ac1ba92c88fef295c3328a4b01aa26543fb88d714b91fde3328a4b0cb6297c3238761093e4cac52a8a59297e17a43fb88b304d22334665834f2376293ca28835514a6572c52648d794ae1994525865b14be1dc411e92e723f228c2295c23d11ae400c566852b132923064608a4a959b4b9c528c895106205cc5298d3d1461235e322888f25cd1b26525866514ad1a4603b89330ee64dec295c06f14610bde9b4953c82e728c43b9857102a2092c499823d0a56297c3c2817314c215042bb83f111120b341bd90a3159905ce2958a5f0f0a092c87581730a6614d452d95a9059a292c5268151126608f451887730ae2293c749869104d60bdc52c920d0d910bde5278a4d02a2032426684cb22064b3c88e8a5105ee0b7c723452b82a224cc11e8a310bd6235c53090eb02e62934299853506d6296ca5486fb14b2132c9319465259e14b42958509149e1d8410c90e3208a0b2452541738ee60544499823d0aee223c45a8889214615c451881731fd6297c37582cd06f62b365258a4f159a1a420b9c62321d629341b5877302a224cc11e85771112428c3c086eb06f6293ca518a5502e6297c1668a4b159b55442508a5682e7223c45a8151126608f43b985eb22d605cca548a570d522964adf9034950f0b3452580d501f22a1602e805491af24cc2a0876d047a15dc44788b50c5a3fac51847f58c26564a3cec7730ee22cba3c4c15100ee10aca5d882113a1070e30b81c2852f182c14b477fa51e46ca35acb5b24322cd2352c2392bb51a7e35d87308cb31534802463ba13248622a6c54d287a3f2a30ec7ab01e9184604680548a9b11f423d8ea2888b172c2228cfa8a4b15348b944218a92132c99385810eb2508215fc30927550a7615f829d24950ea68d79251073301dc178408980260064044436786fa0232178c2f10d764c0219fc6410ab212ea19cc4ef06721a7c10a433989e618442774279867a09e2178c68313e612ec86a828184a61a0c6e742778fea522a110c22f01720752107c6331865)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc02e81850ab606944e94741806e36047cb900d1e7a0aa47ea87ed0e823d723f6c30f02261a3c3f648ef862a23ba514c47108f2042474549ad9fca11e498d8ea08f8705c42c387c2916f19f425d4885951e054403b92a8909b092c66b401b8026006a019c10d006512d66c184b480a7014ca0245058ec21412073c23301cd0f6603b9250847f08fc2b8948702a24dba0dec3d903791f9e3be8efe8f8705446f04763844a40ba31ec3b51099047603b9251023a443c31e475f934a054449f430d861a536239ac20304e1160612685490b011cb60a78c768e53035c0d7845304421f1c42e887b091e1d1c45b436f86de4a6a379c06f24d64a6a2eccbe112da29ac5a485d917b51b167018173017224fa31bc22d045e08c4491460daa462c722e8d4db05a5077611b83bb0f860772298c7730eea30a2293c14324f5140686585010a4e3c1486585311ddd149e29391411c85149e2da90cb1dde149c239863f0c263bda19fc33f194d173e07884ba8a4f1a0c2934591814200b41778087203e2602293cf0521963bbc293853188fe390a293d0cb0a010a8603b876705420a8c166808b00fe06740ca8cdc8a1b42142c58109110a013c8dc912f002a0322280c037021255c477b91411e0a11c477744d3814200dc82d44af8c2a4d7a181c04525ea0c0a20bc4170a8e150454e4417a8ea311a043c08725e2012c0268980880f03241d3c15b21a105de0bb834486ff1504514431785ea4104a8787530fcd0bd65a182da84f748fc5a490eb16dd09e62ac853083631bcc17381b0843b16c40a385d0821f069408795d4834342ec98981ec82b309047078fed2742435a094c159025206820d4c24103e207d486b809d036a00b49cb41a197ae2d4c1d38bc882531c2c25783b507822f0a087c15114a900ce225803281c314d429d8b3081bf04343af8054815b037c08780ac81bf0c543ab40ad81c21cd403b862102120434056820d043204a46ee8d190a4e183433a81a1215e164427980df00a906862768151267d043e07086130946396499b8fdd1cce134c82940df82a20c5a056c0ad01c2042403b85b50c4218fc309917f2512101c03b810d0b6a18fc3098d890eba1e0439a8151021e03fc0d48f7d070a0152056c0e10e6a293c7d1810900ee128ca3285b5266e36240d08407215a006c06f850d015a2a520d0c10d09d2113c280810f1635039649e89d481c7169c35840e18eae03842ad854f04d20bd4394872d043a054403b80e30c1e1b1431f83870c6e093c16593a304f5038e0a8833d04f20b2c1c240e180ee03840869437135903863ab844301c2342439680e30e52173c2a780770c4250dc07282cb20620682072c0770b6a36246a940e380ee0f5c8f989d481c30384127875e81c31ca4396815106fe173c03b841701c20394071843129d250c410a441782a20dfc03b94370e521cb42ad854f00ee18842e7875f0ec60b2c22181a1821a01dc25181a0872f105c1cb4af78c263502576c27d0b2a0bf2567c15120f61e1c3c182da84f31d643a8821d04f12b36229918d213245aa543c77506e24fa2530c53d2b6d297e30a805494bb0c5419a87dc94b7072c0b94a59869e015252bca4b20c929560168ff094a7071c6534a518062415a527c077286d2936acd959d0115292e694907c8eab31443aa808a946304341b349e59c4a26567e6843b1ff124ce49983c907862b7a499ca35077a28ea46bc493089d230657b951715f522eea2d93e290cf1d44adf4861870e50741c2421b8436478a424c6fd0e6d1fde76584711d911f9e63882d6829307cc0db8148828305047c34179a15605e40f747e58c9a22ea2a9c5530a45141610f8504805f00bc0d147af845e02dc8ac476387ae054401d87628ebf05441c343b987760ee40b94757821a015239ac7570ebe1cd239fd03103e919de2a3854317390e5e1cb8d188c6f163c2c58cc2828f1df42d587270c6e19dc6a781468d9300c4a8f40db80ee036a25acd3b00a912ce25a84b286a7054416d417382ae26540a8817305b628c436483530e7d1b260b9837114a50d4e0b98a530d92055c4ca8151126623642528a61278a295a0b9c157132a28c40b98a550bde0d4c52e88d923ea296c52a8a310d92055c4ca87af094a0b3452b8a4b08a648042b7840d149e29641bd8ace8f5f298452f85ff0c824a7a0b9c157132a05cc53088d90f5d05ce0ab89950fca28c452f8157132a05cc3168a5d1fd647d445c849f14b6468c52b46c982ae26540a8893306a6297446c8a610d9247d45188a5b00e62954255849f14be2bb452b46c982ae26541a98a5d11b22984529876f02a224cc11d805d0fce06941a78a3100e60fa452a882d095622d43648a5e8fcf1cfc0ab899502a224cc5ad8157132a23645308a85069e055452684ab14be1fdc35787e68fef297c0ab899511b229840a8893325fa294c24f823b09f6295a3f3c157132a23645308b3511ad1f9625587af82e6297239fc35314b90d5e229918c86a7055c4ca8151126608f43d78a5f06a62984a3d8889111e428c322873f06ae055c4ca81511266292c06a8a4f1462554407c8a5700e6128452a43578f5e297c1ab82cd14a51cfe39f835714a51cfe0ab899502a224cc11e835314c251ec44786450f5e297c1bd8a8686a71ebc52f8157132a1df41a9835714a6092c9ad43579aba) (ReplayFast.packedGroup 6 0x1afc29081c2824b049459d8b3d17122e745ae8ac501ba1da4735412580ee049456342bd8cee054403b89cf13a2272444282332b5d049603b812517362e245ae864d2775049603b812482c301dc85993e308562224136882110ba114436186b4824b1e2459d86c316bd01b66ba806d021201dc092864121964ffa092c35d049e481a036c1250bd201b2092c06d06ba0ce41658077024a058446883370c6202f432682bd15a2298492c8303117222bc43290a32432485c228829115f2152433a42bd80da17ac0b0c06d021a35d419c82cb057a29640b042bd84da18c42288b7b157a2ce431d916a82c30494036810906ba35d419c82cb0cde22cc45c88af1022233443290a302c22dec55e8b390ee25524473921b16fa2d649318b7e82c301dc05e8e711d564c3432085b51b064c82092c35d233a01b46ba83390596054403b864111921dc40b08a9702e60ac4531899d147a049455083751cd6405ca888f8d14f62a0c54d837724964cc20b0c06d0ee201dc08480ff06ba232432087871aea0ce4165824f02c20af419b864d0ce222e443283630bd62b421b1d21b0a4a0c0a19bc5eb161d0c0e51c8b12857b0f5c3378f8d1172219492782bd16f6506c59c42bd9f5e3aac1538f4d20620cda0b0c34f208101b6084810d06ba35d419c82cb00ee0d8c23b8b83187601b40b08a9f0ab219044648eab249e14147d7416180ee2e0c58b87870596093c0e380bd1cfa0f141e58bdf189240ec5ff8e931c9d01b6165810d021235d41ae836300ee0ce423b8c3b01ba194c2b38151142e2e0c4898b1712220f5424c806d050a0af48e187fb0ffe1fe43fe845108aa114c43a88650fe2310c8d6961b153e08b453b8c490a9614bc81681ab097a1f449618161060512665c18499153e156432088c91b4e493c6fd850598860a9ca8a4499817a365c1e283b30796526460d8c490d76155462e4477821235d41ae815100ee11dc4dd85ef02a201dc4e88787093202f483d89a08933467403b8641110a3aaa23bc2cb021a04246ba835d06c60ce403b8499163e11dc03b810906ba4674320807d1d4511de329810900ee2b1c3c380bd148e256c2ac8afd166601f4a96876908ee236a24cc10d0bde26b21b1c15100ee2b5c59f8bb313c217bc03a8da506c602f4320855914c90d76259833980ee0ce424c88c9094e0b2c1ae80770932190416585048b07360c81880788a0b042479880ab21963f1a24cc339094e0424165824f07ae1e0424c858314521414798458382a201dc5c089c717062ce4468823925f1126612788a50f02054403b83d7261a18842da85990cbe183c30995d1093250c427f86bb21964de427744998b6a01dc310930d0b32093c4528781206e46ba1aec15100ee2e044e38b831eee2ce219cc35d0d460ce4084810d049e0f5c30c849911490d7635186a10672042408682cb06ba221403a86190bde0d8a1aec3390d42043450183390d46160c35086a506ba299c084810d0596054403b8a2f0c7a280462892150c32138c9ec926f1e410d765338109021a054403b835d145e2684442889686bb01d411c8575111a222c3df87c906ba2a2c05e940b230a369c3198c0d17ea1a046104a8b956218cc7114a678bda39da352c6a10b060b2c0a880770a82150c3528a8b25462ac497d8a66951714cc19c87811f8a29566c187388d4b14cc35085830d460ce4084810d0596485478a86a5110a120403a8da08d4b15040a880770d4a28bc501c0751c451a963bb9417117222bc44890a328224f840fe8a03232e278a350c5830d460424165815100ee1a8452a86a50a66150439f8ad9166630444de473f8e7e569252ac6a1021201dc03e95a52062565a352c583059601dc3528ad7149f17a4a5d46a58b06488435086a50b061a8c19c82cb049e01dc1eb8afd052218f459987810a0a156c7a546a5821204344ad83ed00a91a862c186a30672042408682cb02a201dc30c86a129ca56f452380bd0a8615d444587c910b2461457e8a2900fa1a947554a29a9b6360c68e46a59b4e10ec24446a182a201dc4d38a3315ae08e405e85430c6215d46d38eab111610ec8a2461980ee17fa2c1c6a30672129c03b85830d4a2cba282c0ab0d422a2c30c85050429256e820903118a11a963188d750bd23fda2c1c6a30672129c0a880770b0628ac2f686311aea3fda2c1c0770596043408484a706721a8c03a8d750b060d8e7158e151b4a02ac15683628d47129c086815100ee35d446886a3158a26b44e746a3859601dc07886a30ebe2acc3528ac68d4701dc4688d75094e042408682cb12b61a8c4d6c0751c41256e165815100ee14cc2a0854302e61cfcad289ad12b51a8e0a8807713a226fca0791670d4526b65a092fb173d12668658d8320624f6403c8498867301dc320878107ae4c3431085b50b32197c30995d1021a015486591af26f2360c1bb8315023a0ce224cc24f07da03fc1eb8499072e0b2c937815104be0984007858b085e258691e8382817f02fc0ef902102091d063b8961487b70f6c36982228e7b1cf472040cd8b320334307873684db3f94238847504da432c7e7426d9fca11e423889ad1d1609b477583178212101a136cfe508e211e47458ccd1fca11c423c8e8b1f2e28a43a0900d1e7a0aa401b826d1faa1c540648961264a087c5278e070a1a0c5a527c0c91efe)) (q (ReplayFast.packedGroup 6 0xc8428087150b460bfc0ab815d03871ac489288ce82bb0c8c190850105fe11ec02987150b46057484390851e02163485d83890d6222fc401938b08e23be49758ef282bb0c841568e3c82af0ab4029832102ae05749cf90871b19057611283211b7638fc0808a4b210a023c9b1415780a60a7419183210a021c5415682ff02ae38c42e1825b07e6168c35888bf0c4e1f620abc053053a089419183210a021c542d182ff210a027c2c682a3011e36ac2e181570c12134c6db415784b60fcc0fb408f98f20b041908101011e06e45268d2703d21e7a029c321038602bc19185010b460c5417f834f2196421c84281570b16057412c82a90c1632bc6558ed51d8e32b41f9868f049e36c423d8edd119e20d441c87d90b86170475a8ed710aa014c80c898106ee22ac2df868f0b461ac4387870d0dae178c44c87c7104e076c1f18a3a849f32b40fe415d8642070c651815d1b5a07f60808a5683ef162445580e282bb0c8c190850121963af40e190850b16421c0ab85a302ba11ec15a8ec30c62042421d8ca324f23ac442a8053130203220aec32121963af40e1908702ae10ec1f983230a020c5475c868f04b6168c0ae82850b8607dc07882d70cd217c4313926483ef009421d86310f41070e3118cdb05520ab4719415d86423ac41698377059d055e76f82a91d8904966f682a91b9103fe1e4817281bb432c03c8ee901fe01e43ab83ed00da128c08682cb049e054403b83d7089e49bc12f8261001e162ca378431072e258203cc06d094612b4165815100ee01e406e8b2f189a2ee4515875706ee204c60540dd821a05743b88079024a01b425184ad021a0b2c0a8815701ba01520abc9b91436277c4fc86312a5d03761a78079024a01b425184ad0596055c5698b1d15aa2bcc06e863102c6496445988b9115e204443290a32732486c15d82dd16520a444728afa82af049431882cb00da12b4251812500f2070c361816307a60d3c3b8807707ae3fac0fb88b3115e1aa4408830327322ed416e85670c9a226437381fd17520e749d183d915de055a0fed1c50dea2eec5db8d0921b5070e6008ba30c9a45ac06e88b9115e2194851921b0576301c147829126622fda03cc12500da128c16581c329b60ddc13581fd27c6223c45a836303fa4f8c44788b504720b2c03684a3024a070ca6d837704d604341eb8ad320620cbcb1886230bb6360c03c41fd859601b425181250386536c1bb826b0ee604240a88337057207f411983390c9a0af445c88af10ca123c228839b06ba269c81894e5243651644db439b93ae266490d86cb13ed0d7618180b1132d0ce64ed89f5136618c473543379112223c45a82bd13b627d418189b2857b1934318925885731e0403b85790a66546435d85b50eb909ae1a7877302a201dc19c8337137627844fd82bd0ca61b0c135856f14023454228845305221ffc51382b911221b2c0fd92830aed0cde19c823927c6222444a90a3066d0ce60a88077143a2c7c1ae8c02866f054403b833713762784ac889fa866f0cdc06e8d15242e0a3c148839b15ea0ce45fc439b8ac209ac3d8831515fa06ac1cd433795ae0d745d241c3824a01b4251810d059601dc0e1823927c6223c45a83370856126423b8bab0c7a2ef223bd3e31112428c90b829115fa0d7423b4499989e18f460f4477a42e0a440ae8bf888570d8c03e832e866f4f8c44788b51112217485182390d020cdc19c83638c623faa19cc35d06722e921aed3e3111a23343b98e970d86496c9574339a7c6222442e90a3111a204419c8cb11806486c6044339a662239414782dd242e473c601433780fa0cbc58f8ad7242e486c147933116550cbe56994b48387049403684a302120b2c0a88077151e070c340832f1376269c4d989bd15a6237c8b288b929ca468c65489b6865f0af47f588b9115e224443285eb02a20cbc4f189db2a2249fc4ee8de3132d0cbe851830313ea486c90b89f7051e4cc215ec15100ee278450e89fb06be09ac2b78d1508a61fec513881111ca0b7419741c3838601b403b8641094612b408682cb07ae01541f6837702ae112457785c72b12360c28e41c380da01dc3208109021a093c1eb805507da055c22495891b0616bc27781f503da17e428f90c882af04342c14125824a536c1bb806d095a128c08482cb00ee0af40e18533066e055c562873f02c3150c0b941578ee217ac0b085430162055a19bcac7167e2e6c6588b5e83870b2c03684a3024a536c1bb82bd095a01dc19b8ac717361dcc0e14337859601b4251812529b60ddc15e84ad021a0f5c19b8ac520622b4c11c8d831676532c31185db00f10cde3b881c30bd6058659e8b5d02c2423a15ec15100ee03c43af89d1139226fc4e1916b02c30c0c457412580da128c084815100ee03c40b081250ebe27444e489d30bd654446f189cc824b0af4084806d095a128c0b09611021a0b2c092815d86ee0152092c07718ae05440ae812503fa0cdc11c8ac4866f01dc0e18b9b167a39ac5ae4303a146203c47342bd80da01dc256810d059601f48598c5706ea4f8c44688cd00aa0ddc21581c3117639cc3898b6083874f8c44788b5111a23341ba80770856208473987490e822d7a0b0c06d00ee190425684a30212043416583d702e619dc02a834f07da0ddc15e822d024a01f48598161085611244108fc70cb2) (ReplayFast.packedGroup 6 0x375c2388d671c310ce6191803f062a1a4c0ca803d05fe2d8c358880511860e2441d8c651c023724149815d1b310bce191803f062a1a4c219803d05fe432c19c871505e50ce601e8195022600fc19182ff1c1616946f581cb210e36a2179c5a30d62230c41d8c651c020a4c8438d98856f12cc06d84b88417146c6b34195862a01ac7b582b7032a135c18a820b1eca16ec18a83231eda00f414990851cc105d60f480a10a364bac6ef859702e90ade18a8f5b062a11c46748f6109a63982105c3151ea5065618a806b04160c540358f6b19d20652105cf5b1ed611ec7b34195a636398204bc68f01c61c343b488030abe1b0c133816318be08b415f81ad010a0fcc0208df9041606341c887bd05e61442020cc5f04ce08b440182bf035a157c347811304b600ac1f9820b0722182c3ec8041032a16fc85c40418082025c3c5420b8d860f4c0b1811304b600ac1f9881d103e206c40888cd041622743da8e7301b216fc3358605056e195219bc1ad0e42470480a88e32b0e0104105429790060afa04cc2a90716026414b432f87120572179c5bf238906760ce82ff0e260a2c7a88e5f055a05ca004c25b25a60a2c347800900461ac47048dff1c0e22ac5b186091b9216242e1829d1b810a868a68b1884f71a3c89e419d804e067210dcdf51c4a1c54711419d804600ac6cc41958f62235473941118b46169c7cc40eb846231d2045c1cb004e044c347838b216a04f2044cb630fda3f0a042c5a702261a3c66f403f807e022c01882630b1e432c83a90f306460c84518810d010a1d94044808b07d60f5c086883f01b60434042804d21ea0b5c6388761118e44a2044d0cb00d60c54075403f807e00c4131858d219641d4879806b062a0c8c190815106fa06540ce8225023a348c088821b011244843b382a304f623943aa818b1ebe589a044c11d05a6197463880db0111086e1be811d21960c8c06d821a84f7089489082a082230b4c32e81510062089469190cb21e610cc0448c7101d70af47e3403f8062098c2c690cb20ea43cc9cf806b007a0c5419182ff007e05fc0a8837d032a067413d84a9044a04741698d2301d500fe01882630b1e432c9cf806b007a0c8c190808b02220f5c1f5810d0576021487a883f007e3e6c7c984a90056101441a903d1f4a170420c84f522510aee086827a822300c4028934281d73e4c32e8005220a071c088811301d631c472e82a11ebd09ee219951f260909de3479054843701dc01882630b1a41d4879806b0646415c1b3808d0096089469382f52626062c9aa411d85b6054404540e59bfa37b462f8dd880d703942da803d062a0c8c19082f100ee0f6460a811d219601ac8a0933d044a037400789d5127a53f40fa8db904ee086c6f68d9708fa37da13bcdc91b2211f46e8421b82e62a04153870b1b32364c9698da881cb0bc48a085b5182a0f6403b8277064207d410d806b29fa037400780e484ef432c13b8615075201dc2da80dd00d6003c31f8c15064208944ea893d0c1e01dcab2864084ef0e648a0806b001e0c542da83a905e609ec865805d05e218fc30985a90cc6089406e89d5127a53f413b427ba19616d41918321075209ec035800f05e2198c11280dd13aa24f4a7e84f284f70ea48a090cb0b6a00f418a832305fe01dc33f82f31ebe0aec63f94c7067252cc13d837d07660b3a15dc6231cea3a0472e8e7d0b42099c3478c5f02fe060c0e1876925820aea181ce532bd90b3eaab893885771854065d55512f5027e2da80798c26361a029c59f066d00f604f85b500d600f41678615182a0c5408e815100ee08941d491410576032c02983230642140417f84a3095a01e432089d5070a1c2c19e94fd03ea521c7568302859f08941d491410b6a0c8416781f505e201dc0a88c1501ba0e144ea833d29f90b3e190831501960aec2da914100d6003c008803d07520b3c191832e85e7443c98882f2867325eca598af906fa27f219bc71703850cbe28082ff05e21a0c03c811d0c8252cc38583039d8e36c476a8edf0d1e16840e142cf844a10cc36882f10d0601e49b6958f02a204741c289d5067a53f40fa82768577014c190933d1df905767ef908481971a2c04fc05306423bf2029c0cb08fe0c8418a80531c6a0c8c280815d013e2d8c719409f862a0af404f40cb8196432c04f815d06460c84280831505760af66b388e521c50aee5b18ebc81970c8418a90cb1d91027e02983210c46432c71d4053a636421c269803706460c84280815d0e2a014c2d1831505fe09b43fb825b0d1e0aec04f900d210a032c03b858d038e42ec1c49223079a2b244858b9f104618942ef42bb8d1e168c17f82bb1dca3af479c838b00161f5c45385dd2acd0aee2388b631d7d002e14a88030d1e002a135c03723050576190815d04d6134c76c42b98c3e51a485d426b8642432c2388ed4849f1f642de85fa82bb0c840ae81f7a1963b520aec321011d014e19080531db5055e06d85f8811f11fc71b405380a60c8c19085010b460c5417f82ad0e2a432c112829d02ae3adc71c8ec918f2421c842868f056a3bac2c690bb011e36cc9c787950fbd055e029829d044a0ab419183210a02168c18a81570d1e05720abc053053a089419183210a020ab42d1831502ae057671a8eb318f2421c84282b51d9e163485d808f1b5e10ec77141578646))) (q (q (ReplayFast.packedGroup 6 0x291c05b8ac6800300048d7409586da38b2048c53d2355022e00490d0811319742e440858db21402035c5bb2095014e1749352808718dc9f78f9e80832bdc2508d84807b0614186402780123f42005cee900130004005806b21963f2a000c009008201ac01f80430b5e002c20182ff007a0654000802300a610cc01385fc80a7169c67640278b9607e2005c0430b5e0654020868f0012096c01e82ff0b461c540058669004e22fc865805307e60ce42198625049d009e17f8195001201042d1827680170104004819505fe009c154860b00160262013c2ff007a065400080410b46002438a80430d1e01ac86580530672009c21b90871cae0a7c748405385fe00f40ca80410012010c84385a3018a3a1a021c1950082002401e800100460bfc02980430b461c54529828a80cb01dc0a889ba8087014c98d8053006e01040ca806b007a0c8c25480890086024403282bf10121a145d3406580a60654020868f00120004035803d05fe0e241c5815d1e9a10ec07183b718bd010e020803d0012000401181950226096c03582ff0116021402180651006157c15f832907160cbc7a190191e15019601187b3106a04ec0328c64810b0fcc089825b0f161e4c3d988bf100e0212045c3f3008a10dc92e4089807a01040ca805301160afc401806b064612a4004800105fe0222045c009032a01ac1c4838b02ba3cfa044c0370d1e008c08987b3117e04f435881c707960d7479f91830111014e0ca80410d1e002401e80010046044c12d803f00d60c8c17f90cb0952039402981cb02223f4c045813d1e7e1ecc81e80951f720fd402285c11aca0b643ec848b08ba047c7e14095807a00240e580410002008c0ca811304b601ac17f808b04f604f479f83290f6e4bb480c8fc31e3e0fdc04a80430f25044602981cb022637ac0458dcb08763f849768f4c80a71a3c01181131d563a3421d80531bd6101407181c9106a1c448e0829681cb01ac19190cb09520654020868f001200fc01e82ff0e2a03146df83391d0d038e21d8338818b1c540134099914e559a04bc2a9055a396a020c3230082432c7e6404180d60c8c7fd8403000200fc191809708662654020814a812f0c8c01e81950002002417f85a50046044c6f58405038e072c41a8ea5052a00dc1ae8f490132460c7f44009864600247d440418b9648c2004c0412196002423f8f92808301ac7d3400980d6002473f931b00d6002469a8d37032a1a3c01e80010046044c01f82ff1f3204441f980411f5e524c0e188cf18be099c3b488350306060440182bf0a8e0cda020c06b0012421c73f40098012421c73c4009a196065401e8001007e0bfc7c9948b1a5a168c347802306063194387870d106a010441b4001807e0c5400082a5012e00246f680c508fe365c15c84711be1031604b8009007e371c3058001054a37b41918dfd007a065423d8df700d6044418a847f08e2365c6f88037018a37cc8c18dfd1bda0fcc3478c6104b6071c0f481e301ca221c3d988690fb20c042de84f5081e45b46f740c5806e00fc0048001054a37b404b832308f637dc630832102ea09aa004c09700020a9401e8195007e0c8c00480c51c1611c470c847f09a636a2062c2a505fe168c38a896525a62d8c01381c71b2200dc23891831b99002604b8001054a00f40ca803f00d60c541918321018a038c2d18715024a4b4c0048e0503ea0672092c1c706ba36e2071c9631c15031604b8001054a00fc19180c51c16038c23f8da881c700fc191809700020a9418a815d201a0d7484380772446279446440c5812e065417f868f0b461c5406288bf0d61031604b8001054a065401f806b007a200c43482bf071205740628d9905260bcc70040c588fe11c46ce8d670416143c8268d9e812f00041528195007e01ac01e83231c5e37ec70480c51baa025c96988870e2e1ecc713880310d20afc1c4815d0822359c105850f209a386a062c32300d600fc717803d00020a9470481950d1e37ec17f838b01160afc6d38809100600dc34288bf110e038c0e383cb0fda460c70b4097838e072c1ae8da6800301ac01f8e2321960c8c01f80011bfa168c0ca868f18c610cc12d803d062a0bfc1a78ded01ca0fcc6328267067220d441e8839106e08b438788690f7622ac04b85db0b5e41241808df3018a371c30587d90b7a055a062c03f1bda11ec6fb806b210e0bca000c433032a00fc01e832105fe0bac062868f0b461c5419c81250002009c6cc42f384161042000c7150b461a3c21984d71b722d8c3588027051622fc6c88da3000211d481e8d9d0892110c08f8da525fe366a092c2ff007a10cc06281950d1e1c5419c82eb007e0bcc0e381cf06ba049426b8b631ba10ce60158302824b0d746e481250fda09ac6ff42f3818a10cc0ca803d18be4c6c004c7150b46065401f806b007a0c5417f8b631b92421c15c8008818b0bac01e8195007e0c8c179931b006e382c19c81c7039e38a42388e190142146c23384a301890d7601b93908673382c2d2843302260bfc6f542f39b520bcc26b847f1c150bce6d484811c51009e01381cb05150bae21982f321960c8c01f83150d2600f40ca811300d60bfc25482eb0e2a382c01584051bd620d41db93ae85d70c8c01f83150d2600f40ca811305fe0ce47058e1d0056101441a880310d20bac64e838b0a1e) (ReplayFast.packedGroup 6 0x30a45c0876f010f4ec41018cc480d71d6403b93250192162c988830308b6552c63882c9006a35e2014c06b199a00a203cc24b25ad01ae6478093020601e46a8808719761314035886b1ade21041fe820908fe31bc6698d77089a04da043c02903a213646b040798052021c177849303a214842be857f0802011c18a84ab198201e2043c5630ac20a540ba8c41010e087403c41758ac6158414582951556159c6258c8f094605d2043c2950516323c0148433039a021c03c421d852a0a2c01491f704390a5614a828b191e158405e832500ee4162192cc8f052a02f42b385611712323c049847f03a200a4177846123da35da177cc8f012611cc6aa42958516024c647874b0ace15942b08aa7154611fc14a893b00ee05442518aaf133e2a749318c9714f90a566478561051603c405d90588517040c0fa802900f21cbc2d88093191e1544239828b19a23552145c5610ac6323c03b899101762e5213cc689042901e60498079191d08760498c8f08e611f46ac411388421d440894103820607460498c8f08fa35aa0e6c5630ac22aac05c899100ee55e4629417581722642049c09308660a946a141378b9a4442089c74f0515024e0498d42820f02ec0b94093820e00a427081f5005216dc64792e3026e110c22484dd0126316c6358c6d2ad6044a049ccbb1aa2024c422956d1ac104de01484e109ba04dc0ba8cbf03a200020bac1cd1ad504de01484e10b6e159c2b185650ac22a5c54e8a9915360a54212840919f9044e209809318e5041e85b80288207139401440878c260874a1c406b886a09e409b40298226323c043802900d6135c6bb8d6b08ea134c6aa406b810e16b40818d6f010e35ec2b185651ac21a348db8d51088601aa081c08718de112c69f40938ace159487640878206021c01481750126041c177847b2ae611bc6ad42ef810e05d40498103020e00d40148d7f08e255c46ac4175822632140818407020f021c2794103810e044c08181091909040e0848093822600a464c847b1925021e6a183a91af6021c6378025012632ec0818107098631946b088350a3640f485583fd09263542083c433086e10ec6a881751add024e6378025005235dc1778433086e10ec6a88d6f0b9611c46aa95f90926041c04942ef9af6130c8aa40938802024a0bac493088a1004259857f008d021e1d481750866021c081c0291aee11c46aa40878206021c1778399159e125c2594175805235dc1d48103005a35ec1928cbb0056130c2388d611aaa05d417743a98226323a14ad2a50ea21082104c5670aca106a0ffc17f22c1044e08990cb1a85044e014807988fe35da014c1ff191e10ac01481130ace158403b8419094212ac05d898e80531a0c6bd80791a8610ac21984730052190469295ed106a0a542da863f1b12180c67382a71fb208241c5817319f2072c65a40798b6610ac1d480791aa90ea62248443086635442d992e30ace15941d48413082a011463943a990862144abb83a919d510ae04f8d5503fe0a9464784731a8509e683b841283ff04240ff42098ac6158413c41ff8d0610ac0578623194e19043a5856303fe08243a185610ab21b2c62990a1132110ae34192f30c8203242a982da8833159c2b084ab09422e22207c051088e29421fec5670aca011421b841487eb12c46878fca87e715449c643e3a556387c5a843d984da500a1ebc109067d07ae01a81eb27210d8e8458593211641c41b143cd801e005c5f74339829e06a210fc23b2a55055e12081512af601fc041833902ad056670781b702b103a6120821f009603a47444195845e346a0c6c071046a223444787bf0c8a0634102825a805f05c41208195005e4272062c23b01890efe3179168876f0f1409a8000844b08943e140bf844a02fa066c225019905d6112817485fb089417e439b844a2bb21ccc2250b210876112821c810f089404340a5844a0292051c2250145051e1128146828308940a040a7844a029a1cbc225072d0e4e1128392832f08940cb4395844a0e521c8c2250ad10d9e112870886c708945b9435d844a260219cc2251a450cde1128ddc83c308940f0432f844a42c2195c2252a110c9e1128616824f08940934323844a18e2190c2250f710c56112842c861b08946ab4057844a015a181c2250c8504161128104812708940494047844a011a180c225107d0bce112879e85d7089433c42e9844a183a16cc2250d350afe1128586857308942b642a9844a15aa14fc22509b5088e1128222804308940104215844a085214bd34d0d990a4e00491ae85174a14265950084f70b74354812f007d09de9b9800907e109ae5c180b7153d096e11a91e4849f09d4169420b846e2d520fec23b0c9a035c1fe960e83f30c14183850083ef175ca398b0083d3089452580c2839353042f48db483870dcc1f0419da0f612e20cac2250482347a00ac16f0029060e3548d1c83031e0c2c0415da45e0caa0abc2410f1d023e0048264807f0024193400183ee00046d8939f1dbe00046d88fd11a7600fc0ab400180023b84047805d011601520abc5010db23b420a5c00b00a90006000933d1b6104f611281fc8003432c76a805d00020152092c5d105ad044e3098c1282233d7c0a8899d017a271a072ca7116922f2c1df8a6a81c70b4c06e82d6812f025c7a782a71d5d03162f78a868133)) (q (ReplayFast.packedGroup 6 0x14cc09d893f02a2037455d9249270104ee078855d02e62b1436280c90ee62b140788ac3035e08cc47e88ff0a6609c44748577111a2224445888f109621d443d88590c8a03dc07a92c7019e081406980d501a2000c55f8ab30cca15a4228873b087a12241918115001a1e2c41e87b3119e352456384a1157a477409d83bb059a2aea191c40b0a2e513c3a28747157213f4ad58ac1158e109422d832309fe3fca21ec40b08ae114438585330c4611c421e85170e8a1b9c27e8ac1083a12ec9ab84e11d0d10f631188fd11fe04543cb88a90ad619a42508635157a167421e456b9a8a3f1a2b4c2330aee222c42c888910f606bc474870b26fa145424184870e8e181c08a85a50f2e0034454883d0c6a5304202419982a206640c987628acf12f480e4385870a05442b2c0c705b50e160a78e0f21ae009caea428d829e05440fa959f03521d94683957a83f721dc3d684f9040a07ec07b428b8e164c04145416793560e1425840c58972540c25d40b5a56227c42ba4063847631d441588cd102221d4a8b8775159e018c14686c328a203142f088c1120a059c05a805d0872472c2478b22816b1b0c11d8c75105e1eb441588110e4a220c07a820501a202d412b8332851b08ec63a882b0fc6545c57985ef00e60a32172c1bb0901059e172816727311436067820311e20b22280c1f9060e4344740430783f20c240004305860a140400083071d9d0c161828f57061e3db2182c3051bb50c9e9e384b085d7002402a429b855a296a063d0d10012026e03b8037018e026c7a3950f1fe20bd4286805483d31e0417540e981d20a6a080c10103d102a619380a883bf040484040fd81fa077a20cc00b0831070e11b81c28ac7086439142498b7609221ffc53d0e5107761b281dc85fb0bf401f42b985720ffa262cfd100a90d8e2628107017a2562112cea1044a0d8a2b0c5f72335157e6c7927f0406457444545539d0a3c8a2a5c1af04e1020e04190d28a5f1bec2a793508313223444587bf0f92062410081d48a4326ec2f489b08a3f17bc724447d88fa557c57043bf879608cc2a2862f077e1d1cac6451d8a923aa2031c06301a6465221bc4370be9146e8d7924d0e71144686287ce88531e0468e92450e650136911807703be062a019c78300ee12ac019808d009a10a4ac2440188964b8c01984b3190e16342db919100a10a2e31980c91cfd028e16d828b0f0203f47d18f412b3e35e405182c885170b6c3c09115299a07d46bc828b05910c5624984b3080214842bf857d008e0c520c8c231047624d20a1c1930332255a052c0a5028504de0c881368a0b2ddc03b895c831b063496244f7970a2e044198b6e89eb2e6c2dc8b5087cf1dbc1f3871e89cf18b43b586af09ea2db4336874509cd13d635787490e8e54a484144e7a17a1c7220dc11f0c3e0d9a197c15121862bc425d405180a20cba154d14f02a2069420d82a886970694aea802d1a250ba608690f8837f430c0df82d713e616c431f861306961cea0dfc0dd097105160528144810701fc04181be81470ba489080a3270e0b0c9c18956820f02e408344db8cde424488c44c5a76605ca261c23f12fe2a42258ca851bce1e3468b44af849a4b5a24cd19d296d044e2a48112891f09040a792d6890305c4905440981e202e4046840880eb01d4824447daab65582179c10105e50ea6747895e81c303841d48b2c88f709b47fe44778c7e12e4309873a88eb33044f9446f9ada4e9a233c97912891176067821e888b26f431689ba868f00e482d424f93920dcc5b84149ab2a03364de8373161901ae2ad845d029211141a795a5006a0b4c16d877d0cba085437b806b0e72077c35c834704ea0332035c0350efa197410a95a523a6093c13a806b1f0d00d688a80351f4505262ad81492a3211761a795a5201d05261a7844501fa156cad28fa30182003c00b86e523a103061219213018205240fa4445869e569405890dc886f03f44f9443582ca08d40388b44886308b41b69422885b1d1c8cd442b86fa3f42213c1512b85108e0aa8b8e88370834ae94419a73e015220aca35156a250c5748aeb13522b92209c24b02de13da204c0c91b49101e205873a81f705440b8909d21b2068c0288c8701f50ff611d8cce87af187497343a98a822ca21cec4b3011a321c56780c287331dd410f439186ee4b521a5c44700a90cfe33e8214865f012c24e4325842a1bfc197431f970205cc5b291c917090a7e34c8697053d0bae37e839d0586085215fc77300de0dd40bd41e591d60b5a036c4ad00d9077e35b81e50efa156c42481df2a324b920efc55b03ca1df4424831f1af2567c34e9115019a077c15f833704820e1c12742bf8632093e127834a83cb156c16d81df8d3a09143c083f1231e0c6490982fa828303d4082c7ab2a8503f6393872b006a0bac2d882e90c7d02fe0a882d6806b00d439795c0806b1a0c34b872f057e07940ef8035064a03f408280bf02824c3436a4325857e139c34184af067d0afe08486830e5e567c39582db048a0fc415f8d390c2a0f5a181c427084612ca177c15124810a560c9819100a9051e393872b028e0e42145c849199100a60148600843b00a43cd420980521d320e8c029113d0736014889c82eb00a444d4137809a49ea081c97f18b25884616897d24fe363c445820324a9024e6238989153a) (q (ReplayFast.packedGroup 6 0x15483f834f17820cc407087730dba23a413883b32651038614382850665018e1b885eb230e0fa43a48c888047010401180630f02091413b85330082008c03195a514aa0104299914103e9030e8b0805480c7030c084853300c60102061c0410a661594031c1f529624dca011c53300464bf402080230a6603340704023808205140ad80f301861504011914917fa09049294023818615040798149162a01040a2815b01c206ec584802312a214cc0e180cf03a60904663926d00c62b120e9cb15161214ac4dc41c383862c220a4c0230186150407982db161225442508b1d01ae05220e1c951029347a4562414581e6030c2a08d95004615044a881450c662b120a2cb090ede08ec56280bb232504fe10192ca81e7008c16d96170081030e01180410a6625540618acf25fa2c340a480f32c2e2cca079cacf137a14ac0fe8b19093e2c82061c0230a66010407080c3019b06ec9158245074e07c2061c95516622c34acc80cd047a483a011c0410a66054401180e10376030c59889bd01ba073c9e48b0c8187008c07080410a66150406181bb01ba073a061c07701e62c54597876b02a226e409f81bb0bd2030c06e814481e7037403b8b2f02a226e409f81bb1612073c11b84a30c19030e0e1882b105221d4456820d259e4b6c38e86a919362b9c0ad84ec804701b40a88077095a008c59989bd161a0a842484023808214cc256806d02a201dc0e3853b018614840fb837301e6044c0dd81cf038620ac3df8875119a074c1098b11162e0e340b286c123aa4b0c81493530046414496e904c83a7070c41588750bd22c948ea8439282503ce0798b12818701b40a8807701862cac4db8491160d030e256806d02a201dc08981bb039e051406189b5088a26c436081d3201e056cac141d3983a0192061c76903860dcc061882b105a2c9446688b50c5a4af20a2c1cf00ee17fc121815116022c2c0e9815b03de02bc0a241d3a01e139c56f41cf848607c40ad879081871c04050c12f2b0501060208cf3014201dc0a8806d095a030c2a38a47132628ec51e8f730921030e0208cf3014212b4036815100ee292459989bd161a14f43bc822d06461b040a482a127d6073c98540a1808233cc29980a1149214ec52192fd018502860208cf30a8e14f44aa8323165a02e4299895525fa2c342378775178a0284a9880d7137a20b45908181116a127c599807d054219ba050c22f0d4e0282061c9311476030c4c9850f065a24c40e98a4709564ccc51e41d386e614ac0fe8a3d093e28fa061ca3b0476143c196824d0302291c31680c302aa494c51b84fb297a28fc415849f119a332c51e40c3947628d4499842d1e25028606980d706e6070c36091d5105620bc1fe93eb00e221d40fd8fc92825010610b80a10082030c29990e903a61bec16d90d506a1085e29980c321d214bc926852283a705444dc82170a5e2b145738135078a074c4dc84cb1646059410688790f8a10c20e9c077165e2b1431880bd02a226e411686fb259e14b457d81ab03a61f2c3f9913105220b2c56a421782a226e41168077165e2c2456294ef234202f4318882b105e21d43e6885b042e06ac0e9812f026a2b9c35d820d205a13c422884030909085e03b8b2f234220ac43a81511372402c106c4bd09964b0c59140c38a66133c06141c180ee01947788b0a828b17a40848ea081e717a459540c38a664bf429980a10a7a126416d80c3028a2524580906b11b2044c4d78b0501e6129458141458462030c46c8113028a26c448b89b50172324410684a522fe26cc22880d7081a458c24641458186236437d837309620e1c17890068187253c58980c325fa2c1a061c8d90a5626da050c041148a45dc8ce80a1147a24c446c89930a5628ea050c8d9132612ac8ce84ad093e291c51d89310fca28fa020c5330a863dd437d80411326028411c8351148e504444688cd0e721aa435d8a3506da05cc8148749298902863418623132608e452380a10186504444788b50289030e51e8a470c4608e42518ec08143291c3bb8623132608e42b88931014228f43628173246e480c51f8a330cca03b40618a4102ca452c64a87491116223c92388590c8a22d420580f50cde12740338d6508ee114481e859b262e1212061c4cb0a12107496788ea814315c4af040418a860544498823d0082188c0508a470186504444788b50381030e0a889310d8a0f5c02e90cb14bd028634180418a663dd437d83510a6615c47ba854302a224c411e8217147a01042658a410e721b0435484dd0db619641fa85db0142030c46b84b8842f150c523853302a224c47b98e4d0e71070651e81459ee619bc523404180821ce481686fb0a5a083410b8145069e01040a88931047a1aa447c8a41222a43620a2c1a7034601fc0a24041a05a07047ee804109421fd2020c04109d10a36299828c865b29040898a4286472cb40898b2683b346cc9fe91a4827704ec562853303b22aec87e854f08dd076609d854f064624fc0b98ac51592076455a825787921db439a928a83b305cc5628ac924fe223c322888b0f922234408876d064624fc09d88ff0d8a4a2c0ec91190406081406980d501a2000c55c805d28ee1a04472812f156e0b7421289a5030a04c4198832d0d8e095a212c37d03490c8e09d8173158a08cc03b8ac70a9e50cc564413b958a) (ReplayFast.packedGroup 6 0x44ec13d80b4828b01a44e895dd112a20c4a9e8b77000e2e443b9888d119a02545a888752826102c444887b0a8208e40b286812c062dac3a983d1028a2e5c77691bf03662e2c22895eb043905160038b9100d227443b995dd111a233404a8b51112a20c4a9e8b772c061d3c43a92c3097a0fca09fc375158d020eaeb83a7242901fe5bb8007172243f4041938080d305444b3806911b22e7c3b48acf00fe13545bb9531105e05cc05fc547212901fe0a8896700d22b3c0b988d9173e09340038b910f0e47d406481070c822e5c03f841316be0f4c0b487d31716127c75188d10bfe0894136406986a605145a890eb173e0df41258069017e05444b38b9b047a4b9c444888f103219141f8875102922d7c0b7922d0d020d2402e8b6b05ba04fc07c414986a605145a8837d02f212c20a2c353017e2e6c0a889670ee605141bd8b5f0292055c40a41499736001c5c889670292234c0abc89125cd05261a7926905ba3b34958414585fe0d4c05f84130cce12c2034c0bf173601a45bb814916a205141a7951682930ee41d283bd04822dac5cf855b24d9051603480bf000e2e445bb84b101060d6c120925316bd01a605f806916a20df420984b102f22d7a08ec05d07ad01a612580bf00d222941f88b9f0e9e0f241d8817316d6043c94a406997361dcc05f815112ce08f40038b91069e0dec5638b5f29462e0c0348b9f07921abc0b980b50a6606a2034c15112ce2b1c5cd837b16be528c5c180bf00d205cc062c55b035101a61a78967038e032403440bf973605444b3814f02aa05cc5a880bf049603141e48b9f114a56a4333811c818b02fc0aa8b51029e05cc5cd8145173e1514062815112ce08f41a79440828b05545a8814f02a2259c375834f023b0664034c173020e150c0348e9e818b12c41b58ac6817f05540a78b9b16a22ddc1dc81730a862e6c87e8b76800f432c00340a3ab624462003c14913a205444b3800717362b3c0b988d902262e7c5cb80a316ee041c97040a3800e2e6c0898b970292274446c8b9f159e05cc03f8c81085612ba03fc15112ce08bc097815503ae2d42003c07f02922744003855b0145001e05f814913a201fc0a8896702e6001c2a78b97020e06bc3b99477269604bc4478645223201740d28079069e0512003c17300fe04745cb80bf029227442b88151018a12ec25c9035083a1d443ac87732b424d2c25e888910f63e8c39b944f0d6e1aec0038d89221e2daa08ec14913a2511426587510ec21b3c81684e909d60ae40b640bf8292274403f853302c2028e0b88151029e090405f848f034604741bd9101014501fe0a489d1173e01fc29985450a6e05cc1728b9680ff055c03f8b7709aa43f20bcc35f158d01fe0b9814913a2092c03f86d324e60dec83f844701f501fe563814913a213341258b9f02a2259c11e8b5f29462e0c0bc8c77213a04bc0aa901100fe2d440cb831103ae2dac1d18b9682f305244e8815112ce2e7c1be825716a1055e0a489d102a2259c0b8814f02f20d3c9c08b7706f62b1c5af94a302ae2e0a0bcc14913a20904396414982f2259c0a48b9b04724f8c4478645158e0dd4379417982f203745bb4179829207720b1c37302c6514436f820b25763a749a941498292582c0a48559173e091c5bb82370aae044c5cb837318ea20bc412886503122e0c29584b112ce129c5c5853b08a63f8c99d8178831315645cf8113172e1bb483d8751093e12b45c5896708a6035c29d8513091a12f4283414982e608b40c48b9f02922ddc26a81ad16be0d644198b9b03f646cc417882525c214fc8f78479234906b60c48b9f02e605245bb91b3105e224474d83731736044c8279323172d05260d68b51029206245cf817310de07ee0898b96835b0524861814903122e7c0b9837716be0f4c0b1876902262e5c03689670fa62e2c24f8b8311a21c0a0a4c189173e05cc5cd876d035a3a6c44687bf102223340a4837703f505260c48b9f173605cc0d68e9b1112206444688cd10221efc3b6814903f72d7c95d86c32566496c5634149829241720d6cb9b02e606245cf93f916a106260c48b9b233a45dc24c8b7712ce14ac5c1418983122d440b981f116be4f8c444889510f620c4a9e8b770d0214bc5b58b97035a1bd429c8517097a413a0fbc82b111a54f4aef8b770a5e2e5a0f8c36103df002425841dd997a2e6a0c4c1ef01ba077417f817f03121b4c27a418992ce07c40ee8b9b02e604d41169465172e14e4aef8107031107c61b48ac683df07745cd8b7707724f220eec173045a46748bb849916ee259c5c1836507720f84038882f03ba1eb493541d38a761c7a0e1c6bb2771052616e82ed259a2daa0a2d38116ed03ce93488170ae9020e5bb83b916a22a4c26a814501e60d3c1b9808313a105165bb8b8306a64ccc4e840f3a83a0d6c5af4069a26a2ddc12b8b9f047a14cc17f877325a215dc4e8888d111e56a43228ac716be03d4adc92c70d8601a40678203040a03ca084c577239a09c2079c781119a2044039806f00ba08f407885330ab60324079810913422a7c552805520fe0d3c53f847501c21dcca5486dd15521aa4433903482130b5c466881100ba04244e8907f00aa2d7c1a780e106621dcc16f86dd265223a2084c571078a01541f5808904ee360c28083971cb903ce466881100de01744f68a7316a2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c41818c29005e2a348c08b6e835b308c03b897d01ae08f40b7834f0af64dec447805d0c8a3fbc0d680f683a354e455e41cf86e2252a0e0c3c12c6506ce2a3851c835b3e3c5b7419781762dba0c4c181184d0616117823b151905e606a80d7175d03a66189022805f03a4017412d917a04b2086c31f12bd037e93388dc81670ab405940dd81ba043406f412d89ee05ca094c12d037204a20b4c433062a383209cc3bd0271059e318909e821b04341754163889e12ca0afd1ad108e34520aec4e30e7105669ba84ba82af0b0c1ca41538c3e19820a6c06f0069052e31685411a91052600b80112685051e0769370828b052c9e08d75028a051c125800b114a05220a3c145029a05440a384e505b617cc1a8414d828a05262d5815522560a7c35e4145801611340d2413f8ee64cb436e4127844e049a099c009070d00e601c815c81e74454111407fa34622e495c404580fe46d402280f2826312f48a94125829e056208ed18f05262292084c5412045040e3b68541250d03ce3b783cf2a92504c32386c10b3e444c2e086ab1142228c81e87d90dd2224c32881d081b70e9c0cc815e81b321541ae40c580ca430a049cd2f082e024ca7c810327022a32060c219242101961be825f004e019204cccd51569025e04c80971d0102ce79582a71cc90196125815325ae004c1be90cb04c2360c2c793d706f60df4125815325ae019400982610b1e162c36a8d83219605445c780b280cb0df403240b5a0ce053cacf40b3897622dc13c4099812e351a03ac3eb072d0196865924d01b500d60328b2f006a254c03a8b3301320254003409980ea2ccc0328b2f000e026458593ad2c65026604c80090962026452380b302b60194597803512a60d3c05a89bb023a069205ac0350132291c059815b000e01d45998065165e254c1b08af50d022bf41da8001030a0f5a059c007006a02ec4a94099948e2ba404c80b306da0d544dd8af5029e104a059c00700ea2ccc57483c70d5e0194597803512a608f405989bb22be14dc5958fbf11f22bd49318b248167001c03a8b3315d20f1c01a895300ca2cbc0598b2b0dda55a2059c07516662ba43578a47006a254c0328b2f047a06ec2a8848111f22c9204cc00700ea2ccc57483c700ca2cbcb198b0a812b15142af407580ea26ec1778075137602540598a4700ca1e745748099006a254c597823d004602e408440b3829e031204cc3c5158d0256032809480eb019401a84bb00ca00d4597807515d24f9c57a895325ce222442e8099164a498c93995031656102c58f845326d5026603a92d9006a254c0328b2f02fe1e7411e8c2f11f2202c354843680eb002403a4095806a12ea03ac4b1006a254c0328b2f25ce222c3e4802302fe08f40358c83148e14bc05c8b2b07ae06bc0c281d480cb01d42ab8065148d01d697e807480cb019403ac03505b501961299207038e2ccc00383cb006a254c04c828b000d00d601a80dd161500d601a8a4707be01940a88075095a320c58b8095038245dc0898b3316564c8c8274075965e00d4a789088806b008c1ef815100ea00d49fa80b30aae0532059c02300ea02cc320807d1f5502ce03a8b3307be0eac0e781b915f901d60a8855900d6545c5974035806a2bf4032823716661bbc1d58b33004601f48f8403583720f7c0a880b31666156c4308035024a01d406040b380ca0dcc0dc82370e1602cc0ad945d27ee1b9c299800700fa0f92059c06506e62ba41de9299105620a446688ad004650fa04ac17f02cd01fe11b915b18e901d6007801704e64742034c069131a03746238cbd185901a662382bf1631001e03489d1027e01a44e88007172201fc03a8967095a01b45c1933316ed01d603a8095038e01a44e880071722041c0598b83233a127c5bb8b8b01ae0e62059c0710d221f04322911880eb02540e3807512ce041c0648007172201a44e88b9f0a8e05946458e9f0a922e5c3e98b8b093e35d4468923f081101d65cf8769095a01a44e88095045a001c5c88b83158e234403a407f80d2274404a8007172224244838b9b00fe2e7c116927f111a1efc8da888b10b2222443d88cd10ea447c09881330eda150c3608fb50d561ab496194132a92011421c85c1016a1324438886d001a20e42c480b3080a116424140b5a34a40cc22b931880ff03cc5a88b9b012a071c2a1807f000e2e4403489d1045a059448489070e1614bc5cb81af0ee61b0405a8575227607dc4108889026604c43df88750b3e21748da9413097e1ac40228439262a22fc229927501b2578a079cb9b012a150c0038b9100d227440b28135227502b62ad851a812b05cc0038b9100d227440b28095173615645cf8769015a2ddc11b864706e631d402986a9105604bc2ab887528c613b2056c173012a582c5cd4095800e2e44360806913a2059411c8773012a2e7c03580f316be05145bb878109be580c5cb8b510a6a44ec41080b5025e0c3c46886a90ab610dc2fa80ad1ea905160348095173e01ac4e88007172254f49c0882b0a6a21d45cb8567258503ce0038b9100d227440798b7705ee4ccca9e882b0f7e2044466816281e701a404a8b9f00d61dcc4e88239000e2e440b284df172e14d489d80b501e604bc35482dd061200fc5a840958ee601a44e88239000e2e440b295dd0a822234466809516a205145af836101e6) (ReplayFast.packedGroup 6 0x191444793e2808703741ef817701860d3c0cf80eb0086014c58a8989142a01bc0c38645105a14c41f4405387be03740cf80eb0086030c1a784a500a6042c322882d18e9042e06e810b059e400c54b410b830a4462029c0dd033e03ac06186831272014c3ba92090752261a029c9390f060ca44c6854700a6261c49c898d236620ac43a892507be0e1c17f84210a92261496184bd02324b3c08540eb833e030c1a780dd034612940a68939130603ac417882511b226348198181130d05360d188d9033e068c1ef80c306f20b541a7823b07c220bc06e8775029a06a4357823b0f0643dc0c0853307ce02fc54d41a9817e29aa0d1c0c306f2067c1a7817701ba262454e8bdd01d60eec41781a3017e311a0d1c177033e2a74061837917ba0eec1a780eb105e068c62080dd131214f484a41a38d06153c37d8350833f067c567817701860d3c06e8989047631d441787ad0346520c5c041a3833e2b3c0bb80c306f22f7434181a30352311c0268c19074a1df432d834f01ba262411d8c75104e206441787ad0482033c06a8cc7176206ec6208b810dea02ec28680f5067a01741118563091e469a0d4cacf069e03744c4823b18ea20a4456837917ba0f7c2988241077a1abc0e98c41233e06ec057845d198d068e06e8177033e2b3c4c483df018614c40b7834f1872584c02e9066833f05dcb0b8b1501ba262450a806f2786030c1a78c75105e1eb407a80bb1701063e05d923e830f446454e4185832e283c0378b0e818705dc06e80c3030e05bc0c28988830f1dd4061815107be00bc0bb823b030e31d4252882f153a1eb405c9119043e017410181a5025e055491d8bdc82a305bc0a84187818605bc2598185849a00cc0d34177aa2e0f7c0174151802a3fba0a6c98d029a0f7c01781512a2e311a0a8cb19159e129450c954701ae30f20a6c23b07be00bc1f4882f0f5a2a840cb8c3d029a129420b414d84760f7c01783e9105e2a846b89094826305e407b411d8d06156c1a8406980d22862088c23d046a06146148acf140903c6616807712fa00bc614823d11f23094a218533031e2a22074ca89228e47ea050c95f0c66263204fc0bb0205021e91180fd0e7101b606e82da808b0114027c0dd097501160368c2b0eea013c6218045153e3a3c003404582a201b46158acf142e08dc0438c75105e20943d6882b0f7e15646248557009e310c4888913008a30fc83d8751013e573c07a8203040a02bc0c3812f26fe14ec098850a813f2b3c0a68a16808b08dc63a882b119a21d43df8831236a01bc022406d809e310c04f855700da262c2ac8c4917061904464853b01763aa41d395d718360ed47d5409f809e2e0c1298c43153e03c46248555023a01b460d853d017a03241d98e7a80a708c497081d9078611e48f7404f80a630ac04f804f1892156454f86fb01d2285c0898c3f0d4e070c5ef4053a3ea027a027c0e9013e044c61f8549009e014c0668c2a80a7285c3b4816506e6028402940e9813e47d42138c2a813f173c0a8404f81e22a7a020d0cb1f2e010423f8e7d09a609b2020d0cb1f2e3ebc0208e7d08e6027c7d04041a2823eba00acfd101d2543c0198015009e12c200ac0e92a1e01dc00a80411e7612c2020c0e9002a19a4a87850502fe545c1b8875e802b03a4a878111002a179c0208241029e494a00ac033008203a411e80152a1e0174a8b81770ee64b9c9748e1326f6223c5b8864511d603e406a8b3682ef067ca8b8b5729460202088c0e9002a543c03b86830cd20174250844b0222053c120931d0352494c2f385330ab64e040d182f5023e3dea088c0e92a1e0174258918b049d03a6074950f070903a6258806b0032543c019868300ee017422580c70a9a03a2027cac506e22dd200ac2e9009e543c169801521e503a6924825101d2452207dce6903963dc200cce85008201dc57880190097294468b8fd1002e012c2c68e1305460bd200cc0312196010457880c70d0e12c403b8019029e00bc3648467146e02dcab14019818e010400c8241224e48cc131825f1a76163c17e4019a196010457880c70d0e12c4341807701f634ec5288fd10cfa1a242078019007e0b640c589371a5e11bc830956281f7432c0208af10d0e12c42079305005d010603b808c80674e7c03b84ab094a0e740468fd1159e09340bf8c870066430c07d81110082558c0bb85e7146e02dc233417780ee494c293804f063605da07dc0770956023412684a5261e4cd42e980fa82231dec0888e6e834714145bc80f5047a1eac8fd4197817248e2078c0f102a303744c540f1800e0f2c0e380f104d60a2a085c98d12f61dfc49c4087805e523a020d40702a200bc16d403da83a52ca017c10b280e05545fd816f069e010402e803d0a6201dc01781cf034609040cb8cd903a10106017940717f605bc1a78fef032e00f42988077039e021c1b88040810f021c0e8403d97f6501c0b7810b069e00f20cbc371147900be5fd940702de042c1a7802f007b0554ac2402fa80e2fec1a7802f007a57d402a403d80ee25f4614823d0a6200bc2bd888f0c8a222c42c87c9111a21d46128bfb280e042c58081ad0cb600f45468c9f00ba065c1eb403d8d8208f405c8543223203dc14380cf0406081436d849d044213e42288115007a120a017cbfb280e042c2988c29035a0d3c400942b181e)) (q (ReplayFast.packedGroup 6 0x56204cc0dd0131064606e8190839f037426141bf81ba06fa0e5c0dd06c5070e06e81e48377037420a41b581ba41620d6c0dd0d89022606e8088833b03740ce41ab81ba0ada0d4c0dd0bb1039e06e80e6834703747d6419f81ba35120c7c0dd1c05062e06e8f5e8313037475d418781ba57da0c2c0dd0ec905ee06e81e082f303744bf417781ba48fa0b1c0dd294d057e06e942682bb0374496415181ba25da0a6c0dd12d504f606e896c826f03744b9413181ba2472096c0dd127d048606e894282330374498411781ba25a2088c0dd12b1043606e8918821703744ae40fd81ba251a07dc0dd124103e606e894c81e7037449340f181ba24ba075c0dd131903a606e894a81cb037449240cb81ba25ba064c0dd12e9031606e89508187037448b40a181ba246a04dc0dd1255023606e891e80ef03744aa406981ba2452033c0dd1275018606e892280bf037425c405381ba25c2026c0dd129d012e06e8928807b15440664019a2c23f4406e8009065e0b6c02680090552093406e8c8706960cbc865800900324e7c018905701ba1b24742804b007a4bbc0b985e7025a03ec769404d83360cbc06e81371d0a3f4416d831b00320d142f384b0809340c402a404381ba12da01ec0550d061aec9ab86f9031609fc01e82d3008601dc64384b30546154a021c0770d761a0c3be827f0cae100443393570bea00f422380310086095487a907d26720c02021d27108460484677403d807a010c35d84c48087360c01ec0eb0d0634743be8077007a010c32b803f10ce012402a803121ea41f417491d105b101260048043a19600f416686831a3a4d5c26283830722097c0098b8e807b00f4341815c807b1a0c00f80772062184425087e71f8d007e00f8077279500be0ef8054803f026c03b80c9074e35e4acf86830e7201dc07e8559299a1a1c1a886fb01e6422c88a8765003e091401c86bb059a04f400d834d24de12740b1401f8d061ce41a886fd01e642ec03b80fd05a65464288801b870601941c0400181ba010c00d8783094a007c01782cd2186094c1a783770002260c5878bd9141e05e411a806f01f21ea43df91b5186a41ec9039263152e30f44378c36800300bc00d90c306ee0374021801f000227a401e84a5059a03744d88783247e0124142804d0d0e0102026c3c7078a28642ac82ce8093037449280bb13b234548e187ff08a61eb45098131045e14941674001805e006c861837701ba010c00f808d0d060124000896d12be01344c6855901923d7c49c83c51b2d013631983c71bf50006861837712da1a0c91f80010ab2263405083c70d5e360c7d94001a1860ddc4b6923f059e04d41e2903100010126017801b21860d3c16680dd0086007c252832902f208d4026890312022b44029805f00ce01843d2885d235a486422a804880c303740c7813080930f5485188731a2a211c024962d25861f8410e81170f2d014e11a80f90f521e943df90a310ba46d40af404d803600bc861837701ba010c00f806f007b430c06e808d094a1a0c12f90cb011609840088ee7082100be06e80430036007c04684a518462c044be8a0500de035c08880f90f4a00f443d802f185a2dbc34180bb0c66031c6d3402f8ab200bc1c3403d81ba010c00d801f0c2100be3c186830d761a7c0c58c27254e4764607401f894a03144be8c23018a04445678a8d017248e43d2887b11b203145678a8d185a40cc0c4401b81ba006c1a7801f02a200bc01e8abd06d62d248758681021900f600f801b069e00bc125816f0032069a00fc0dd00360d3c308401b808603740298b0112fa30a4088801b140a007603780c28037010c02980dd12fa0444614803d0d0605441bc801b184a23e435485f52351006e021805316de00f40a883791796013460783ad0a6203744be81111852006c18681bb184e1bd400e80e91859007602181bb184e1bd40db81b503561b4c0a8837917960eb458080dd12fa0444487890d0efa0f6c33e867b100209a414b801d0b36007c05d8535204656d42bb851900c20344446888908ae1f8c40c8289071e178c17182e121fd006e3698c2900d21df433e82d3042a0b1437b801b26cd01a6067811116de027c616404d97962dbc341804d2a4a46a40784053807a014c032815080a700f406e8093011a1e14b01868300a611f407283c7075a01a402680ca81cb1e14b0183290d0619a47d382cd0d0e3e942ce8cb31f4a0f743ed8f1880a7014c6fa409381262e02029c6831c460ab40638da0807b014c06e803d01d6285458a898900de2a740c387a90f7e02345c080b701ca0ddc56540e581ba262450a806f153a4a445ee9605078a08043d74053807a014c07280eb80ca2bc2072c0dd127208f4167899d01870dbc9f1405381ba014c01e87850d06024c061892527c62234445880d0f92039477a896d078a04d45cc8313130e1aa439840e586ee12c2061c053012602dc119803d01860394973888f0c8a47fc16689d881cb01bc9f1888f0c8a47fc1668ad0818702dc1eb409381ba257c4e3923f0ee605ea029c03d00ca12c201ec04318522a3401e8645111e14c492f403d80862a3406e80c300ba014c614897d017256e4101853128ee09c4097803d06f2039201ec05321f60374049803d01c9030e06e911912f9014e06e8043151a25f45808a0500de44640218a051852) (ReplayFast.packedGroup 6 0x3bea016c05f02d600b405a401f800e273c2f5823d003d02d605a9115299a137c3c0824520d202a40f941f780121f720fac0f10c5e05720c9c17f0c5e01120bfc05f01d7011458c80eb143217ac6ba817f17c207946238acf154207dc020417f83ca311c07595cb143103ae0fa829302fe011458c916101d635d42f581931c5507de1e28b8483eb07fc02a41e58ae2013a0f1c5eb01d106962f48034800300040d24045800201120acc00102b100d60008034800f000400341b7800206da0e8c0010d6506ee00081ba838b00041f1419d8002067203ec00100f9070e0008ae2837b0004158419f8002067a0dac0011809069e0009498833700041fc4193800223220c7c00125b106360008aee82bb00040ae418b800229ca0c4c0011781061e0008bc6830300045004153800227820a6c00117c905260008c028287000450e4133800228aa064c0010191048e00089ec823f00045f8410b80022682071c00117e903760008a26818f000460440ab8002282a027c001009d02960008a2e8127000462a40818002313a036c00117d9017e000806c805b1554000808100be124c016854f1ace439c0e140818002017c24b802d244e054c032c00101c500b635d80010d6e1554270804f00be442481f88d680370994091401780be000600b808f0001005e02a80190896000600080c70d063f1a000c0170942050c0498403002e1a1c252834f0942006400d802d000205dc71080650bde2b12032c77300ca17bc0964065a58a063444689a510961102000c01b002e1284000817300ca00b434384a5069e00640638081014a4e6c0da85ef1d410296085818900e617bc6d2402d802e1284252801b069e00b2049c017094a0d3c250801b014a00b65c08093005a00040b040a5814a005c25086870926006406386831f6d029600b84a10d0e129400d8493003214cc706802d869e024c03294f8802f005c00493cc802f01549e68c7b219634ec01882630b1a11a400b8149014a339200dc01b018e1a0c798401b81560b340c0814d023e12848718d670e0e129401686bf028604cc000818b031e006c2f793f101b906060c0811e829b047c0a68181894205c600c8a58829b053408f84a10032359c063868718d227ac86590311b0633920a6c0ab059a008c08f84a1094a53dc08f84a100324bb40638687219d050e00c80548147150c0514113a5fa155c65340db93de05440378aea80871da42f580430e921d1c46586dc80871da433988b31162233445681d08067044c0198171054a0a4c7e340338226064c5678187008600cc1528293049a19640b495590299010e152811302aa036c149818100ca0dec97e87870086050c0cd82828287064c1268acf0836053424b84950c36118c2308021028606f40e2419b80ca35d41498acf07b2526468182b08303044c0aa80db03260934567818111b20b520c0c29305063794633814da44e0d9cabf8956822709340198295034d00ce0cd803300da066c8614015802a01b200fcd0528221d2456e4015802a007c0a68bcd0942044a0a6c01513ce05340c0806f15bd060600f8bd3002a279c9f1888f0c8a053411a90028227078c5e5401f829a00544f384ab179601c411a84a5179a400c3d2887b0f521efc21a8bcf0cfa1e0c9498bbf0da60854b0b86e714d2007c0898bd0803f14f48eb4015802a007c2528bcc803f053400a8acf14d2007c0cb87a510f60604839401f91b200565e9801514d2007c5e5877303c9007e5e9814d25ce223c322814d003e44620f2c571002a29a40a684a1179a02e42a180d72b69073e316853b090d068e06b90f0802b00545e583390ab6073c29980af002a2f2c0a78bd3034605345eb91fb111e19145a392c7179a12845ea820f01be1aa42998bd3034647ec4458859111221ec0a6855117a2027c3198203091216148a941cf802a04945e5401f80e62b7a00ac01f029e00540e741e397a61dcc0a689e7258a223c322825b0ee605344f3807103c64b1444687bf040a4a040358bd702122d1a082c6c1248e081408241e394d2279c9f1888f0c8a053407a80b7168d07863a38c8c839f10cc02741a580164a740d241b78a3e14820cbc22f032d06662d394d482131db4084410f829e043a023c5af008d051e332814682f71aa41834171829e06620b7c2931f9505ae05a85f48253053c0bd411d816a4302043c0b5010d030687281d6816b15640eb40478b6a092200fc43300da00060048001029e090405a80c1003e078c023811d02d605c4217858b0b2a2b6c825921c823b02d40608acf0966000424d835c8183006490f40b5959e12cc32d814f016a047470780c10b1a4b8c86b411d816a2b3c259865b10fe0d1a05ac06507022b3c259865b029e090405a8e0f1fda48cc0db80c1093a186c08e930724e64d7205ac16f159e12cc00080652be60d72000c14f03ea007c3438000805b1a2419f40018012019400081292a4100060a781f5016a00b486582bb000105e605383350591041608295b8803705e411f801b039d077e14081d683bb075c341828100d907668bd8e6e83af1a0c02781bf8d060a4c0df806c83ab23a410195b4802b00540d241d38d5e234c47181d18e7a4382042c0851da503ae50c8b1900de03aa033c62d207242f47f5401b8476019a000c0010035037606e8f9c810f0374043415981ba))) (q (q (ReplayFast.packedGroup 6 0x2c0288043004e01cc03780eb014a127c00a8a1e8087152429980010792071c00587690d5e02e40ca804301ba50d400340278016014400092fd0a9214cc01389bd165a04d41ff80711642127c0754027808600d2005d2fd0a660dec1178051069e002c24f8027006a1dc40298b210172035c326807d2141014e01a800100870f2484a862d11c632e2013c02700024bf429980510086007400a909511723fac3188b8c80874bf429980510172425440a8043010205240e986c301c20814100915680874bf42999095102a02e43c3805100ba035c0cb91570f4e08040d787c903b604bc03c81b50b02031c04980e103a5009e0288001078a001c00083c507922e3400ac197212245aa005d2fd0a6601441a780010016011407583c9002a00763578042802b0f2453c8cb9212a238a005c0731aea06b40d28ca71d410006000800b003a009c567818b045e014c0a6849f008a00540398034802b0074000800b004e2b3c0c5822f00a6053424f8137002a02e4031939f218604040d38ea080c70004013801d00162b3c0c5822f00a6053424f8d75034e3882013c01d0002014498080270016048c11a8053029a127c02280711aea4584031821b09c205a42e24063800204dc97e801480a700740138001026e00543c3800b0916067497e818b0a9202e403690331102191491c401d80a6000400e8137002a4bf42a4849f004e1da4005862d00c62f8c9848b4a80c7002c02980b9004e08bc0d140538002007409b801525fa15243c3907b093e014406080270ed2002c5368a6f0c5a1934b0e86ed06ae544443186d71ae6082200ec001026e00548fa8053000204dc00a960b0039014e00080512602009c2f58d7500a607445ed853b1ffa155c0d44053801601cc2f580011aea014498080270c5a00647154027800204dc00a878720f6000409b801500a2038c57585eb14ea002c5a980b7045e094c3c39301038a329c26d8eab1fd648a402e80db00de05146ba818d0336112445c858120fe0154757849f08ca0be49c28e8d0f9a1eb4732826711d9007600080510375002e013853300024bf40008015003a048400a8371019217ac013800100a20544005871321bd009e0908001004e430c14980c900a205442f580531aea4a7a029c0270192000402881510c5a19bc45c92fd0a92014c24f91a30195009e064800100a2054400a81110c5e0f042b0801d846e04c2005c0150192000402881510ed6018c0904001803a002c0888001027e2702000c161000202640e24001803a002c0888027027a1ddc0b98ab50bd6072c65381d51d4204bc0004161801600740888027027a450c44788b51fd62ad204cc137002a156c04c413d826e005400e8533027a05840b28b4d013356941bd83390131059609e8137002a007400584df0a822d4a0b0c01d1382002c088813f857e2ad209ec01d02c2002a09bc3df00bd026600e8098804f001c00ec05f004e032405d8035001608f40eb8773003a048c09b818b012a150c07185772b6a408c375888d111608141a7837b10221f240c494190d8603840c38183027d04de3b980c9047a053c09b888d111e2044466864501ea03dc02e8205245a0624361835f01c21b8a09bc773047a0a342bb401d806a08f40c7801c804f18c409b8533027a05bc4a083390016009c0b78151047a04dc4a085332a8652d4446888f0e9221d432281650eb22fac05d9393271a03dc5f484bd040a13e20b2c00b004e05bc0a89543111e22d433786451116216411e922517ce52d43a48cf5174227bc09e81370eee06445f48165248e102c39d84510176121407b80f50b42000c467806f2119064620e92a517d505be0b781d7026e14cc39c81451fed05be2f58023026d04f609b85330016075c0b787390d5206440d3813d0d52550400541918bd219bc45988b9119a2244370941129560d3c11588a5002905be013800b02a205fc2f49376826f002c013800d297617ac090411f83c234ca04fc02d0d9500363bb823d228656ac6a480bb20462234444888b112a42fc3a487470c9a192c32495b5103221ec3f888590406081406880d30006121c24483f708761684066811b0a2e117c13788570f32027c3ea82e70362003434a411bac46213c22f40cd84b20aba006c5a108760fdc066809f055e09641c5800d023e117c4299043115620d40cc8c650235047e28b84c1117e0662066c857118a117c0cc8516813f1fbc14c82ae804f002c3bb862f004e08f408f80cd228645bcad58d4901be222c85f83b50c92167c3f888590176042404f848901a2000c21d82af0fd20a62066c70b0a6625040668bea823f002c0e08014804f002c3179447111e22d47f58120801700640c88433004e047c09b81d715ce43441328b4f00be4934005903104be00442f5804102de18bc0df948482df002c254816f1d5638ac78180b700de00120dfc42917e506460c88bdd023e2b9c2f681d7169e35d402080191c560ab48688da483232f740c88136804f0154013804e832301cc5734155804e4582098c19104762b3c0984019804e0062042c5ef034901462aa8031a5fa017a013cd3b004e4e7c02f80650062098c2c78fd1037e0c9c865805102aa08441258085065631dc90e8ca703b20a6c79b4051804e017c8618065219600c41749343002e02240288f231d320b4415e4085810a) (ReplayFast.packedGroup 6 0x941ae82c900ae33dc284870509ae41b40d54027a52a1d3c122875b2b8e0e5c83d8065004b03b400b401f88760502002c005004a029400f8133004e150c29a810b013e0372013c005004a029400f813303ae001c013806b0ab64e0404380ab03020914058811d016a00040b586f9075a3e047c88185074e00e2013c005004a0294013801f0266075c00380bb0216329cb1080ab005639ec2a787730a960372015c3c5076600040c086bb1a3900960138005003e04cc11e81d7000e02eca3d80950a82042431981031116042c02e80cf01aa035c42c81530286121c3328451006a1cec0ac804f083e01547908ea301b23fd200fc027000a001c05d8051260202943198769004a042c653854726123aa42a480dc802b1dac2a383cb017e22e44719198800b005409b8004802b007c3168631139e01444e94005804e00140838ca7003e010c00a81d7005626e200ad2fd000a009c08380512602152400a8027009626944db89a91325012e653802b8bd61064755401580a2009c4d1822f137a0054914802b143d010e3b88005194e009c083801f1336271450480512602283498485470a3a281a002c00500bd00ae24f817e800b582c032801f000a28b426f8a252b4a075c0158631004e02ec4dc85eb1fd62b3445c8a1b0f5a199407680f500e628540168147033e022c1ec4005805618c401380bb003e0014b0d89b91fd622c43f8804313fe0ed41594043a6620a3c15740058056007c00280610096010c50d4061800a007c51280438f0e0672002c02b0c62009c05d801f000a28944db8feb11721eb407a8073093e284a002c6ed0a761c2c980802b0c62009c05d81c7003e019402189b90bd63fac03388b911620ed41e387ad10b622b44ff800101ea073c24486290d0201cc2288403000a41b450a814708f60f640f58f02808700ac29d870b260218c424f81b70085012e3b5863100fd00ae00f89cf004b582c02f401f804e00ac05d801f13a644e43168d490bd6269200fc02500d6009c01580bb0ae2007c4d2402b80ca15c400b804b0c62009401581e5083a1cec228802d004e01848a194c906fd0186013888b111e216432288b5090a03d4337840300ba176c227402b80960094013823d00560184511806b00c60724508406391f6012c3188027246e009411e87770866027c510853520de059c81195b52b562224445820301a2034c00187470c96192443d88590a32145c24485a1023501863188027047a51ec44788b51fd626d2015c027009618c4030845100c6550c445888f10b200ac2424063804e08f40824061804e08f439d840b0209014e3189237047a1ddc8a18167204656d4ad5888b040a034406980030e92192c32487f110b2033424484870b42046c228840709f9012e013823d11ea012c4e991390c5a51ec91a888d111626fc43a88590912121c22881e50866014c245873b081610744e5810301be459410280d101a6169c3a4864b0c9213f438c80030235014e013823d0096274ca3d888f116a18b43bb92b91391012e0128027047a15c400b804f013e00b44e685352682014c4df4025804e041c6538025009618b431889d302e627342a1854f1d3d012e0138ca7020e15c40eb8ea2805708f43bb8645116a03dc07a866f1fd6000c2f29024804b15c40138107009e10cc11e87770a6a41bc444888b111e21ec42c8645116a00ac0b988f30c62059c81192f701ee12242d080250e8e192c324820301a2034cb12402b804e41bc44588590f92041c29a93410ae2013c2198777035e23a46af804b0c6223dc47a89bf00c21144015848280c318c42b88027020e013c00b823d00a71cec205841d020a272a015c6250c5606bc837888910f6223446685350eee11c4015840526fa145441a86f1225a1f64185830f0bba1cf2025c027020e41bc44587c91abe1ddc0d7853511d22164653857103ae1224243840308a200a4185830f1cda360c757402980020064175402782ba009c0348029009606bc03080530136039c3bb857911161f2442c810d017a18c408f816711d22ab424485a1022a0f149a7804e80a7014c08640618052012c01380690a7214fc04d805101e1014e02880f103ea05743b5802700d20f2c014804b0a7e49f447088b51fd6030a014c10d005201440fa80f1004e01a46539301017a06ca014c02901e2153c04d81d7021a009c034815d194e02f431885431d5100a6086802700d2026c1df815c804f0574014809b0eee009c000805301e21abc316854100c2012c376871b11c622442b940618052026c02980f10a820574316802700021abc0eb84d10aa23ffc89f80611ff9014e0ae805300c317ac061405382d605142ad808701f6009c0008041075a0432014d60b00520144078802700020574030862d1e2500a602880f102ba1bb4025961b0c5a009c0b1800102720182013c15d021a18c4013805101e24c04014961b0096030c29d85eb2a2203cc24f80439aea155c7fe4029804e014498080f102ba043431880610782056c2ab95831f5614ec025402783ae009ca8d80f0804f056c0ae809b0eee04343188541038201841228a4f01ca009c1da80fb0d0206e4aeb8c51011a15445d6818507a61b0c02587050dda00a4326864f01e6028439d80ed083a05f41a04027813605742a081d70c623eac2a8804b00ce030a005d2fd038e)) (q (ReplayFast.packedGroup 6 0x14000800f00ca00fc17f805f07d60e0c00090d10012098412f80030b1a163c00880131e460bec998846d1e62001c2f58046800b0fac17f91bd06f601e486b83cd000a0192007c305001e07e47b6830f268e0a146d7400f9bea0a147868f1c800b0fac1f6808f07f60e5c227800504c2097c2c5858d00224d2475382a2801b00fc17f9373007e017c1f583ed001a0bfc926801a801b023c8de8079079a0fec0069115024d003617f832109e5002601f82ff26e6003c01f82ff011e2974227901900be41fc000924d000e17ac1824005a0325092001c2c1014d0006000801500be000c5228245000a009457d4005802a00045628035001a03bc00f81d7076a3e9a000c023003e000c002801502be075c00b843300be00d40048119025a0914007862f00ca0ad40158001244a079c79280f9087e03f40768fdb004e1a041a08021083a0162015c0350c5e057c0eb83c71f56154495a804c8013007c002805f002e00540eb815f001200d48a1888910ba2234466802d00562b049f2800106ee00be00c8054805b007c002801503ae057c004802d02aa0152016cab7000a07c41c1402b806a49cca81840b26062afa004c0352286223c45a8d4d0c5e498400080df0bb61aa40048326803f000c00a801700be00345988a49048a008c00f8aff004b06e4012802703e604a4024401f959201940078077006a450c4478645111a21d42198389003e4b1c59088eb083a014c593401f959202ec03b4003801a000c00a807700822b22001c015006a007c02080031589007e01a80c5077e04b200ac00d00fa003402f80310aae005c2a481df093e007c2998035002a01dc5968b210172217c1ab4015801a017c0188557002e15240ef849f003e00d401680150056587200ac035009a0054561402d806a03e400a8abe80571bb43b8864d20665444048887d0dae081c0e6401f806a1dc45248a43147e18b4376864d2346007ca884017803a0112006c05f001a000402881d7000a00d40158ca7035a005c09a94c302e5005e0068005005e12c41c180510056329c0d6801703ae38f41f5806502da022407681791cf207a41d7402bab4a00341c180510096137c0028045005a01940af81d7006a00ac562812d15864f8c444885d06ae2afca81873b00862b0420580af020900ae045802a801b02c402f8051007601440d68ca7002e0bfc3858035007204640b98023001900e602b8065003200e202bc05103ae04eca8c403b948a00ec5624045806e2af2020c017003202dc529805f00ca00e6076866500aa12d48188009000200e428083c51cb900ee02f8019096a075c01d8d1d00821bac00240418012022c8998f30807701540049031076e0002019c14f004d007eb0e86d71ae605d2006c6310019000e3b6803b2516000c06980d101724a342a281d5047a51ec4458859111a21d4316814b2b56037c2448487003e1d1c3248c65106a20f481e904310d21e8c355889308be01eca0984c71919002e02280411bea06f400581e2803b10cc01b80070096015c5678433006e05cc02e805b00e6017c0258057086600dc030800106d600740318033003212ba00ec00106d61e1c1e4801d0a6643da031c0511726332c46987ad2231018602580572b96017a02ec05b00be021402b804b086600dcae58051022e00041b583c909cd016e0258057010a2b3c02884331aea01f465381ad26023aaa02bc43322c235d402b80851c41015e219803702ed012e219804e80871cec2218fc6807708f4051403987da01d2015c001048a0774926826126e616342c780272466068419b802b012d00de032805f007235d400c80370226070a01bd0cb006d00e601d8039032500fe0048000807735d402281dd007e000401d80430bd63e346c190311a61010e01c803f00760004022877102fe0f1c3578043161e4ae445993bd1161010e074800f1e460a3c05d802300b500ee02f8d7503ba003c01d831d109a1faa01fc17103dd00ee00c8dc480730144027403783ba448a013c02518a1003e00780512602003c02f82530f0e09dc14e80272186360c52e8009012e0004015c17b005602cc7ac82ab1e5100ae0bd8e5d061e38d2007c02703ae432c0078fc6804f017c0138245194d009e18b803700be009c03282c5058e42142c58ccd21a200dc18b829d030a362c13e8229007d009e82d8ca7013a566a007c4b50032003c175825e801f134c0138065058a0b1c02f90cb003231a40078011002600ec01583ed07de00e43ee827d007e164c95f839a807307747bc806500be48b4002802f007e1a040958228805f0db4000402b8076004c008800f09a6019416282c700be0774634802b000a00bc13a803904c21634021833b072611ac1f5852912ad010e000836d1ef100e601d8011007e09741a18324805f1f7413e803f0b26175416c907908d500ae00c922d049607dc1f840278032015402f824500ca0b1c04583ed03ee0cf481880a903d9009601281b9194d00960128055004e091482082f30e9e043c1d04027804a01540178d11049657641d04025994e43440128065058200941f6808306ba0df41bb83a7175a06140be8027073e00fc3ac84d9005641ec027402ba8c20672013cbad06fa0ddc0c2817d1ad20fb403281570632140a012c245004e0df41bb92950e9e0194998808320f6571c18c92950eb6) (q (ReplayFast.packedGroup 2 0x4dcc0bb80271bea0ec45b2400586f600cc67f400380060004027400380be000401f805101d60bfc01b80ff0015000600c808b00be000c01f82ff26e6360c17f803d2196113c0b58005024a0004628800f11de13ba002c3ed0fba0a7452e926f0726571c8638260800700fc17f93731b0600fc004800d00be) (ReplayFast.packedGroup 1 0x29005e0a4c65b8019003a00fc17f8003015a000c000803700be00fc17f80eb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30677 : (runProg 6 (evenMask 217) (s30677,get4 s30677 0) p30677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h60 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,Z7852,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4999,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5628,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6842,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨Z178,Z3738,Z178,Z178⟩,⟨Z978,Z5127,Z978,Z978⟩,⟨(R u38 Z1944 38),(R Z6060 u94 94),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2900 88),(R Z6991 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4213 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1291,(R Z5258 u84 84),Z1291,Z1291⟩,⟨Z2230,(R Z6450 u94 94),Z2230,Z2230⟩,⟨(R u127 Z3163 127),Z7167,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,Z4858,Z567,Z567⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5378 u86 86),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2503 u108 108),Z6696,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),Z7650,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),Z5042,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,Z5706,Z1799,Z1799⟩,⟨Z2750,(R (R Z6875 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5156,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2062 104),Z6106,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2953 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4739,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z1328 82),(R Z5291 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2329,(R Z6494 u94 94),Z2329,Z2329⟩,⟨Z3201,Z7361,Z3201,Z3201⟩⟩,⟨⟨(R Z613 u108 108),Z4918,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1497 u94 94),Z5430,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z7709 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z785 79),(R Z5067 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5779,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6899,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3847,Z284,Z284⟩,⟨(R u88 Z1158 88),(R (R Z5202 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2102,Z6156,Z2102,Z2102⟩,⟨(R u63 (R u60 Z3024 60) 63),(R (R Z7077 u44 44) u108 108),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨Z486,(R Z4769 u84 84),Z486,Z486⟩,⟨Z1381,(R Z5326 u86 86),Z1381,Z1381⟩,⟨(R u38 Z2362 38),Z6546,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),Z7458,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4938 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,Z5518,Z1515,Z1515⟩,⟨(R u49 Z2597 49),Z6769,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3436,Z7745,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z147,Z3683,Z147,Z147⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5087 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1911,(R Z5986 u94 94),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R (R Z6966 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1241,(R Z5225 u84 84),Z1241,Z1241⟩,⟨(R u106 Z2179 106),Z6304,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 (R Z3095 u44 44) 60),(R Z7126 u94 94),(R u60 (R Z3095 u44 44) 60),(R u60 (R Z3095 u44 44) 60)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4791 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u60 Z1404 60),(R Z5351 u86 86),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6655 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7607 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z4963,Z704,Z704⟩,⟨(R Z1627 u24 24),Z5550,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u60 Z2655 60),Z6817,(R u60 Z2655 60),(R u60 Z2655 60)⟩,⟨Z3505,Z7795,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z739 15),Z5008,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1761 u102 102),Z5644,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),Z6846,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z992 u18 18) u24 24),Z5135,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6078,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6997,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4303 u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,(R Z5264 u84 84),Z1298,Z1298⟩,⟨(R Z2237 u108 108),Z6458,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,Z7297,Z3175,Z3175⟩⟩,⟨⟨(R Z588 u44 44),Z4864,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R Z5393 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6710,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u124 124),(R (R Z7679 u44 44) u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z5050,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,Z5713,Z1812,Z1812⟩,⟨Z2764,Z6880,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z238 65),Z3816,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1085,Z5180,Z1085,Z1085⟩,⟨(R u104 Z2066 104),Z6124,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2965,Z7032,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4746,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5303 u84 84),Z1341,Z1341⟩,⟨Z2341,(R Z6512 u94 94),Z2341,Z2341⟩,⟨Z3211,(R Z7412 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z617 u108 108),(R Z4923 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1503,Z5450,Z1503,Z1503⟩,⟨(R u113 Z2568 113),Z6730,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R Z5072 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1856 104),Z5787,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2808 63),Z6920,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3858,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1181,(R (R Z5207 u84 84) u86 86),Z1181,Z1181⟩,⟨(R Z2108 u42 42),Z6234,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),Z7097,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4773 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1390,(R Z5330 u86 86),Z1390,Z1390⟩,⟨(R u106 Z2375 106),Z6562,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3241 63),(R (R Z7482 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z683,(R Z4944 u86 86),Z683,Z683⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6783,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R (R Z7760 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z153,Z3697,Z153,Z153⟩,⟨Z917,Z5104,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5992,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6972,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1259,(R Z5232 u84 84),Z1259,Z1259⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6330 u44 44) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3125 63),Z7133,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4798 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R Z5359 u86 86),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6672,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u60 Z3265 60) 63),(R (R Z7624 u44 44) u108 108),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨Z712,Z4969,Z712,Z712⟩,⟨(R Z1631 u24 24),Z5576,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u60 Z2664 60),Z6826,(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3517,(R (R Z7811 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z5015,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,Z5655,Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6855,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨Z1025,Z5144,Z1025,Z1025⟩,⟨(R Z2002 u40 40),(R (R Z6084 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z4577,Z406,Z406⟩,⟨(R Z1310 u18 18),(R Z5271 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2300,Z6472,Z2300,Z2300⟩,⟨Z3190,Z7330,Z3190,Z3190⟩⟩,⟨⟨Z593,Z4894,Z593,Z593⟩,⟨Z1471,(R Z5405 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6716,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7689 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3619,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z761 15),(R (R Z5057 u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u38 Z2769 38),Z6885,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨(R Z1100 u24 24),Z5191,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2076 104),Z6130,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2990 u42 42),Z7053,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z460,(R Z4751 u84 84),Z460,Z460⟩,⟨Z1364,(R Z5309 u84 84),Z1364,Z1364⟩,⟨Z2347,(R Z6520 u94 94),Z2347,Z2347⟩,⟨Z3224,(R (R (R Z7439 u44 44) u94 94) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),(R Z4927 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,Z5469,Z1507,Z1507⟩,⟨(R u113 Z2572 113),(R Z6737 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3410,(R Z7731 u94 94),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),(R Z5076 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6930,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3862,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1228 88),(R Z5212 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2115 106),Z6254,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z7107 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z499,(R Z4780 u84 84),Z499,Z499⟩,⟨Z1395,(R Z5337 u86 86),Z1395,Z1395⟩,⟨(R u106 Z2381 106),(R (R Z6583 u44 44) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),(R Z7578 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R Z4949 u86 86),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5537,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6789,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7764,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3706,Z159,Z159⟩,⟨Z941,Z5111,Z941,Z941⟩,⟨(R u38 Z1930 38),(R (R Z6012 u44 44) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6979,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨Z1265,(R Z5237 u84 84),Z1265,Z1265⟩,⟨(R u106 Z2187 106),Z6404,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3136 63),Z7142,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4821,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u60 Z1412 60),(R Z5365 u86 86),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨Z2454,(R (R Z6680 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u63 (R u60 Z3269 60) 63),(R Z7633 u94 94),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4980,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),Z5581,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2670,(R Z6831 u94 94),Z2670,Z2670⟩,⟨Z3528,Z7817,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z5020,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5668,Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6862,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3767,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1049,Z5151,Z1049,Z1049⟩,⟨(R u104 Z2009 104),Z6095,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),Z7013,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4735 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1318,(R Z5276 u84 84),Z1318,Z1318⟩,⟨Z2319,Z6486,Z2319,Z2319⟩,⟨Z3197,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z603,Z4908,Z603,Z603⟩,⟨Z1493,(R Z5411 u86 86),Z1493,Z1493⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6721,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3326,(R Z7695 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z765 15),(R Z5061 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,Z5764,Z1828,Z1828⟩,⟨Z2790,Z6891,Z2790,Z2790⟩⟩,⟨⟨(R u38 Z262 38),Z3831,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1151 u24 24),(R (R Z5196 u84 84) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6150 u44 44) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3009,Z7069,Z3009,Z3009⟩⟩,⟨⟨(R Z482 u42 42),Z4758,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1371,(R Z5317 u86 86),Z1371,Z1371⟩,⟨Z2352,(R Z6528 u94 94),Z2352,Z2352⟩,⟨(R Z3228 u94 94),Z7445,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4933 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1511,Z5503,Z1511,Z1511⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6744,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3418,Z7739,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1881 38),(R (R Z5934 u44 44) u108 108),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u127 Z2837 127),Z6943,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5221 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2168 106),Z6286,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u60 Z3086 60),(R Z7120 u94 94),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4785 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,(R Z5342 u86 86),Z1400,Z1400⟩,⟨Z2390,Z6615,Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R Z7586 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4956,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5543,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z6807 u94 94),Z2645,Z2645⟩,⟨Z3467,(R (R Z7788 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z164,Z3724,Z164,Z164⟩,⟨(R (R Z965 u81 81) u84 84),Z5116,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z1934 38),Z6032,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2889 88),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4081,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1285 u81 81),(R Z5248 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2212 u44 44),Z6419,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),Z7160,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1423,(R Z5372 u86 86),Z1423,Z1423⟩,⟨(R Z2478 u40 40),(R (R Z6684 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),(R Z7641 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4987,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5595,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6836 u94 94),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3538,(R (R Z7847 u44 44) u108 108),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z5001,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z5629,Z1712,Z1712⟩,⟨Z2700,(R (R Z6843 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z182,Z3739,Z182,Z182⟩,⟨Z979,Z5128,Z979,Z979⟩,⟨(R (R u38 Z1946 38) u40 40),Z6062,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6992,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4215 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1292,(R Z5260 u84 84),Z1292,Z1292⟩,⟨Z2231,(R Z6452 u94 94),Z2231,Z2231⟩,⟨(R u127 Z3164 127),Z7170,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z576,Z4860,Z576,Z576⟩,⟨(R (R Z1444 u84 84) u124 124),(R Z5379 u86 86),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u49 Z2509 49),Z6700,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),Z5046,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,Z5709,Z1800,Z1800⟩,⟨Z2753,(R (R Z6876 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5168,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2063 104),Z6110,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2955 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4740,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1329 82),(R Z5299 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2330,(R Z6496 u94 94),Z2330,Z2330⟩,⟨Z3202,(R (R Z7389 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z614 u108 108),Z4920,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1499,Z5439,Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6727,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7710 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R Z5068 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1845 104),Z5780,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6900,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3848,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2104 u42 42),Z6164,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7078,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z488,(R Z4770 u84 84),Z488,Z488⟩,⟨Z1382,(R Z5327 u86 86),Z1382,Z1382⟩,⟨(R u38 Z2363 38),(R (R Z6551 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),Z7459,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4939 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z5521,Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,Z7746,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z148,Z3684,Z148,Z148⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5092,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1913,(R Z5987 u94 94),Z1913,Z1913⟩,⟨(R u127 Z2849 127),Z6968,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1242,(R Z5227 u84 84),Z1242,Z1242⟩,⟨(R u106 Z2180 106),(R Z6308 u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 (R Z3096 u44 44) 60),Z7128,(R u60 (R Z3096 u44 44) 60),(R u60 (R Z3096 u44 44) 60)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4794 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1405,(R Z5352 u86 86),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6656 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7610,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4965,Z706,Z706⟩,⟨(R Z1628 u24 24),Z5561,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u60 Z2656 60),(R Z6818 u94 94),(R u60 Z2656 60),(R u60 Z2656 60)⟩,⟨Z3510,(R (R Z7808 u44 44) u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z5009,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z5647,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6847,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z995 u24 24),Z5137,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,(R (R Z6081 u44 44) u108 108),Z1977,Z1977⟩,⟨Z2912,Z6998,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z396 88),(R Z4311 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1300,(R Z5265 u84 84),Z1300,Z1300⟩,⟨(R Z2238 u108 108),Z6462,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z7305,Z3177,Z3177⟩⟩,⟨⟨(R Z589 u44 44),Z4865,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1452,(R Z5394 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6712,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R (R Z7680 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z758,Z5051,Z758,Z758⟩,⟨Z1813,Z5714,Z1813,Z1813⟩,⟨(R u38 Z2765 38),Z6881,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3820,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1086,Z5183,Z1086,Z1086⟩,⟨(R u104 Z2073 104),(R Z6125 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u60 Z2966 60),Z7034,(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨(R u65 Z450 65),Z4747,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5304 u84 84),Z1343,Z1343⟩,⟨Z2342,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2342,Z2342⟩,⟨Z3214,Z7421,Z3214,Z3214⟩⟩,⟨⟨Z618,(R Z4924 u84 84),Z618,Z618⟩,⟨Z1504,Z5451,Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z6732,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7728 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),(R Z5073 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1857 104),Z5828,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2811 63),(R Z6921 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3859,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1216 88),(R Z5208 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2110 106),Z6242,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z7099,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z496,(R Z4774 u84 84),Z496,Z496⟩,⟨Z1392,(R Z5332 u86 86),Z1392,Z1392⟩,⟨Z2377,Z6564,Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z7484,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z688,(R Z4946 u86 86),Z688,Z688⟩,⟨Z1520,Z5532,Z1520,Z1520⟩,⟨(R u113 Z2623 113),Z6784,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R (R Z7761 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z154,Z3699,Z154,Z154⟩,⟨Z922,Z5105,Z922,Z922⟩,⟨(R Z1922 u102 102),Z5995,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,Z6973,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1260,(R Z5234 u84 84),Z1260,Z1260⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6331 u44 44) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3126 63),Z7134,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4815,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u60 Z1409 60),(R Z5360 u86 86),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6675 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,Z4975,Z715,Z715⟩,⟨(R u88 Z1649 88),Z5577,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u60 Z2665 60),Z6827,(R u60 Z2665 60),(R u60 Z2665 60)⟩,⟨Z3519,Z7812,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z5016,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z5659,Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1038,Z5145,Z1038,Z1038⟩,⟨(R u104 Z2004 104),Z6087,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z7006,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4579,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1314 u18 18),(R Z5272 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2316,(R (R Z6474 u44 44) u108 108),Z2316,Z2316⟩,⟨Z3194,(R Z7332 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z594,(R Z4904 u84 84),Z594,Z594⟩,⟨Z1490,(R Z5407 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6718,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z762 15),(R Z5058 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,Z5751,Z1818,Z1818⟩,⟨(R u38 Z2773 38),Z6886,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z256 38),Z3828,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5193 u84 84) u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6132,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z2997 106),Z7055,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z470,(R Z4752 u86 86),Z470,Z470⟩,⟨Z1366,(R Z5311 u84 84),Z1366,Z1366⟩,⟨Z2348,(R Z6522 u94 94),Z2348,Z2348⟩,⟨(R Z3225 u94 94),(R Z7441 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4929 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,Z5470,Z1508,Z1508⟩,⟨(R u113 Z2573 113),Z6738,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z7732 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),(R Z5077 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1873 38),Z5863,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),Z6933,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3863,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5214 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),(R (R Z6275 u44 44) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4781 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1396,(R Z5339 u86 86),Z1396,Z1396⟩,⟨Z2384,(R (R Z6584 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R (R (R Z7583 u44 44) u94 94) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,(R Z4951 u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5538,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7766,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z960,Z5112,Z960,Z960⟩,⟨(R u38 Z1931 38),Z6019,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6980,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z4049,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1268,(R Z5243 u84 84),Z1268,Z1268⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6408 u94 94),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3137 63),Z7149,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4822,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u60 Z1413 60),(R Z5367 u86 86),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6681 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7634 u94 94),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4981,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5583,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,(R Z6833 u94 94),Z2679,Z2679⟩,⟨Z3531,(R (R Z7835 u44 44) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z5032,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5669,Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6872,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,Z5152,Z1065,Z1065⟩,⟨(R u104 Z2010 104),Z6096,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),Z7014,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,Z4736,Z429,Z429⟩,⟨(R u82 Z1322 82),(R Z5287 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2326,Z6488,Z2326,Z2326⟩,⟨Z3198,(R Z7351 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z605,Z4910,Z605,Z605⟩,⟨(R Z1494 u94 94),(R Z5412 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2541,Z6722,Z2541,Z2541⟩,⟨Z3327,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3639,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z766 15),(R Z5062 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,Z5765,Z1834,Z1834⟩,⟨(R Z2800 u102 102),Z6893,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3832,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1153 u24 24),(R (R Z5197 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6151 u44 44) u108 108),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z3010 106),(R Z7071 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4764,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1375,(R Z5319 u86 86),Z1375,Z1375⟩,⟨(R u38 Z2356 38),(R Z6532 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3229 u94 94),(R (R Z7448 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4934 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,Z5505,Z1512,Z1512⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6745,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3420,Z7740,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5083 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,Z5959,Z1886,Z1886⟩,⟨(R u127 Z2840 127),Z6945,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5222 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u106 Z2169 106),Z6290,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u60 (R Z3092 u44 44) 60),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u60 (R Z3092 u44 44) 60),(R u60 (R Z3092 u44 44) 60)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4787 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1401 60),(R Z5344 u86 86),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u106 Z2393 106),Z6623,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,Z4958,Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5546,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6808,Z2647,Z2647⟩,⟨Z3498,(R (R Z7789 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨(R (R Z966 u81 81) u84 84),Z5117,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z1941 38),Z6038,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u88 Z2892 88),(R Z6988 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4097,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1286 u81 81),(R Z5254 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2214 u44 44),(R (R Z6430 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4839,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1426,(R Z5374 u86 86),Z1426,Z1426⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6687 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),Z7644,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4988,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5598,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u84 84),(R Z6837 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3539,(R (R Z7848 u44 44) u108 108),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z5002,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u42 42),Z5640,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2701 49),Z6844,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3741,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z980,Z5130,Z980,Z980⟩,⟨(R (R u38 Z1947 38) u40 40),Z6063,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u88 Z2903 88),Z6993,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4239 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1294,(R Z5262 u84 84),Z1294,Z1294⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z7172,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4862,Z579,Z579⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z5381 u86 86),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u49 Z2511 49),Z6702,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),Z5047,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5711,Z1808,Z1808⟩,⟨(R u38 Z2756 38),(R (R Z6877 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),Z5169,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2064 104),Z6120,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2956 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4741,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1334 82),(R Z5300 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2331,(R Z6503 u94 94),Z2331,Z2331⟩,⟨Z3203,(R (R Z7390 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4921 u84 84) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1501,Z5440,Z1501,Z1501⟩,⟨(R u49 Z2547 49),Z6728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z787 79),(R Z5069 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1850 104),Z5783,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6917,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3849,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1161 88),(R (R Z5204 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),Z6166,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3030 63),Z7079,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4771 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1388,(R Z5328 u86 86),Z1388,Z1388⟩,⟨Z2364,(R (R Z6552 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,(R Z4941 u86 86),Z669,Z669⟩,⟨Z1517,Z5522,Z1517,Z1517⟩,⟨(R u49 Z2610 49),Z6777,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,Z7747,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z150,Z3686,Z150,Z150⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5099,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1918 u102 102),(R Z5988 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6969,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1247,(R Z5230 u84 84),Z1247,Z1247⟩,⟨(R u106 Z2181 106),Z6310,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u60 (R Z3097 u44 44) 60),Z7129,(R u60 (R Z3097 u44 44) 60),(R u60 (R Z3097 u44 44) 60)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4795 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,(R Z5353 u86 86),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6662,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4966,Z708,Z708⟩,⟨Z1629,Z5563,Z1629,Z1629⟩,⟨(R u60 Z2658 60),Z6819,(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3512,(R (R Z7809 u44 44) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z5011,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z5651,Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3760,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z996 u18 18) u24 24),Z5138,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1999 u40 40),(R (R Z6082 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),Z6999,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4513,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1304,(R Z5267 u84 84),Z1304,Z1304⟩,⟨(R Z2240 u108 108),Z6464,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,(R Z7321 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z590 u44 44),Z4867,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1455,(R Z5396 u86 86),Z1455,Z1455⟩,⟨(R u113 Z2526 113),Z6713,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7685,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z5053,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z5716,Z1814,Z1814⟩,⟨(R u38 Z2767 38),Z6882,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1096,Z5186,Z1096,Z1096⟩,⟨(R u104 Z2074 104),(R Z6126 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u60 Z2976 60),Z7035,(R u60 Z2976 60),(R u60 Z2976 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4748,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,(R Z5306 u84 84),Z1362,Z1362⟩,⟨Z2344,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2344,Z2344⟩,⟨Z3217,(R (R Z7429 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),(R Z4925 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,Z5463,Z1505,Z1505⟩,⟨(R u113 Z2570 113),Z6733,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z7729 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),(R Z5074 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1863 104),Z5832,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),(R (R Z6927 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3860,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1217 88),(R Z5210 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2112 106),Z6246,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z497,(R Z4776 u84 84),Z497,Z497⟩,⟨Z1393,(R Z5335 u86 86),Z1393,Z1393⟩,⟨Z2378,Z6566,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z7486,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R Z4947 u86 86),Z689,Z689⟩,⟨Z1525,Z5534,Z1525,Z1525⟩,⟨(R u113 Z2624 113),Z6785,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R Z7762 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z155,Z3703,Z155,Z155⟩,⟨Z935,Z5107,Z935,Z935⟩,⟨Z1923,Z6007,Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z6974,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1262,(R Z5235 u84 84),Z1262,Z1262⟩,⟨(R (R u106 Z2185 106) u108 108),Z6338,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3127 63),Z7135,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4816,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u60 Z1410 60),(R Z5362 u86 86),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6676 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7626 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4976,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),Z5578,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2666,(R Z6829 u94 94),Z2666,Z2666⟩,⟨Z3521,Z7813,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z5017,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,Z5660,Z1787,Z1787⟩,⟨(R u113 Z2733 113),Z6860,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1046,Z5147,Z1046,Z1046⟩,⟨(R u104 Z2006 104),Z6090,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2935,(R (R Z7011 u44 44) u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z415 1),Z4733,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1316 82),(R Z5273 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2317,(R (R Z6476 u44 44) u108 108),Z2317,Z2317⟩,⟨Z3195,(R (R Z7338 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z599,(R Z4905 u86 86),Z599,Z599⟩,⟨Z1491,(R Z5408 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6719,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7693 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z763 15),(R Z5059 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,Z5762,Z1821,Z1821⟩,⟨Z2775,Z6888,Z2775,Z2775⟩⟩,⟨⟨Z259,Z3829,Z259,Z259⟩,⟨Z1129,(R (R Z5194 u84 84) u86 86),Z1129,Z1129⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6139,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2998,(R Z7057 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z471,Z4754,Z471,Z471⟩,⟨Z1369,(R Z5314 u86 86),Z1369,Z1369⟩,⟨(R u38 Z2350 38),(R Z6525 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3226 u94 94),(R Z7443 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4931 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z5484,Z1509,Z1509⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6739,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3413,(R (R Z7736 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z810,(R Z5078 u86 86),Z810,Z810⟩,⟨(R u38 Z1875 38),Z5867,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2829,Z6936,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5218 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2135,(R (R Z6276 u44 44) u108 108),Z2135,Z2135⟩,⟨(R Z3068 u124 124),(R Z7118 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4783 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1398 60),(R Z5340 u86 86),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u106 Z2386 106),(R (R Z6611 u44 44) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3251 127),(R Z7584 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4952,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5539,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6791,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7767,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨Z961,Z5114,Z961,Z961⟩,⟨(R u38 Z1932 38),Z6026,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6982 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4057 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1282 u81 81),(R Z5244 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7150,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u60 Z1414 60),(R Z5369 u86 86),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6682 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4983,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5585,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2685,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2685,Z2685⟩,⟨Z3534,(R (R Z7844 u44 44) u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3593,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z750 79),Z5033,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,Z5671,Z1796,Z1796⟩,⟨(R u113 Z2744 113),Z6873,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5153,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2029,Z6098,Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z7015,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4737,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1323 82),(R Z5288 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2327,Z6490,Z2327,Z2327⟩,⟨Z3199,(R Z7352 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z608,Z4911,Z608,Z608⟩,⟨(R Z1495 u94 94),(R Z5414 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),Z6723,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z7702 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3641,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z767 15),(R Z5063 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5767,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2801 u86 86),(R (R Z6896 u44 44) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u38 Z267 38),Z3837,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1154 u24 24),(R (R Z5198 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R (R Z6152 u44 44) u108 108),Z2083,Z2083⟩,⟨(R Z3013 u124 124),Z7072,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z484 u42 42),Z4767,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1376,(R Z5323 u86 86),Z1376,Z1376⟩,⟨(R u38 Z2357 38),Z6538,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3232 63),Z7450,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4936 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,Z5507,Z1513,Z1513⟩,⟨Z2594,Z6746,Z2594,Z2594⟩,⟨Z3432,(R (R Z7743 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u82 Z910 82),(R Z5084 u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1887,Z5960,Z1887,Z1887⟩,⟨(R u127 Z2841 127),(R Z6960 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R Z5223 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2170 106),Z6292,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3093 60),(R Z7124 u94 94),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4788 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,(R Z5348 u86 86),Z1402,Z1402⟩,⟨(R Z2398 u102 102),Z6624,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),Z7594,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,Z4961,Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5547,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u60 Z2652 60),Z6812,(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3500,(R (R Z7790 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,⟨(R (R Z967 u81 81) u84 84),Z5123,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z1942 38),Z6054,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6989 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4189 u84 84) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1287 u81 81),(R Z5255 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2215,(R (R Z6432 u44 44) u108 108),Z2215,Z2215⟩,⟨(R u127 Z3154 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,Z4849,Z562,Z562⟩,⟨Z1432,(R Z5376 u86 86),Z1432,Z1432⟩,⟨(R u104 Z2494 104),(R (R Z6688 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3292 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4992,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5604,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6838 u94 94),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3540,Z7849,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z738 15),Z5007,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 Z1753 106),Z5643,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2705 49),Z6845,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z990,Z5134,Z990,Z990⟩,⟨(R (R u38 Z1948 38) u40 40),Z6072,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6996 u44 44) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4301 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1295,(R Z5263 u84 84),Z1295,Z1295⟩,⟨(R Z2236 u108 108),Z6456,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7296 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,Z4863,Z586,Z586⟩,⟨(R (R Z1446 u84 84) u124 124),(R Z5392 u86 86),(R (R Z1446 u84 84) u124 124),(R (R Z1446 u84 84) u124 124)⟩,⟨(R u49 Z2513 49),Z6706,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3300 127),Z7665,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),Z5048,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,Z5712,Z1809,Z1809⟩,⟨(R u38 Z2763 38),Z6879,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,Z5179,Z1084,Z1084⟩,⟨(R u104 Z2065 104),Z6122,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2958 113),Z7031,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1337 u94 94),(R Z5302 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2339,(R Z6504 u94 94),Z2339,Z2339⟩,⟨Z3208,Z7395,Z3208,Z3208⟩⟩,⟨⟨(R Z616 u108 108),(R Z4922 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1502,Z5442,Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6729,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z788 79),(R Z5070 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1851 104),Z5785,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,Z6919,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3854,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R (R Z5205 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),Z6168,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3036 63),(R Z7096 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z491,(R Z4772 u84 84),Z491,Z491⟩,⟨Z1389,(R Z5329 u86 86),Z1389,Z1389⟩,⟨(R u38 Z2368 38),Z6558,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3238 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4942 u86 86),Z671,Z671⟩,⟨Z1518,Z5529,Z1518,Z1518⟩,⟨(R u113 Z2621 113),(R Z6782 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R (R Z7759 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z152,Z3688,Z152,Z152⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5101,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1919 u102 102),Z5990,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6971 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1254,(R Z5231 u84 84),Z1254,Z1254⟩,⟨(R u106 Z2182 106),Z6319,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3124,(R (R Z7132 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),(R Z4796 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u60 Z1407 60),(R Z5355 u86 86),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6670,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,Z4968,Z710,Z710⟩,⟨(R Z1630 u24 24),Z5565,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u60 Z2662 60),(R (R Z6824 u44 44) u108 108),(R u60 Z2662 60),(R u60 Z2662 60)⟩,⟨Z3515,(R (R Z7810 u44 44) u108 108),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z5013,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1773,Z5653,Z1773,Z1773⟩,⟨(R u113 Z2727 113),Z6854,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3761,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1023,Z5140,Z1023,Z1023⟩,⟨(R Z2001 u40 40),(R (R Z6083 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z7000,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4515,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1307,(R Z5269 u84 84),Z1307,Z1307⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨Z3188,Z7322,Z3188,Z3188⟩⟩,⟨⟨(R Z591 u44 44),Z4879,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1470,(R Z5404 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6715,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z7688 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z5055,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5746,Z1815,Z1815⟩,⟨Z2768,Z6883,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R (R Z1099 u18 18) u24 24),Z5187,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u104 Z2075 104),(R Z6127 u94 94),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u60 Z2978 60),Z7036,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨Z459,Z4750,Z459,Z459⟩,⟨Z1363,(R Z5307 u84 84),Z1363,Z1363⟩,⟨Z2345,(R (R (R Z6516 u44 44) u94 94) u108 108),Z2345,Z2345⟩,⟨Z3220,(R Z7434 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),(R Z4926 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z5465,Z1506,Z1506⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6735,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3399,(R Z7730 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),(R Z5075 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1868 u108 108),Z5836,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z6929,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u88 Z1218 88),(R Z5211 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2113 106),(R Z6250 u94 94),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),Z7104,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4779 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1394,(R Z5336 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2380 106),Z6568,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),Z7488,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,(R Z4948 u86 86),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5536,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7763,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3704,Z158,Z158⟩,⟨Z940,Z5110,Z940,Z940⟩,⟨(R u38 Z1929 38),(R (R Z6011 u44 44) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6977 u44 44) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨Z1264,(R Z5236 u84 84),Z1264,Z1264⟩,⟨(R (R u106 Z2186 106) u108 108),Z6348,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3128 63),Z7136,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4818,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1411,(R Z5363 u86 86),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6679 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z7630,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z719,Z4978,Z719,Z719⟩,⟨(R u88 Z1652 88),Z5580,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u60 Z2667 60),(R Z6830 u94 94),(R u60 Z2667 60),(R u60 Z2667 60)⟩,⟨Z3525,Z7815,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z5018,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6861,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1048,Z5149,Z1048,Z1048⟩,⟨(R u104 Z2007 104),Z6094,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),Z7012,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4734 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1317,(R Z5274 u84 84),Z1317,Z1317⟩,⟨Z2318,Z6480,Z2318,Z2318⟩,⟨Z3196,(R Z7343 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z602,Z4906,Z602,Z602⟩,⟨Z1492,(R Z5409 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z6720 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7694 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3633,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z764 15),(R Z5060 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,Z5763,Z1822,Z1822⟩,⟨Z2781,(R Z6890 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z261,Z3830,Z261,Z261⟩,⟨Z1148,(R (R Z5195 u84 84) u86 86),Z1148,Z1148⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6140,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u106 Z3008 106),Z7058,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4757,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1370,(R Z5316 u86 86),Z1370,Z1370⟩,⟨Z2351,(R Z6527 u94 94),Z2351,Z2351⟩,⟨(R Z3227 u94 94),Z7444,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4932 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z5499,Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6740,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7737,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5080 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1879 38),Z5870,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2834 127),(R (R Z6941 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5219 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2167 106),Z6282,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u60 Z3073 60),(R Z7119 u94 94),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨Z502,(R Z4784 u86 86),Z502,Z502⟩,⟨Z1399,(R Z5341 u86 86),Z1399,Z1399⟩,⟨(R u106 Z2387 106),(R (R Z6612 u44 44) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3252 127),(R Z7585 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4953,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5541,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6792,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7768,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z163,Z3722,Z163,Z163⟩,⟨(R (R Z964 u81 81) u84 84),Z5115,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1933 38),Z6028,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2886,(R Z6984 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4059 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1283 u81 81),(R Z5247 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨(R u127 Z3151 127),Z7151,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4825,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1421,(R Z5370 u86 86),Z1421,Z1421⟩,⟨(R Z2477 u44 44),(R (R Z6683 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7640 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4986,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5594,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u124 124),(R Z6835 u94 94),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3536,(R (R Z7846 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R u79 Z751 79),Z5035,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5684,Z1797,Z1797⟩,⟨(R u113 Z2745 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5154,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2061 104),Z6100,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4738,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z5289 u84 84),Z1324,Z1324⟩,⟨Z2328,Z6492,Z2328,Z2328⟩,⟨Z3200,Z7360,Z3200,Z3200⟩⟩,⟨⟨Z612,Z4917,Z612,Z612⟩,⟨(R Z1496 u94 94),(R Z5416 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),Z6725,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7708 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R u15 Z768 15),(R Z5065 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5776,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6898,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3842,Z275,Z275⟩,⟨(R u88 Z1156 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,Z6155,Z2095,Z2095⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4768 u84 84) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1377,(R Z5324 u86 86),Z1377,Z1377⟩,⟨Z2358,Z6540,Z2358,Z2358⟩,⟨(R u63 Z3233 63),Z7451,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4937 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,Z5510,Z1514,Z1514⟩,⟨(R u49 Z2595 49),(R Z6768 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7744,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3682,Z146,Z146⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5085 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6961,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1236,(R Z5224 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z6302,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 (R Z3094 u44 44) 60),(R Z7125 u94 94),(R u60 (R Z3094 u44 44) 60),(R u60 (R Z3094 u44 44) 60)⟩⟩,⟨⟨Z506,(R Z4789 u86 86),Z506,Z506⟩,⟨(R u60 Z1403 60),(R Z5349 u86 86),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4962,Z702,Z702⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨Z2654,(R (R Z6813 u44 44) u108 108),Z2654,Z2654⟩,⟨Z3503,Z7794,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R Z969 u81 81),Z5124,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1943 38),Z6056,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2898 88),(R Z6990 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4191 u84 84) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,(R Z5257 u84 84),Z1288,Z1288⟩,⟨Z2229,Z6448,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,Z4855,Z565,Z565⟩,⟨(R Z1441 u84 84),(R Z5377 u86 86),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u104 Z2495 104),Z6695,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3293 127),Z7649,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4998,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5614,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6840,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3542,Z7851,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30677 ok30677)
