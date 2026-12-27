import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s27956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 8560136018197622521894) (lf 57349)) (node (lf 127005875364007) (lf 117653515730960) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990151) (lf 7516979284) (lf 47834057990151) (lf 47834057990151)) (node (lf 109412288176133265261412394) (lf 1044957722653294666) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2885804043) (lf 3539315) (lf 8707908145663846449220) (lf 2885804043)) (node (lf 129754989961356) (lf 1135026961187029008) (lf 129754989961356) (lf 129754989961356)) (node (lf 50033618214931) (lf 747674510333100044) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 8707610875103090622472) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10470203538) (lf 117658683621400) (lf 10470203538) (lf 10470203538)) (node (lf 11363464596172407341076) (lf 774704905331245084) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 66526426865689) (lf 105015977410596) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 8707745985290935238668) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 107214866645050) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 864786793483468846) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 990889780932476978) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 909818389160312868) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335431) (lf 3195211) (lf 8707691962986127622194) (lf 1335431)) (node (lf 466981) (lf 819749693805658128) (lf 466981) (lf 466981)) (node (lf 15637995657) (lf 136347495825504) (lf 15637995657) (lf 15637995657)) (node (lf 16980484331) (lf 1062968266563772504) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 532527) (lf 819749693805658136) (lf 532527) (lf 532527)) (node (lf 51133264076883) (lf 990868890211549196) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 9002839845076273135624) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 963856089681149980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 122610042732580) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 1062930883167944724) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270363) (lf 13086916686) (lf 270363) (lf 270363)) (node (lf 139101174472891) (lf 864793390553235514) (lf 139101174472891) (lf 139101174472891)) (node (lf 1597603) (lf 1099000916973879352) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 972875381952888868) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 8560136028093227171896) (lf 9463472261)) (node (lf 129205167038635) (lf 95665028186128) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328513094792527882) (lf 105012487553032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969261) (lf 6936606350433440595976) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745222795) (lf 107213926793232) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 1116994970222805016) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 828743701672427540) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456473) (lf 9002983960264349253640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959660571) (lf 94568939651116) (lf 3959660571) (lf 3959660571)) (node (lf 8120705081) (lf 8043645201829859950636) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 1004400584578973734) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872510601273245884) (lf 7748461254658811691028) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564827) (lf 136347495596067) (lf 1564827) (lf 1564827)) (node (lf 516143) (lf 105560633147456) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 909834883244310596) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 972880879511109668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8560235109484052758588) (lf 13355786375)) (node (lf 4094009381) (lf 1116998268757737488) (lf 4094009381) (lf 4094009381)) (node (lf 1941701) (lf 972852292678778888) (lf 1941701) (lf 1941701)) (node (lf 16846315699) (lf 765686706262540296) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 13087146000) (lf 12013707411) (lf 12013707411)) (node (lf 4094058533) (lf 117654187327512) (lf 4094058533) (lf 4094058533)) (node (lf 118211661586583) (lf 1004423673115541524) (lf 118211661586583) (lf 118211661586583)) (node (lf 9187586568371679461560) (lf 990868890009763852) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618171440365453450) (lf 107214061568046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 9150548925446248644652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1004413778987139114) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 7969939277134040809492) (lf 2056431) (lf 2056431))) (node (node (lf 6509830161) (lf 10939662432) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 7516880974) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 972886377539240006) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 972892974139195428) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 8707908129171172032550) (lf 548869)) (node (lf 1035927981061849222) (lf 774704900767711248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 138546787516500) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 1004421478253002834) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3375481) (lf 8117513259410799607882) (lf 5033517067)) (node (lf 96218744414351) (lf 136347495825424) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1004403881369075724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 6789203534629336137736) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 13087014936) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 837755300114546716) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457816) (lf 122608700391460) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 68727732019261) (lf 9003074034455920082956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914654638221) (lf 107214866743354) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 1116988373153251374) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 1062972119552196658) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 1062940778772611108) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3342667) (lf 8560136024794692288562) (lf 1335443)) (node (lf 7046897701) (lf 94563637493776) (lf 7046897701) (lf 7046897701)) (node (lf 15638143173) (lf 14965792804) (lf 15638143173) (lf 15638143173)) (node (lf 16980484269) (lf 1044956066809110620) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997286160605188) (lf 3473791) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583834159) (lf 963864884028997656) (lf 7583834159) (lf 7583834159)) (node (lf 51132995625029) (lf 1062926485121916940) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 9002857859474782650376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143619751945) (lf 89620667564060) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 1116978477548699676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 127550328660004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 6567806583544469602324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 13087014990) (lf 221199) (lf 221199)) (node (lf 106115557073053) (lf 981886979388637242) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852597349) (lf 1004411581171810364) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 1098976173398310948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 9002893914660080746552) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 100063074762768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698504331) (lf 1004396184519131144) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 6124985639985762959368) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973577) (lf 102265520603152) (lf 1140973577) (lf 1140973577)) (node (lf 133603213631667) (lf 105560632983576) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 882786897200971796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283609) (lf 666609713080860684) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107127819) (lf 1135014320024813612) (lf 6107127819) (lf 6107127819)) (node (lf 66524816023577) (lf 9298023798844391161900) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406669852) (lf 1004410480183771174) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 9002839851673342902292) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 963875880890449984) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 972885278027612228) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1098981670956531748) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8560280145480326545468) (lf 13355901063)) (node (lf 7315365933) (lf 119852807913488) (lf 7315365933) (lf 7315365933)) (node (lf 1941645) (lf 1044940126038065160) (lf 1941645) (lf 1941645)) (node (lf 8121131123) (lf 882780298319003656) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013756563) (lf 107212852920344) (lf 12013756563) (lf 12013756563)) (node (lf 7852154917) (lf 119854284357656) (lf 7852154917) (lf 7852154917)) (node (lf 9076798002144061571222) (lf 1062930883168428052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 8560036924712169029644) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 878307492667850806) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 94565516967980) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313305) (lf 1062942977796333610) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023647) (lf 9002956945263654748180) (lf 2023647) (lf 2023647))) (node (node (lf 303139) (lf 138549404860512) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7516979278) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 1044943972181205062) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 1062968266563715108) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 9002839863767970807850) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 864776894657298448) (lf 2617548809) (lf 2617548809)) (node (lf 1035945575395639430) (lf 9298140915524447191126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 1044957723190165586) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3506553) (lf 8560262143176444936274) (lf 13624254603)) (node (lf 855780147877691534) (lf 864776894657298456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 891789698409218060) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 6936804508817045258248) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 136352529055768) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 111057050353700) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 828743699055018004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 1135014320964337722) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389140541) (lf 1135002771931398190) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 846770192460890148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3539279) (lf 8707836078174203740210) (lf 872488965)) (node (lf 860169) (lf 94565516541968) (lf 860169) (lf 860169)) (node (lf 1908873) (lf 122608834625599) (lf 1908873) (lf 1908873)) (node (lf 7584210991) (lf 1099000919389798492) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988677) (lf 13086916643) (lf 11610988677) (lf 11610988677)) (node (lf 925741) (lf 1116987273641295896) (lf 925741) (lf 925741)) (node (lf 46734814781461) (lf 860278798225293332) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 8560172030501967134728) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48932092846089) (lf 783720904101576748) (lf 48932092846089) (lf 48932092846089)) (node (lf 8120639543) (lf 7084333445201925619756) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 129755190755364) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 6789203541226405904404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 117658683621460) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 864795044787617948) (lf 981886980865081402) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693637) (lf 990895278490615868) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 972878680487821348) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 8707836081472738623544) (lf 4764803079)) (node (lf 3020251173) (lf 963872580610506768) (lf 3020251173) (lf 3020251173)) (node (lf 1941707) (lf 1004406080123928584) (lf 1941707) (lf 1941707)) (node (lf 111830139851395719213236274) (lf 7231790284410349322248) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1204243) (lf 13086867472) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322978) (lf 7516831768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254355) (lf 909808494965243924) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641107641) (lf 8559955859918876213260) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361547) (lf 864786796906020910) (lf 10537361547) (lf 10537361547)) (node (lf 136352328261814) (lf 981879282807242796) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353243) (lf 1004421475300212774) (lf 16980353243) (lf 16980353243)) (node (lf 974911) (lf 8117414150532183326740) (lf 974911) (lf 974911))) (node (node (lf 1318945) (lf 117660831318102) (lf 1318945) (lf 1318945)) (node (lf 141300197728441) (lf 105560633245760) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 1044942872669356068) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3506539) (lf 8117513256112264724548) (lf 13745036271623)) (node (lf 59926403915789) (lf 138546787287056) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 1062972116733624328) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131093) (lf 1044909887320260616) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946361877) (lf 107214061027352) (lf 1946361877) (lf 1946361877)) (node (lf 7852236857) (lf 136347495694360) (lf 7852236857) (lf 7852236857)) (node (lf 53332287348821) (lf 105014500835364) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599027) (lf 9002776796880513089548) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 1135001672419770412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 882803389875388466) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1827007) (lf 9002983966861419020308) (lf 1827007) (lf 1827007))) (node (node (lf 1368227) (lf 138551552344176) (lf 1368227) (lf 1368227)) (node (lf 1459221260487139394) (lf 117654187327572) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016101) (lf 1099000917913403462) (lf 16712016101) (lf 16712016101)) (node (lf 3522871) (lf 1098999263142838308) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 6936804531906789441586) (lf 1335429)) (node (lf 860199) (lf 85769423388688) (lf 860199) (lf 860199)) (node (lf 1908935) (lf 119854284406874) (lf 1908935) (lf 1908935)) (node (lf 68727060930605) (lf 990910671653404760) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3391869) (lf 9003056058540317540434) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 85769423388696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 945832893937762316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 7969822176946659196936) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 878301993364799516) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 85768350105628) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 122609640030244) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419772) (lf 945837291111481364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 105564055928896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107741) (lf 963870383332311094) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 972882535221231672) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1098971775351734308) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 9003056040948131495986) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 837765192095219728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979639883) (lf 630578720997998600) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 1099005867393450088) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 107212852920336) (lf 5301739535) (lf 5301739535)) (node (lf 532497) (lf 95665028186136) (lf 532497) (lf 532497)) (node (lf 51133264076821) (lf 860285395295158292) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955257345633878072) (lf 8117513223126915891208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252196339615170568) (lf 963877534184423468) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120639543) (lf 7084387488397454164012) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 134148203995172) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 8560090972305744085012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 6443139107) (lf 1564833) (lf 1564833)) (node (lf 1135012671898615964) (lf 105559559356480) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6778560549) (lf 1062972120223285308) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 1098979471933243428) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79187223900077411688054791) (lf 3408225) (lf 7969876248729490063420) (lf 79187223900077411688054791)) (node (lf 33538124898341) (lf 105558753935376) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906611403) (lf 909801897895477256) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 8559955857719852957704) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 119859854393360) (lf 5570256915) (lf 5570256915)) (node (lf 4094107699) (lf 7516880920) (lf 4094107699) (lf 4094107699)) (node (lf 103367511432038939215151174) (lf 972882532805312532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 828739301008506892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111123) (lf 963865988708352046) (lf 14698111123) (lf 14698111123)) (node (lf 16644571321) (lf 1135001672419541036) (lf 16644571321) (lf 16644571321)) (node (lf 138553297944732) (lf 1099000915765919782) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 7969876226739257507860) (lf 2105583) (lf 2105583))) (node (node (lf 2214797329) (lf 119857707090010) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231151776) (lf 1135012667536048192) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 1099000917779185732) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 1044943972181000228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9195012228) (lf 3285391) (lf 8117540277710028996676) (lf 9195012228)) (node (lf 130304812884109) (lf 1135024762163740688) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 6789149491433807593480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704491029) (lf 107215269134360) (lf 5704491029) (lf 5704491029)) (node (lf 4093943829) (lf 1135043453861691416) (lf 4093943829) (lf 4093943829)) (node (lf 53332287348761) (lf 105015306240036) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315739) (lf 9002839847275296391180) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 107214598438966) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 837765193840148526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1004413779524010034) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 9003074038853966594068) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368103) (lf 95660598820880) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 119853210615892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1004421477716131914) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 8560090982201348735014) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8707709970787567370278) (lf 90117)) (node (lf 819750800901554310) (lf 6442647568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504854511682) (lf 136347495694420) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 1062960569982378058) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033287691) (lf 3277173) (lf 9003056050843736145988) (lf 5033287691)) (node (lf 1433647) (lf 7516979216) (lf 1433647) (lf 1433647)) (node (lf 63228026183699) (lf 1004393985764278284) (lf 63228026183699) (lf 63228026183699)) (node (lf 138554908754148) (lf 9002758780282980319240) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10000416900) (lf 117660831105048) (lf 10000416900) (lf 10000416900)) (node (lf 11363716799950966112292) (lf 783712104586002460) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526963769369) (lf 122608163455012) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298289549712696230074) (lf 8707836057283482812428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 963877535123947578) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 981880382318870574) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 1004423675128807474) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 972868784883023908) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3244363) (lf 9002839868166017318962) (lf 1597575)) (node (lf 303113) (lf 837764092583575568) (lf 303113) (lf 303113)) (node (lf 1777861) (lf 138546787516512) (lf 1777861) (lf 1777861)) (node (lf 15906726061) (lf 1062972122102333528) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385041) (lf 837764092583575576) (lf 385041) (lf 385041)) (node (lf 48933972369477) (lf 1004423672578670604) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 8117414143935113560072) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 89620667432988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 981870487116922908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 120959097602084) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 1098959680723779604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270359) (lf 117660831105102) (lf 270359) (lf 270359)) (node (lf 103916399599773) (lf 9150449853951027707962) (lf 103916399599773) (lf 103916399599773)) (node (lf 8929278100447367282850) (lf 882808887433527356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457287) (lf 990889780730806308) (lf 3457287) (lf 3457287)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 9002857885863061717048) (lf 10000343173)) (node (lf 129205167055019) (lf 1116988373152940048) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328519691862294538) (lf 74773166325768) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 8117197971152999383048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 95668450738192) (lf 11745222791) (lf 11745222791)) (node (lf 3959873587) (lf 105558753935384) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 1004403881905946644) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456441) (lf 9003001974662858768392) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 94565516730412) (lf 6107144219) (lf 6107144219)) (node (lf 466969) (lf 864785692898099244) (lf 466969) (lf 466969)) (node (lf 68725987057693) (lf 860288695038050342) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 7969822183543728963604) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 136352529055828) (lf 1826971) (lf 1826971)) (node (lf 1581247) (lf 1116998268757901376) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1004413780731969604) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 990895278289027108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 9002956967253887303740) (lf 11208351879)) (node (lf 3020201997) (lf 1135012667535654928) (lf 3020201997) (lf 3020201997)) (node (lf 1613965) (lf 1004421473286946824) (lf 1613965) (lf 1613965)) (node (lf 16309182643) (lf 801715503818375176) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 136352529055760) (lf 14161191059) (lf 14161191059)) (node (lf 4094058517) (lf 117655261069336) (lf 4094058517) (lf 4094058517)) (node (lf 135804116164759) (lf 1044940126843371540) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302006923448) (lf 1044912086343516172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 981879283209945132) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1004421475568648234) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 6510092321) (lf 13087146080) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 138546787287118) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959)) (node (lf 3506485) (lf 990907372917112868) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 9002812842170206535722) (lf 90119)) (node (lf 8486322024707295297670) (lf 783712100156669968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 1135043453861691476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 990907373118521426) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3408249) (lf 9003002010946742485066) (lf 9597722763)) (node (lf 131403384971431) (lf 138546787516432) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 846753702135431180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 6936777487219280986120) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 10939662360) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 108858027065380) (lf 16711885015) (lf 16711885015)) (node (lf 70926889558109) (lf 747678904554389524) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121508719763613) (lf 102265521045562) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 95665028595758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1098983324385181746) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1098969576328445988) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3359055) (lf 9002857882564526833714) (lf 1597587)) (node (lf 7046733833) (lf 963864884028997648) (lf 7046733833) (lf 7046733833)) (node (lf 14564237449) (lf 122606687084582) (lf 14564237449) (lf 14564237449)) (node (lf 1135037413930598572) (lf 1044957723861254236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686673) (lf 981879282806915096) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045651) (lf 1099000914021089292) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024345) (lf 7748515291257270468616) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 31337759285257) (lf 107212853608476) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1134992876326617116) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 127556167467044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 6789167512429386874900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778267) (lf 13087146062) (lf 778267) (lf 778267)) (node (lf 139101174472877) (lf 102261024522298) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258181) (lf 1004413780195098684) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 846777889042399268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 7969939296925250109496) (lf 882786900221427845)) (node (lf 8633913990596238000266) (lf 1116992771199516688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053962173196812426) (lf 1004400582565707784) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 6567707497755597504520) (lf 7986896979) (lf 7986896979))) (node (node (lf 18143082815497) (lf 107214866432016) (lf 18143082815497) (lf 18143082815497)) (node (lf 133602945163411) (lf 1116998268757737496) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 1004410478975811604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283577) (lf 6272559594774731063308) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 819750800632234030) (lf 6107389979) (lf 6107389979)) (node (lf 8120639513) (lf 94564443078700) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715726983196) (lf 1004411579695415334) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007711) (lf 7453331363877431509012) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 117658683703382) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 981890278326222912) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 1004421477313478724) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 945863679390810148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 9003002003250161090620) (lf 13356032135)) (node (lf 7315234829) (lf 6443139088) (lf 7315234829) (lf 7315234829)) (node (lf 15906611341) (lf 1044909887320743944) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867093) (lf 891787497707962376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 94568939094040) (lf 14161240211) (lf 14161240211)) (node (lf 7852154901) (lf 1117012562409111576) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002144061472918) (lf 1062972117538930708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 8707610877302113878028) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 107214598160438) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 1116987273641721900) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800609) (lf 860288695843356722) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023615) (lf 8117540251321749930004) (lf 2023615) (lf 2023615))) (node (node (lf 319523) (lf 138551552344160) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 136347495694414) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 1044957722384859206) (lf 8121098345) (lf 8121098345)) (node (lf 3424567) (lf 1098997064119549988) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 8707836073776157229098) (lf 1106053)) (node (lf 7046750245) (lf 85767544340496) (lf 7046750245) (lf 7046750245)) (node (lf 1630405) (lf 117655261151318) (lf 1630405) (lf 1630405)) (node (lf 15772246187) (lf 1062964968028889170) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3187075) (lf 9002984000946279481426) (lf 11476787339)) (node (lf 1071961176664260774) (lf 85767544340504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 1004411577950584844) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 7231952413996934955016) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659603) (lf 138551552344088) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 85768350056476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 122609103093796) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 846758097832935444) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 105564055699520) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 864791189650931766) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1004411580903374904) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 972870983906312228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 9002983983354093436978) (lf 4630585349)) (node (lf 7046897673) (lf 1116987273641295888) (lf 7046897673) (lf 7046897673)) (node (lf 15638143113) (lf 122609103093823) (lf 15638143113) (lf 15638143113)) (node (lf 7449960527) (lf 1062977062656868447) (lf 7449960527) (lf 7449960527))) (node (node (lf 11611119757) (lf 13087014947) (lf 11611119757) (lf 11611119757)) (node (lf 4362444817) (lf 1135001672419213336) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158293) (lf 747678908379611156) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 9002893888271801679880) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84626873552489231146975240) (lf 878301994438541356) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 783720900679024684) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555817045) (lf 129749620613156) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 6936777493816350752788) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 117660831105108) (lf 1319067) (lf 1319067)) (node (lf 1135012671898730668) (lf 1116994970223116346) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315693605) (lf 1004423675799896124) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 990893079265738788) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 9002983986652628320312) (lf 4764852231)) (node (lf 4094009387) (lf 102262098051088) (lf 4094009387) (lf 4094009387)) (node (lf 1663117) (lf 882780300131205128) (lf 1663117) (lf 1663117)) (node (lf 16577896691) (lf 7748299118475156291592) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 13086916624) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177395601554) (lf 117653516222488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587159) (lf 1004413777510744084) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956185305) (lf 8707529812508821061644) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550643867) (lf 107214061289518) (lf 12550643867) (lf 12550643867)) (node (lf 136352328261814) (lf 94564443127852) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1004423674323501094) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 8560136008302017871892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 1117010366271782998) (lf 2214830105) (lf 2214830105)) (node (lf 869299194305118368) (lf 1116998268757999680) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 1044957722250641476) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1062957271447273508) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677795333) (lf 3178861) (lf 8560235113882099269700) (lf 1677795333)) (node (lf 59927477723149) (lf 117654187327504) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322848423038629232654) (lf 1098953083654234120) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389566549) (lf 1062924286098178056) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190542357) (lf 107214597963800) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825508373) (lf 138546787385368) (lf 3825508373) (lf 3825508373)) (node (lf 66526426882133) (lf 122606686879780) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 6789203536828359393292) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 100066497658934) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 9298276000423524368428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 1004410480989077554) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 8560280123490093989908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 1459212463387459588) (lf 117655261069396) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136355080093924) (lf 945866978798223434) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359035) (lf 1062977062656868388) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 7231952437086679138354) (lf 1597573)) (node (lf 3825524745) (lf 1116978477548142608) (lf 3825524745) (lf 3825524745)) (node (lf 1630345) (lf 1117012562409160794) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314408036) (lf 1004423677678944344) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 9003002018643323879512) (lf 7453250302387237781643)) (node (lf 385069) (lf 1116978477548142616) (lf 385069) (lf 385069)) (node (lf 1089988771729391762) (lf 1004418175020449804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 8117396129536604045320) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 85769423847452) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 118753161895972) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 972858889278357524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 107215269527616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 981884780768084022) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1004421476508172344) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 828760191729549348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 9003074055346641010738) (lf 2483200005)) (node (lf 102816082665643) (lf 864786790262095888) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081278475) (lf 1004379691844468744) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877742) (lf 5460866824533992112136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5301723147) (lf 94560953065488) (lf 5301723147) (lf 5301723147)) (node (lf 925761) (lf 864791188308672536) (lf 925761) (lf 925761)) (node (lf 64327403610181) (lf 801722103908155412) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554793) (lf 9002956938666584981512) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 981891932693938220) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136281) (lf 837764096207568940) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 134155384815652) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 9002812830075578630164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 13087014996) (lf 1826977) (lf 1826977)) (node (lf 532543) (lf 963875879145603136) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1099000917242314812) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 882808885621522468) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 8117450201319434911804) (lf 9597689991)) (node (lf 24741897609229) (lf 963875879145439248) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832722061) (lf 1004413776705437704) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 8707529810309797806088) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 10939531280) (lf 5570453523) (lf 5570453523)) (node (lf 3825623077) (lf 136347495596056) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215151126) (lf 972858889748545556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 846753699786424332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 8043744281021662281772) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1004400584847409194) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 8117450179329202356244) (lf 2105567) (lf 2105567))) (node (node (lf 4362346521) (lf 119859854573658) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119008) (lf 117653516222542) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 909835982755938374) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 1062958370958917668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3441009) (lf 9002983993249698086980) (lf 1138699)) (node (lf 103365704237196) (lf 119853210615824) (lf 103365704237196) (lf 103365704237196)) (node (lf 50033618231379) (lf 105012755988492) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 6936723444023752441864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 13086867480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7852236837) (lf 6715389547731715719196) (lf 7852236837) (lf 7852236837)) (node (lf 66526426882073) (lf 122607492284452) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315707) (lf 8560136003903971360780) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 1116999922186387510) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 837765195719196718) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 828753594659684388) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691372583) (lf 100059182202896) (lf 3691372583) (lf 3691372583)) (node (lf 1876165) (lf 119854284357716) (lf 1876165) (lf 1876165)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 9002812839971183280166) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 8560172046994641551398) (lf 155653)) (node (lf 1035927981531652258) (lf 7516389392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027664488512300269574) (lf 138546787385428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 1062972121162809418) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 3309941) (lf 9003002008747719229510) (lf 2885902347)) (node (lf 3154468903) (lf 136347495694352) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222141603906) (lf 801717705861644300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105316) (lf 6789167505832317108232) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85771907383428) (lf 119859854393368) (lf 85771907383428) (lf 85771907383428)) (node (lf 11363716799950966112276) (lf 7084387479601361141788) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12691900407449987498068) (lf 107764957872164) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2072701) (lf 8560280119092047478796) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 981891933633462330) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124061) (lf 95663954755630) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 1044940128856637490) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 990883183660941348) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3260747) (lf 7969840214434912895026) (lf 1204363)) (node (lf 860197) (lf 864785690750451728) (lf 860197) (lf 860197)) (node (lf 1908933) (lf 1135043453861691488) (lf 1908933) (lf 1908933)) (node (lf 16980484325) (lf 1098997069152944216) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997286160605194) (lf 3383707) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 925743) (lf 864785690750451736) (lf 925743) (lf 925743)) (node (lf 64327403610195) (lf 1044912086343999500) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 8560136001704948105224) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 85768349966364) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 9298140883638609985564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 120952655151140) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 6567788569145960087572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 119859854393422) (lf 778273) (lf 778273)) (node (lf 139100906021037) (lf 9298023806540972556346) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 1004410481660166204) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1044932977064558628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 7748515317645549535288) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1135002771930857488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 122604673597448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 8707493781512778776584) (lf 1990771) (lf 1990771))) (node (node (lf 95667109314694) (lf 107214061027344) (lf 95667109314694) (lf 95667109314694)) (node (lf 7717969971) (lf 963875879145439256) (lf 7717969971) (lf 7717969971)) (node (lf 64327672045589) (lf 846758100181942292) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775325369) (lf 8707908112678497615880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644179) (lf 107213927350316) (lf 3959644179) (lf 3959644179)) (node (lf 991289) (lf 864785693971841068) (lf 991289) (lf 991289)) (node (lf 68725718556701) (lf 1004403883113906214) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 8560117993903508357140) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 138546787287075) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 1135012667535818816) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 945863680263340100) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 1044938474622779428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8117540273311982485564) (lf 13355835527)) (node (lf 7315234853) (lf 6443089936) (lf 7315234853) (lf 7315234853)) (node (lf 1941725) (lf 990866691188293640) (lf 1941725) (lf 1941725)) (node (lf 9224480056519836713138) (lf 828737101985251336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 138549404860432) (lf 12013723795) (lf 12013723795)) (node (lf 7852236851) (lf 1117010363385823256) (lf 7852236851) (lf 7852236851)) (node (lf 9076798002144061571270) (lf 1044916484390510612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 1062926485121433612) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51129237069837) (lf 1135002774548742190) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 981879284283686956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 8560235087493820203028) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 136350381572192) (lf 12953329821) (lf 12953329821)) (node (lf 680003) (lf 117654187327566) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 990900776048754758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522869) (lf 1098993765584617508) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 7969822195638356869162) (lf 155655)) (node (lf 319525) (lf 819740897712504848) (lf 319525) (lf 319525)) (node (lf 15503909063) (lf 981902372954128470) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1004423677276291154) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3424633) (lf 9003074068540780544074) (lf 10403029131)) (node (lf 131403384971407) (lf 1135043453861691408) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 1004406080392364044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 8560090965708674318344) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 13087146008) (lf 1677910023) (lf 1677910023)) (node (lf 93694038668630720082395158) (lf 864776895999770652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16644776150) (lf 122608834625572) (lf 16644776150) (lf 16644776150)) (node (lf 70926889361469) (lf 765693303332306964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103914386137229) (lf 107214866874426) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 1116988373153349678) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1099000916571226162) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 801734195516096548) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 9002893911361545863218) (lf 7158066364012550996100)) (node (lf 466953) (lf 981879282806915088) (lf 466953) (lf 466953)) (node (lf 1908953) (lf 122607492390962) (lf 1908953) (lf 1908953)) (node (lf 1957999) (lf 1062970465587028060) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 3539327) (lf 11610988683) (lf 11610988683)) (node (lf 532525) (lf 94564442800152) (lf 532525) (lf 532525)) (node (lf 51132995624981) (lf 105013292859412) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 7969876220142187741192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945329673) (lf 1116999920441557020) (lf 48929945329673) (lf 48929945329673)) (node (lf 466999) (lf 1116978477548830748) (lf 466999) (lf 466999)) (node (lf 9224371956933029609626) (lf 127550328922148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653501) (lf 8707628896098669903892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 188431) (lf 138551552344142) (lf 188431) (lf 188431)) (node (lf 139101174472861) (lf 102262098264122) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 1004418178241675324) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 882806686598234148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9002956965054864048184) (lf 1105927)) (node (lf 8633913991695749628042) (lf 864793387331960848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663173) (lf 860288693024784392) (lf 1663173) (lf 1663173)) (node (lf 8255332435) (lf 6789068426640514777096) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957193) (lf 105564055535632) (lf 1140957193) (lf 1140957193)) (node (lf 133603213598867) (lf 5637783576) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 7748299120674179547148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85232590957988797898440714) (lf 878301994572759086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136902151184567) (lf 94565516820524) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492372788973043740) (lf 1004413778718703654) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974959) (lf 7748479269057321205780) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 117660831187030) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 9150566950839874437184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 972885277557686308) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 8117477227315245695044) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 7516880912) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970471896088716) (lf 1044957718224109576) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389599349) (lf 972852292208590856) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161436819) (lf 107213926793240) (lf 14161436819) (lf 14161436819)) (node (lf 4094107685) (lf 1135026961187029016) (lf 4094107685) (lf 4094107685)) (node (lf 9076798001593970114710) (lf 1098983322371915796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 6789167508031340363788) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569869) (lf 107214598209590) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 1135001672419639340) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695256) (lf 1004403883919212594) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958111) (lf 8560262109091584475156) (lf 1958111) (lf 1958111))) (node (node (lf 352291) (lf 136352529055856) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 138546787385422) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 1062958370959122502) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473719) (lf 1044956066809085988) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 9002983978956046925866) (lf 1138821)) (node (lf 466983) (lf 963856087935844368) (lf 466983) (lf 466983)) (node (lf 15637995717) (lf 1117010363385905238) (lf 15637995717) (lf 15637995717)) (node (lf 9224444023324234301610) (lf 1062972121699680338) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3219847) (lf 8560280157574954451026) (lf 11476885643)) (node (lf 1071961176664260750) (lf 981870486713761816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 909804096918732812) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 7453313342881852227592) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659591) (lf 878296495806578716) (lf 5838659591) (lf 5838659591)) (node (lf 101717107957927) (lf 963856087936303132) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 115461539381284) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 882786895388770324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 107215269298240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 100062001217590) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 1004413779926663224) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1044928579017981988) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 8560280139982768406578) (lf 1409392645)) (node (lf 32438747504683) (lf 1135001672419213328) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874094915720) (lf 122610042732607) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449731119) (lf 1062977070374420584) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907278172292) (lf 13086425104) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834157) (lf 864786790262095896) (lf 7583834157) (lf 7583834157)) (node (lf 51133264076869) (lf 1004393986301149204) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643491687329514818043960) (lf 9002902895471056437256) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054144109948558278664) (lf 107213927071788) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 7896026213243641315372) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 129757338239012) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 7231925398996240449556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 119852807913507) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 1135009369001033786) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 1044957721713770556) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 1044936275599491108) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 9003002001051137835064) (lf 4764917767)) (node (lf 3020251149) (lf 1116994970222805008) (lf 3020251149) (lf 3020251149)) (node (lf 14832722117) (lf 891787499385962504) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 7969660047360073564168) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 117660831105040) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376418857106) (lf 119852807913496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003847) (lf 945837291984273428) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 747674506507878412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698127515) (lf 95668451049518) (lf 14698127515) (lf 14698127515)) (node (lf 16644513974) (lf 94565516869676) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766813) (lf 1044957720237375526) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 9002857866071852417044) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151800) (lf 1135012667535917120) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1062957271447494724) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 1098986069003108388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1677860873) (lf 3244397) (lf 8707809066472044118084) (lf 1677860873)) (node (lf 103915460059277) (lf 117655261069328) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879339945998) (lf 1098953083654496264) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676557187077582389332) (lf 1098953083654012936) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677893637) (lf 107214866432024) (lf 1677893637) (lf 1677893637)) (node (lf 7852204069) (lf 136347495825432) (lf 7852204069) (lf 7852204069)) (node (lf 48934106603545) (lf 105014769303588) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599003) (lf 7969822179145682452492) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 107214598307894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 819750795330633774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450662432) (lf 891810589130145842) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105473) (lf 9003001981259928535060) (lf 2105473) (lf 2105473))) (node (node (lf 1466531) (lf 85763786211344) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 1117010363385823316) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 1099005860212703268) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 7969822200036403380274) (lf 1138823)) (node (lf 7046897703) (lf 1134992876326060048) (lf 7046897703) (lf 7046897703)) (node (lf 15638143175) (lf 1135026961187078234) (lf 15638143175) (lf 15638143175)) (node (lf 13429734148749317144620) (lf 1044953867785855064) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3441021) (lf 9003074076237361938520) (lf 1155085)) (node (lf 3154485265) (lf 1134992876326060056) (lf 3154485265) (lf 3154485265)) (node (lf 1089990970752647314) (lf 972854491702034444) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 107212853379100) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 1116978477548601372) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 118760074313764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 990873288056274964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 1116999922857476160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 1116992771199991862) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 1044957721445335096) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 846774590507466788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 7231970454783723536440) (lf 4630683653)) (node (lf 96218878664843) (lf 95663149137936) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175328519692063694914) (lf 666607518017028104) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 630578717038575624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 94568939094032) (lf 5301723143) (lf 5301723143)) (node (lf 925713) (lf 100063074762776) (lf 925713) (lf 925713)) (node (lf 48933972254741) (lf 1004400583371014164) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554777) (lf 8560262102494514708488) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107194376) (lf 94564442988588) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 532537) (lf 9150422824656682041388) (lf 532537) (lf 532537)) (node (lf 68725718605853) (lf 1004396186532397094) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 6936804515414115024916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 7516880931) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 981890277923520576) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 891816085010481188) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8560172059089269456956) (lf 10134560903)) (node (lf 59926403964965) (lf 105559559241744) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906463885) (lf 945830694914506760) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 9002677715489687502856) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 13087014928) (lf 10134659219) (lf 10134659219)) (node (lf 3825623061) (lf 138546787287064) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748167) (lf 1004421474092253204) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 882782497342259212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 107214061436974) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 963864884700430380) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004403883382341674) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 8560172037099036901396) (lf 2105535) (lf 2105535))) (node (node (lf 6509830169) (lf 1117012567442522202) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 119852807913550) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1004413780866187334) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 1044946171204288548) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 8560280149878373056580) (lf 2885787659)) (node (lf 129754989961386) (lf 119854284357648) (lf 129754989961386) (lf 129754989961386)) (node (lf 63228026200147) (lf 76972189581324) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982863588) (lf 7969741112153366380552) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771907383428) (lf 5637431320) (lf 85771907383428) (lf 85771907383428)) (node (lf 7852236821) (lf 774704903452196892) (lf 7852236821) (lf 7852236821)) (node (lf 66526963769429) (lf 105015708942372) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250203) (lf 8707709956493916209164) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 1135014320695902262) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575931) (lf 864786791604420654) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 972882534818578482) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 846767993437601828) (lf 8658067521) (lf 8658067521))) (node (node (lf 88859811120685952352403462) (lf 105557411430416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1117012562409111636) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1004423676739420234) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 7969822193439333613606) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 8560262118987189125158) (lf 286725)) (node (lf 1035923583015338118) (lf 136347495104528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 136347495825492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 1099000918181838922) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033385995) (lf 3252619) (lf 9003074066341757288518) (lf 5033385995)) (node (lf 25841409253391) (lf 138546787385360) (lf 25841409253391) (lf 25841409253391)) (node (lf 102157552558725185994768402) (lf 1004400582834143244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 10470203524) (lf 10939531288) (lf 10470203524) (lf 10470203524)) (node (lf 11363716799950965997588) (lf 837755299040804892) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12691792317210438565912) (lf 107758515421220) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 68727732019293) (lf 8707908114877520871436) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506840682645) (lf 102265520914490) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107771) (lf 95665028497454) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 1044957721042681906) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1044926379994693668) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3293515) (lf 8117414167024857743410) (lf 1597579)) (node (lf 3825508361) (lf 94563234840592) (lf 3825508361) (lf 3825508361)) (node (lf 1613961) (lf 1135043453861691504) (lf 1613961) (lf 1613961)) (node (lf 15906676909) (lf 1099000919121363032) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997285959254020) (lf 3441023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362461201) (lf 94563637493784) (lf 4362461201) (lf 4362461201)) (node (lf 48933972369429) (lf 1044957718492545036) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077785) (lf 8707709954294892953608) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759301641) (lf 107212853477404) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 85769423945756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 122610311200804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 8560036929110215540756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221207) (lf 10939531342) (lf 221207) (lf 221207)) (node (lf 139100906021021) (lf 102261024473146) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315726437) (lf 891816086688284732) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1062947375842476068) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 7969876246530466807864) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 100061195714576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15772377291) (lf 1004393985495842824) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 666607514057605128) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973581) (lf 107214597963792) (lf 1140973581) (lf 1140973581)) (node (lf 102816619585683) (lf 105559559241752) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 1004406080929234964) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283625) (lf 9003056017858387312648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644171) (lf 1116999921515298860) (lf 3959644171) (lf 3959644171)) (node (lf 8120639513) (lf 9150449846254446313516) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 1004406082137194534) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 8707691946493453205524) (lf 1056863) (lf 1056863))) (node (node (lf 1564823) (lf 138551552344148) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 963875879816708160) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 1004418178778546244) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 1062952873400696868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9002983988851651575868) (lf 11208417415)) (node (lf 4094009357) (lf 117653516222480) (lf 4094009357) (lf 4094009357)) (node (lf 1810573) (lf 1004423672310235144) (lf 1810573) (lf 1810573)) (node (lf 2007157) (lf 846751500763168776) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 138551552344080) (lf 14161207443) (lf 14161207443)) (node (lf 3422855189) (lf 119853210615832) (lf 3422855189) (lf 3422855189)) (node (lf 8191327264458147414166) (lf 1044957719029415956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 1098955282677268492) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 878304194132918326) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 9298140892434703007788) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 1044957720505810986) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 8707809040083765051412) (lf 2023663) (lf 2023663))) (node (node (lf 12886220956) (lf 136352529055840) (lf 12886220956) (lf 12886220956)) (node (lf 1614019) (lf 119853210615886) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1044953867785797668) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8707691958588081111082) (lf 155659)) (node (lf 3825524773) (lf 837755296490422288) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 9150566962934502342742) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 1044950569250971730) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3449251) (lf 8117540285406610391122) (lf 11476770955)) (node (lf 131403384938639) (lf 837755296490422296) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 882782499154460684) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 9002812823478508863496) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 136350381572120) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 864776897878818844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 111063492804644) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 801722100888141844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572181645) (lf 1116999922454822970) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 1116988373153480750) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 1004406083345154104) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 828755793682972708) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3490127) (lf 8560262125584258891826) (lf 1089541)) (node (lf 860217) (lf 94564442800144) (lf 860217) (lf 860217)) (node (lf 1777801) (lf 122608163479612) (lf 1777801) (lf 1777801)) (node (lf 7584211023) (lf 1062972122370768988) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 107212852977692) (lf 10537246853) (lf 10537246853)) (node (lf 368657) (lf 94565516541976) (lf 368657) (lf 368657)) (node (lf 64327135158341) (lf 122605478903828) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943320) (lf 8117450172732132589576) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846101) (lf 1135014318951071772) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 1134992876326748188) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956382669815962) (lf 127558314950692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 9002776801278559600660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778263) (lf 117653516222499) (lf 778263) (lf 778263)) (node (lf 139100905906333) (lf 981886979791339578) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852630117) (lf 1004421476776607804) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 945857082320945188) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 8560262128882793775160) (lf 2617319431)) (node (lf 1417261) (lf 102260219002896) (lf 1417261) (lf 1417261)) (node (lf 1810635) (lf 1004403881100640264) (lf 1810635) (lf 1810635)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 107215269134352) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 837769598262853778) (lf 6443089944) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 1004411578487455764) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 8117234002149041668108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361555) (lf 837765199141748782) (lf 10537361555) (lf 10537361555)) (node (lf 12886417590) (lf 963864884029325356) (lf 12886417590) (lf 12886417590)) (node (lf 12839492374438441811996) (lf 1004418176765280294) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974943) (lf 7969840197942238478356) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 117655261069347) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557171361) (lf 9298140903429819285568) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 990899676335603748) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3211625) (lf 7969939303522319876164) (lf 1122313)) (node (lf 59927477723173) (lf 136347495596048) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028197556295) (lf 1062924286098661384) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306045013) (lf 990866690986508296) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220629) (lf 95668450738200) (lf 1220629) (lf 1220629)) (node (lf 4094107669) (lf 7516979224) (lf 4094107669) (lf 4094107669)) (node (lf 1777753) (lf 1099000914557960212) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 8707628891700623392780) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 963877534855512118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 1116987273641852972) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 1004406082942500914) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958079) (lf 8707836061681529323540) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 138549404860528) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 981902372551442516) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 1062972120894373958) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 1062970465587003428) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 9003001993354556440618) (lf 1204357)) (node (lf 319497) (lf 85768349646864) (lf 319497) (lf 319497)) (node (lf 1777863) (lf 1135024762163822678) (lf 1777863) (lf 1777863)) (node (lf 1941613) (lf 1099000918718709842) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3375485) (lf 9003002015344788996178) (lf 13624369291)) (node (lf 1071961176664227982) (lf 85768349646872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954113218) (lf 1004413776973873164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 7748461248061741924360) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 981870486714220572) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 115455096930340) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 909808493555646484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 105559559266368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107757) (lf 100062001266742) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1004418177973239864) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1062942977795899428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 9003001997752602951730) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 819750793317302288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 127558314950719) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1099005860212703327) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 89620666875920) (lf 3154255887) (lf 3154255887)) (node (lf 7583670289) (lf 95663149137944) (lf 7583670289) (lf 7583670289)) (node (lf 64327672078421) (lf 1004396185324437524) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445145505848) (lf 9002920909869565952008) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 107213927120940) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655833) (lf 819749697698054188) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 134153237332004) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 7969795161945964691476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 119859854393428) (lf 1319055) (lf 1319055)) (node (lf 1135011022429847708) (lf 1116994970223247418) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564517) (lf 1062952873400983612) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 1062950674377408548) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 7748515319844572790844) (lf 4765048839)) (node (lf 7315234859) (lf 1135009369000722448) (lf 7315234859) (lf 7315234859)) (node (lf 13624713357) (lf 1004411577682149384) (lf 13624713357) (lf 13624713357)) (node (lf 16443662547) (lf 8117233999950018412552) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 119857706909712) (lf 5570224147) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 6443139096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 1004418175557320724) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956054201) (lf 765688905285795852) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627475) (lf 107214061338670) (lf 12550627475) (lf 12550627475)) (node (lf 136352328261814) (lf 1116987273641623596) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 1098983323579875366) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 119859854442586) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 1116998268758130752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 1062972120760156228) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 972886377069330468) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9002956971651933814852) (lf 9739988966106397196292)) (node (lf 130304812884139) (lf 1117010363385823248) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 1099000913752653832) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 6567788562548890320904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704458261) (lf 105564055535640) (lf 5704458261) (lf 5704458261)) (node (lf 7852204053) (lf 138546787516440) (lf 7852204053) (lf 7852204053)) (node (lf 66526963769431) (lf 122606955348004) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 8707691942095406694412) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 100066497790006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 819750797209681966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 9003056024455457079316) (lf 8658067577) (lf 8658067577))) (node (node (lf 368677) (lf 94560952975376) (lf 368677) (lf 368677)) (node (lf 11953940565910645915652) (lf 1135024762163740756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 972888576562495562) (lf 8255283307) (lf 8255283307)) (node (lf 3440955) (lf 1099008059235991588) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 8117396152626348228658) (lf 1204359)) (node (lf 7046750217) (lf 783720896249823248) (lf 7046750217) (lf 7046750217)) (node (lf 14564253833) (lf 1135026961187209306) (lf 14564253833) (lf 14564253833)) (node (lf 13429788191944845590572) (lf 1044957723592818776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3506557) (lf 9003056064037875679324) (lf 24740957921293)) (node (lf 7583686701) (lf 783720896249823256) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056095482002) (lf 1004421473555382284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 1134992876326518812) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 118753631862820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 1044916484390027284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615890572) (lf 5637783587) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 864793388674187322) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 1062972119954849848) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 882803388063301668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 7969840217733447778360) (lf 4630814725)) (node (lf 129204361732267) (lf 95663954444304) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175256455500754599946) (lf 1004384089891045384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 6789032397843495747592) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 94562496643088) (lf 5301985295) (lf 5301985295)) (node (lf 7583834129) (lf 102260219002904) (lf 7583834129) (lf 7583834129)) (node (lf 64327403610133) (lf 860288693830090772) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554745) (lf 8707836055084459556872) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 94565516541987) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 864785692092792876) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 860285396503117862) (lf 68725987057749) (lf 68725987057749)) (node (lf 9335178535360133824700) (lf 7231952420594004721684) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269903) (lf 13087146068) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 105559559405632) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 909830483788398628) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 9002893916859104002108) (lf 11208302727)) (node (lf 59926403964941) (lf 105560632983568) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810629) (lf 1004418174752014344) (lf 1810629) (lf 1810629)) (node (lf 16846315731) (lf 747672307484622856) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 10939662352) (lf 10403094675) (lf 10403094675)) (node (lf 7852204083) (lf 981902372551442456) (lf 7852204083) (lf 7852204083)) (node (lf 119311441748119) (lf 990873288258060308) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 972854491231846412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373275) (lf 95668451278894) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 963864885774172204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 891806191083634730) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 1135026965952036954) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 6443139150) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 945864779774967878) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 1062960569982205988) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 9003002007648207601732) (lf 5033271307)) (node (lf 129753983303820) (lf 1117012562409111568) (lf 129753983303820) (lf 129753983303820)) (node (lf 63228026216531) (lf 122604942032908) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 8560036922513145774088) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 13086916632) (lf 85771907383428) (lf 85771907383428)) (node (lf 7852040213) (lf 8043555121041219354652) (lf 7852040213) (lf 7852040213)) (node (lf 53332287332377) (lf 122607894986788) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250171) (lf 9002857861673805905932) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 107214866595898) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 864786792409727022) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 1004421476105519154) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 882796790993436708) (lf 8658034801) (lf 8658034801))) (node (node (lf 100617059360903) (lf 5637341200) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 1135026961187029076) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 1044946171204460618) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p27956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d416842d583ea0b52126c1f3049910461f48410893b0fb424e44e58ace1392273c56709cd0f561e183d487af0f0c1eb43d387860f4a297c5650a5d14ae2b2852a8a531594294452d8aca14b28b4c3e92329454e1f691528b4316848b4512583ca449286ac56721a943de0fa90f6a1c30f1c87050c583e243128d4c5bd0cf93c760968f1ca34f04dc8d2c85b0f73223c3dc4295840608242ee8294a3470a4406180788f9b1f340d851a1807a0fda8cfc04901f9210e43088428fd7223c3f5519d82a606528cdc813110946660f283d88dcb017c37251978ee60a3c0e7519580d6178c20851938186030401643f787be0fda8c8c5930046081a8c7c55d0f1215c28c6c2af0562297a7b0cf61094a12fc25d8f569ec33d8425984af1eb13d867b084c720dd126e1f6849aa31705040b95189896641c28c3c7810ac2460423d884b109a229444d8857107e44a40d184daa30b1e0427e85411c86460e0eb886302e61f2640487c8a303052c377847b0a3945fe37b83729e333c647e58f15095a3f3a2bac55d0ae945f628084fd09e62b828bcc85b111b223c4464e438aba075c2a085709c7745e4721816b02da38ea721ce5702ce390a8bdc5d90be545e67278e4102d23a8a8bbc05f008601e28bacf5f20f6129c83b51739eea41fc25890968937198c24d517199de385c2588dd8a0c73d5483184b120bd126e076849aa2df244403a88e2a2db050c23d851aa2d70fac30985a2a2d3164c011820886eb0f141ba516780be01e23edc7fd0fb5459657290a708f630528b1c0e30939458600d802300f1457e8a89154a2bb010c07f915b803e01e28abd1571a4d45662b3850ca2af34642508d20a2ab017c10451538aca159c24b51518bc217743b9514f84760dca8a6c3ed01c6126a8a5c6f706e93c668a58f1909523c728a5c4c309623f8a8a4c78d07ad451e1f6849aa28b07c42ec820486ef0f141bb5143878a1bdc1bb514182a6066a89fc7770cda1c6a14bc3c9052d44f61e181e507a544ee14991398c7218dc2d143f387be0fca11cc25f047144de2088434a26b16ac1fb47a990de1ea2762c75f0eaa1b8a740ce8104323b12899c7790e3544c61e286550cb20de23ebc03907f316c41fc42398b6217ec1ef81ed00fa00e411c87d707f1204e42a8812a25f1704398867c9d871ccc33f4eb9902a1ece3fe87b29d5f3ae476184af1d5d42ce2f190b2a25b03e40b9512b8b761764882512989fa15c2893c78d0e7944961d691238f1a0f62890c77d0799447e2ae87850ae544761ef85b107e920e62d78838a23744143c58772a2330fa42b38410a22f1b0c36a8772a22b022411b4a3b854a0aec51d511381da127a188c3bf06211e9601983f500ee1e94406511180660fd2887c3e900ca1042886c3152165442e27884f915b9442642c910791361f0a882c6f30de2168a881c60b0c75081e0f88206a16707c485943db87861e3c1a683daa2030f0c1ed50ff8b7a1b3c2f950fd900a217e430885ea1f7011c06e802ca1f31bbc0a58360a1ef198c07682d2833f194c2d186950d0106760ce81b3033d43c62c190f10c3d40762e8805708111e9644a87a48f27403482785bf208e16f42dd90510f263bd47d8905305fe0bec1748f43207e407487ac0e1008e063407e46e580d610d2370c6e50eae1b8243ac70f0c3d1e663cc88750c3943ce40b880aa1e321cc4498864a1df18fc30e50ed816a05e40c181cea1d7017402d801321be43a61b481cea1cf0fd430f90e5901e438e4438874a1bf062405a500d844a3ec23ebd0df0fad1e4e7d882710c2e00dc82981e90b4a16342c483df07de171c87182ff203a3d0c17d80e105aa40fc1ad8363201a01f42fd82390fae1e4c405887307f219cc30f50e38b7a3ec41749052a1c31a8c0908324903f207c86fc893101543760668e98a1b7063c07f50d98b6a00f426383f8a1af198438082d4a1ab1a8c09084e8a1a7075c0d885710f96229442b451f8a3e06c4426889b0f99434640f88930f51433e35d86c70ee54336088868d02761adc865c7bd10c22242864c1b7036a0a5c3b38326a18f18242d180270495041e37a852a8203041c00b81009c8b431c13282631c89431e71e826b1ce51b4e04780b48d831b043698772a18b176418c80670411430e06e80fca18317e430f40df8b4618ec32a877281bb037c06e81ce8b8716fc2e18ff28e830f2414a473f8e7e1d543a050af83ea42ba413c8270fad42fe449881e902f1e4c40b486f91261f5a41cc7110c3d1e6e3cd88388f2b1e5443748198f2a206241bc823110e20da85ec79f0fb1209e449887285230f24148479f8f3e209a3eac8930fa942ee07181048f5f21fc3d750b98236047c01650b7823a046401643d987860f6285ac6f502aa14aa859c06b04111a161cf81e507b119fe34285890cfd3bbe132826304a23bba76fcfe904d63b7a858cff704d63b9a572c4ff09fa13c457250af81c2196416950ab836a06f40cd5023836e06fc0cd5019a04640648558fc905b640aa811d02305e20b641768fa8a15b1d743aa815306e942ae16f82f51f3923164628961054e238280cd0192047408c17282fb1f35408e7dc82e1204540667d5901905d2410a854c33f06822442462c2a9057e2312853d0a709fa13cc60650a7983613c460750a5808e0412851c4a3096a3d8a850c1e30799) (q (ReplayFast.packedGroup 6 0x1de43398a55073e2a1429f906b0aa629fc3748b89140d295652a8b8d140d2ede16190f8971b1bac3398779150a2e2629f81dd23fd1f965db839f07a60cac34290ad05821dd49058b89241a19cc15b8b8d1562078429f80f70fca1022906c2b716ad2e26342839f215a054c382867f0166479c0ca80e10206010c5c486731dff3bfc0668ea897130aac5c4520b98422bd460381e10a7e03dc33984ff0ae21f9618287e510c5482689d9132a40f0c143ef87b6976f0af45db520581c20b3a901c12109d52ede610877b176d480689d911e976f30845db8af5180e0784375853f0ce647fe27f91fd8ae247ce89d871aa29f1dec8a751ad87da0fac2944bb38d220c42594d1ad165246b454291ad23e62ecc5e951fb8892057429651f98ce603e47ba4bb383aa300c2a28b8d176545b68b6816ea3ef1f240ba4b8d85560adc5c691e716d547d63e387f89767300c5d9867301f2050437581730f9244ca8f9d1ad184147c603a91cca3df1f2438d51ed808e02d23e1c5430f8547ae11e8740a3d3050c28e51ada35a286c596c2bd165946b63bd81d70a8647043e1885910e247a45448a6114aa46b451986190e3e19cc53751ad873a46b41528a42a3d3075c8e08859220e1dec2a187c3057a2f5c5db91e916de027c0bb80f9180d47a61ce91ad05462e3a3cfc47708ea17343cf8442a3cf0e748d651e58f5a20528f1c81507e91e763ce87d8a3c3119414051dfa24201e28eed13b0ae1476e2de8680a39b075c27f80f3239a390a8ecc5870b2e1a028ebc0f302e146fe4268858a35b46b411d83d9036606dc8df51d583fe0b1c01651438476450a0a7c14f02a200b28e9c155033547460a99142a39f15d48e6d1a50279472e34d87728cbb19743b951c983ca45028e3c805238b217c2ba479f8f3e1f2a8e1c6530d0147062a1877b081146b611d87550eb20ddc0df91aca37f46b43b08376a37b1c748ddc871100146e630b846ca36f15d48d2813aa36b0a4414b8637049546ce11f8614a36342dc19351af8e0214ba166c6fb02ae0b341bc51ad84761d02450d1070f991f263e488a0a357017c103514fa29e10228cbc5d9040d46560aa852ca31b057c380852ca30f03cc0b95181a21205d28bad0fd081145b688387b6a2cb1ef4402515f8dd214728a7c71d227721c442c513587ea204c3e5512b8f42215a894c1e52201448602d805d039d44562dd85f2a22306c443350ed803a01e2875c5bb22f5439e3bd85430ae1437e07690d38cc60b52866c013003e0412864c3c9232d431e02390eca14315748694a3b803a43aa456c3df21cd0a560f8829491571a348c348a9a2fa4592453c3c9227522960f8915e8f4b0f7c3d248a389f6433244dcf6122e922662af916c912b1e04894487583e6431a2d7c5af10e9224e156918c911f157c8c04887806644d2441c3c9229d220615e8a3a90ff07c4895487d877644821fcc3df07f121861ef911090ab17fc88a482f837243222b9c04121bd08de0f68236888b0f8c22244098aba15ca201c3e108050c4e1f0840883fb0efc18941eb83d607f2220c3e308810c3e1df830e861b0efc186435f877a0d7a404c3bb21410f361dd83cc87eb0f7c1fa43f187be0fc2244c3e5091110161f08404880f0f84203440b87c2102a242c3e5090912361f2848c890f0f94243451b8abe146a23ac56308e91efe40487be900f202440347fb90121fea3f8c8090fe11f9640487e4836321840d847c790c21f1a3fec861105d1ef643087bc80231ff400847ad8ffa1eb23d3c7fd0f4d1e7642a879c8f5721543d5405990fe016243cc87f10f920b643f882c907b223c41e47e1911e1f82420c88f108121c644d8898909b226c42647f591361fd23efc89b0fbd1f4e45287d28f4322943d0484b914a212a415c8a510551fce45287f28fcf22943f3486b90f2220a429c87910a5212643c8848829b221c0a64851910e2142411c8871045211e44a88468fa3224c3e8479191261e42419c89310651d4e454875290d322b43a9486791561d4a432c8a70ea51f4e45187528ca32204328460190e218022c1c8670b051f4643285828f9f21ac2c147cb90d2160a0d8c7d103611efe3e981b08f471f3c0d847a18f9606c20a6c7bf029901663d1805880231e84008479d8f3a00423cbc79700211e463c880108f87075c2ae857310b2226c3e1814102e62264375871b10ae22943f982eb06c30ef41b0451d8abe147226cc56109b1136e2b084da88e7158c23944778ac611da21fc3e3087d110e1f18442887b0f8c21e448b87ca122a2b8c55d0ae115b62ae856c8adf15742b750a3897a428a8c7c1e3231d45fe1e2917e820f15940835149878645228aac1f122a945ae0f9916aa2970f148a5516387da458a886c5e32219447e0f0911ea227198c88950d987be436286bc1f521ad43e61de90f8a03b0f8480e50b58aaa42d2149c3c905250a661e48298848b07cc122424983e60922123c1f3048d149e2b2852688970fac2254323878e0c8a193c3c7064d0ca61e38328892f0fb424b4379878a0de21b9c3c506e50dc61e28370841307c4104420583e20812105c1f10415092e0f9824a859f07d416742d383ea0b4a24fc3ed093d12661f68498840707c410144ed8ace13b2275c56709d513a62b384e886430f1c1904325878e0c92342c3c50d090b5e0fa82d685a3) (ReplayFast.packedGroup 6 0x1a021a8c351175232e417f8d8a97530d4417482e719d90d465d4835119712e7e06d8b9e86a331a41e383c305b6084c65f83510d9e338a5d4c2e718d20f1c1e182f3042635ac1a886cf1b092e7e327848a972749cc4334b798e5e2dd62e086828ecb16e401f83f48ebb17ec30f43b38da219fa185c23519f20ecc1858cad05c63402185c2351a0a31ec18583b31a0233f467c83c707860b9469b925f1a3a1d743b282c306fa2e4a3b2cd051a020b9469b925f1a3a1d741e283c907862de45cf82a7149d1d7602384a3096a2ea2235c57b07ed0ece11a8cf91a0a0c2c67e8b751a2a036c3278c7b1a1e0f141e18d2b24b20ecc1d88cf5031a064c656875d08d634c23aec03d1a1e1d943ae86170b621cdc1fb881324cd34ae67c830b19fa31ec68783c50786348c6568d2b01660ed2695c03d18f64a4c86d88131a55348e0c6810096eb31ec5ba8c7b1a1e348c933929385d634da933c877078a0f0c86d9259076633d438287311a6216c42fd82570c3d436e43b83c50786093c13c82751a6233d42d885fb01660ed4382861e9a4700f463d83c50786204c1758d371a560ecc13c8d229a571cc4691c3f91a61343e6878d15078a0f0c6958d2303260ed43998d37098e32b485ac0e32149343e25184af1a3a497c69b430b98f60f141e1830b1a1e42d486d8d15096232b40c683b4a1b742d468783c5078634ac1da81931a4542d685a8cf89a1f33e468790b585b23402687ccf91a1e34546958d230e660b7c69b4d2b89862dd6656804716e9343e25784a91a6e1ccc6914ba99a2a348c07190da9707161c9444b75831a42ea185ccf918f62e0c6568c6906160f141e383c907860b64680818d076209d467a828516e92e0e16e8cf8846b4a4c94b823518f511ae235845d1a46343c04485ff0a22122c41b8442846b499c68283c5078e0f241e182cf240a0b440128cad0b2e19641268d3719ea4a6411a83b50766064c13c8d2b1a461c3c69842359a6e34546828cad09621d941e287710eba0f241e187051a560ec40c990b51a461cdc22e8d0f0a222ea45c1823516a134ae12782791a6217ec69588770c3d4a6669b8cad05fa340294bd293252e16d46825297a5260f141e392631a6d4a4e1068c689a57204c86c45af8bf616ba658c07f0a22110a634cd2b044a32c492a92931a56088c63452958c7e09ac30e4d2b996249546954ab585560afc55a4d2ba52634ac1188c40a52732c41e383c922894a4632b9146a51f195c2d1528d850209ec304824ca517432c09b4b7d857e0aac5be52898b2e19f2943c7310d0533c61e383c319e14a161e283c70792082e16882cf0b22007c1055283832609f2940c07d014549fe3098099049947162fd87d08fdf47143f7527d8a06303293dc79b103949e627c8c1aa4ef13ec2818a7294ef29dc50384f9150949d61e383c3069d49ce2b180bf036149c62e68402a4df02242ff8442a4db01fc053526b8f7a04da934c6570cf5499e1e283c701da198c16b5259878a0f2492c52658b4e43ba931c65905a1498603e80a6a4bf0f1c1e186d106a5497640983f4a4b7063c8525259811e091292bc5cd00a20c4a6abc64f01b612226a1c0e3020533c667883509a7f195c8b14cf18eba0f1c3b583c3069e1b72658ccb11a7e0f1c1e18cf105b60d3c6a14cb1878a0f1c16892050cb232c46ab82ff19e149561e383c900be080a91cc4fb2471494e1c8887ca4a30ef437587d2a49f07cc0f88292a49b124c276465d8cc21972925c6eb0e3947ae016919323d5492629a86e90ef6075c8e0839923e52e360f080b9171a15d2923c1110f0249160ee9221a44204da921c15f0e0214aa8fec77b23f949060a086eb06c148fe3bd8535081148f61d483d8a4770a5c8da87590d090e6e1cd838b167548e6088868d09b548de3f587f69d4f3f1c1118ea6a46b0d2c916522fa45e48b2919c5b907ed44ee89d871ea4631e3c880522f845e08847f9522da45a08c41118fb4a45b3a741128e648e9b216c42e888d10f21adc3a68642a1f7023c0f990faa45714f429d8c04a303075c0a18537230215c290bc33b242d48a619d810f0d1e07f2913c26b04ca3b8a912c26b04ca3b6277bcef704c63eda783cff304c63c1a8a7c4fb0a022fc2781c619229d3b7e76f826504c63c0a911c12109d946de0ee91b6a44346942ba521f8a6a2a7290ec6e9229d486e0ee813aa4331a343594b35821e044459a5217821e4852073c0eb01ce073a90ac78103ba140c8db4bb18dd61ba45d8521383b60e443be833f079948460a98376a41f0554223852ca33716d41fa919b0ce92ece08b8bb2a41b061406e520ba40a4062400c7f5100147461d391d0a4030ebc31491ff81660a028fac1532295450e32c8680a267054c8a1512b818607fc14b47c58f36122a0b7c041016903262ae84f9022244ac2ba40c782820ef40ea80c902de031c06687a38f461ee409940c98f8a1f043dc87a1019204ca5e6cbcd02b20b3a5e9c5c10cf92f3687b913305a12f0e308824a974705cc0d38132965303c40e9817294ab47d40b947e596521f945308bd7178619cc5d18bcd14aa0adc5a34bcd8aa62f4c3748bcca1af0b5486b86630a5544ce330852a97a714c4899920117a52e8e5e1877917461bac3398acb17122f4a5c6c47514ff20b442e4a5581660e8c8a047e58e0a19fc3f28a8914de))) (q (q (ReplayFast.packedGroup 6 0x40c18a80431aaa4a7c63641eb9c7207ac6e988fd0856303c58f8e35889a380258fcb1f08be38aa58fc3e70ace159428892ab1c2123f647e8e0103d611346e948fd98da07ac6e988fd1c56108c0ca8e1f181e04b4288929a91fb07ac05e47d58846387a0f5ce39254a07ac22dc03f1a5d07ae71c88fd03d5116628c814b1c02184c22c845b1ace38d411c8ca68c0f184c6b34287a2f21ada12dc61308b2116c6b38e35194e097c93041eb84b6339c71c92790c8e2c7c2da83f71022214c40588330faa205c0ca83470cda49f471585110a2a38043098d6703d6181c2a741eb832a140c9238567032a140c3c081dd186e156c244800d01ae04dc3da87bd0f42224435b868b0d1e0c4c6f591691aaa0a1c0f5527d9c7204040c88db505f634ba12dcce71c7249e43238b1f0b6a0fdc408886b102a1eb433a825b1c5649f471a87111b6a4ab60c88100a4fb1194715460782c6040212dc5650a2214f43878e011c6a184c22e86070896359c653807b04b6029a93cce390ace159493c4b1f9c72159c2b28b1f24f34ab47084c0f832a1d6c2b387690aca387c36d927d24f2303a93ec5670aca13ec93e52ad87da4aae8898d8724e64aaa58fce390b6a0fdc408886b101620cc0ca8647090a122c06a8b1f257a4aec33a86a509f64ab295ec1950eb61da419586dd257a13e495652bd8aca2fe295dc1950aca2fe495cc11103ba13e43bd91a70ae12c7e71c85b507ee202c41986470916035467380d901a2003c0ca84850222204443588150f5a30dc3ad855b0ed215945fc8bdd163e077427c91590d4a1b7433a832b0a8604dc08081030f6a02bc3d08ca70172028295bc81f07f14ac60309118a5570bac67352a790160fc2952c4c7095e4a6e9528ce6a3771c3c5ff5153844e34ba860c09d0376070c2b280ef02d2065c28884ad162d2c7e2b28bf90eb61da470f86db09ee2ff22d7c25f0b5d2b7e2b28b1f17fe14dc60248ad8b6222b2309c56501330264309844a959b038455fc65905a9096e12d8d2e956f1ccc2ac48fd85fe34ba454c7050ab1135e26b84d508e211bc88845b7803a02d20cac1951c3e16dc70088a9082e37aa2dbc44f0b6d22a656f88a91c222adc6e98abf194e16dc47e84651c6923f603f803907ca16c42fc83f51016204c85f8cf908860ffc23d847f11fa1f2a55bc45f0b6d22a68a9856724e6339c32b8e3909360bac6c34195a54e4a6c8608adf23761ba495386670aca16dc38285590a6230dc3b681cd0ace06ec0e1855b099e13446f5916908f62b5c566877b11522afc0ca837b0e36225c3e98635052e2ada55fc4670b6d22a63b484ef0eb622a43718adf23764a9c2b285b721821c142ac8191157e36d28ddc56515ce13c456a4abf8656199c3b181c308f62b5c8dd838715862afc1a690af06e94a9e277875b0ed24ac436d8ce711524a969398e10a18316dc9558ce7254e38d4227846708be38046538dd30bf200d42d8929d07ee205440787ad21c6430430d82b7254902f622f8dd2817702ec05e8790a56b21ac33a52ab95be15949398e1125562bb423d8adca5574ad42db48a995be159c2b2850d1c3e22a495552b58aae0402958ce3915be1d6c3b48e1f0db612fc955cadb09ee2b5a953c4650b6f16dc7158565254e14d429f8ad4a54f38ac2b28ae70a722b5a2dbce2b0aca16dc5768af30a662b722dbcd2f1c5616dc67382e71b0e221470884ad25564a9c1d792b0a55b456470f52a78b6e339c71582e71b0e221470884ad21a7159495348858ace159492f45b7820234bc2db8d872556063465383af1c5615941748e390e62221471a8271155a14cc5554885831a329c1d787311c6a09c455345b7a556063465383a70e0a38ac07082d521a6191432c8e111c7212ac69785b7006e4ab43528675110a204c1fb8dd32567012408152b183ee2a9a956ce2b1c7238442558adf0ace2b5c2868adb09ee387a955c1bb038636d495592ad0336011c69782e11b0e4abe0708102a55b0404955cdb519ce0be46974a95952a4aac573854315d94aae29b853d15e54a9e56a8ad70a6e2a4a570cce705e634ba56fd2a7255638ac2b3856515be14cc57052aba54e117c6e9929d19ce49cc70884a31c3e119c6538567085e28040668c6ca4bb00e492e52a98b7234ba953c56715a54a961358d0ea547159c2b285350a7e2fba950c5670aca2fdc2998c109d733ae407d48478a0e211c406529f842234ba94ec4c7096238e494dd2671c214a661d7873ca52f0fe48f28d0ea377078c3c486e90a6a0e4492991bb0e354a4e071849ea4b3496465352738ace159424c52678cae454a24cc0e30931497e1f69112a4b3089463f52238e6a487e0c88558a1b7159c352850c9927324c8b48c828e3f1dec38f4e4b963e362e29a8b169b0b1c040af83769ad7157429f866b112a2a5e8bc86b2952b2a5490f8a9694ef49dc53b4d378bb233d23fac7f506c134c669882e905d6391a698ce4b05fe398a414c5ff00fa096c22188290fb61eb411b82a3014534ae37a85269a2b16441044d0f80fe028a682c1550a5d33e603f8cf89a031734028840699f317e42204cf5862a0822676c6f70e71338e18a82d2997f025c04c837699731a8c91145219b8e364425086d11b950d462909162861700fc9194235861608d41a84cad8f421ffa63dc6d11d852ea62de86570d9a) (ReplayFast.packedGroup 6 0x7a46934037817601fc04e846d006e096c02684a90942372c6849267045214848ac404da4ce371c02685ab007207ac06b425b80fe499c288853b1b8e01342d580d98072035e05387ad23c500de04e846d017601fc93380370a22371c2d5803907ee20543d6804d014e058c0b6853d1b5a1cc456f40cb8c1218aa01bc0bb00fe499c01b8dc70b5600e41fb88150f5a032c053804d84c6346201bc09d08da02ec0dd81c30aca035c01b819b1b4a05b458b40378aca159c5f789b517ba170403f83e30e62342434180370b2219646b9812701b620ec008804d080244646df40d78aca2f745fc809d08da170430b80bb00fe199c0dd81c30ab616ac01c83f71016205440890bf10661eb44298cb1024e16042fe848b01ae03640658b170a9a02840cd87050ef602e40f0837b0e321a0c44f8659185a06c2065c56517f20274236816302da096c2a18adf0e62098c68140bba4ce37d46fe8dc30b5600e425483f7101620cc2158e050b8202ec5cf8d790cb21a0c398826d02da36aa05dcdfd24ce37d42548e05007216ac1fb880b07ca159c28a851308b22fc45ef89b908fe120405d80cb1bf2105c6ee85cd08021f443c8863300fa11d43fe860081972f7c2b38bf11866156c26984cf1bba11cc20d883114d6316c06587be88b3499c6fa8dfd0a2a17041f28c330ace156c29a853704da2fdc4e28be3090202ec68986830cfe19646bc82db1b2a1b446fc84d3099e15ac3df883108e509b604e81bb038618a4398819b1b56344c1368afc885702748dc40c9a4ce01ec3b1875b0ace15942308423084e104c2158df51bf237f470280c91bba12842678bf117de2d3c29a853725424a6458a442ba4ce101c22c842b094208c4631445998be10ee1158d18885701fc2b3855b0aca14445fc8bdd136a2fbc5348bfb03c202e43178785085630c46f78de308ee17e426984d1106220b465887bf0ea6209406c864d0f8910ae1f1855b099e135461a8e230aea169c2fc885710561f4c326879e880f08c4633425b8aca07ac5fc8b510a8618a45ff41eb8aca15042a28b630c5230720cad267013a06ec0e1856519c2334c0cb8cd70a2205240ca8b1709521284665842319b906566698ce124ce335c2888565013e29a42b2854114f50526288856502922d4457f854116c50526288814919d6169c2fc8cb1217e21cc8774149832a05b46638149195d06562b28b17164614fc3148b24829300dc13b8829196d049e2888b9e824b038416a40c984e2344a05ec2711a31028e01b880b102a42fc41987ad0452084c11580bd00fe029c0648db31b5a144405140bd9b560b8405e40a38cce2e7c05180bd9a9a36546bc8315215d028e5cf807f087e029c22180a30b02075405c848b01ae036405e80c982da319c8bb8d52817b156c61783050fbe1f32042c5670107140c8a7407b80f6374c3ea80831c5607ac03d8dd324ce384404284cf082637aa042c1eb24ce3844250807b1ba6159c2b28bef0a2238d2041c0bd00f707ac9338e110aca01ec94e84a919ce38ac0418db50e66487a041cd2f03d6499c708807b0946387c2b3850d0da20bb46ce407ba552116c03d40818eb606ec1ec834e80f707ac9338e110ace049428686d11b3a01ec06880d519ce040c021915318d901ee09283f71016096c20b8deb03d6159c9338e1107ca159403d8bdd136a2fbc05d84010f2202040428087085502062b2856717de06540ee8c3701921e145fd407b824a0fdc40584171bd607ac9338e110102020c0ca825b03ba07ac2b3850d0da2367427792671c2230dc2ad807b0a2211c42b7842f10ae31b409387a080f706540ee8833102e07ac9338e1107ca30dc2ad8e010c26359c0f680bb00f612242bf86450c9e0c4c6c381490c9a015428f41498ace14d429b8bf7162a474416a80e115c101ee1f2847f00f50206092819503d6159c28686d11b3a0204673812b085e31b2040c1eb24ce38442b38bdb032a044409283f71016096c20b8deb03ba13bc61b855b01de02040298051026a1ed43d080838a2a1164715408181de06542b38bdb0222267c09283f71016096c0ee81eb0a1a1b4427792671c220f9461b855b0f22052420381350f6a1e8404180810857181c7004407a2a6367214cc0570ba2101a12dc1eb0ace065428686d11b3a499c70883e503921da42b28bf917e22f7c4dc848108fe01ec6f59169064e0cbc5cb407b8aca10041ff87910fa201ec21d85f508963802092c3f703d6499c70881950ace387c0928bf1099e37ac12d8ce7025a106c636425b824a159c70f81eb24ce38445f884cf1022214c40a87ad0202058c12d87050a9e155c715425b83d604042b38deb22d235542b28bf924ce38443b681cd180a096c71585111c02184c6b38299050a2e1212dc163031e064412d8ca71b6a380403f8397014d049670f880b106607ac9338e11032a30dc3ad85670ab61da42b284f90a062f6c4d78bef17ea1b8c2b48bf70a6a38ac22c812519ce10ac47e8d870c9e1222092c1dd07ca035409280bb0f7e218c91f45698656065427c85670aca2fbc4d78bdb03ba20cc0f592671c220f9461b855b11fa122405d864f1b0e10ac673812501e22c5458f837b0e660eb47158bbb0a2a15a465683cc963f06ec0e18557033110ae0f590af01c210aa47ec1eb24ce384406880d501b6339c6c390af0857)) (q (ReplayFast.packedGroup 6 0x13465743e383da169c8e2426d816604020f7c33f026e45941e640a79c0a144470a4007800e11440268caf03de0134003807b0c2633dc2278d27014e113468440a78bf6097c03e85a707be00e41368d3b24e6346425487d70472202c40a880f06b620cc3d690e3159a029c30f8cfb0a7a2e7a180c53d0533150c5fc426d87be13042d790e50fad096e3388c0883df013469a41eb804a04120cac025002a040a003c07b044a001a026c22500f500de2b292228013038407e4007806e01340ca846500f600e493981ef000e117c6e3400788be169c01c80090006001c2b38dc303d617e431f826b21de21cc85f87d1088611fc23e8bf283df117c6eb4195806e06542328d34832b013401b807b032a49cc68c863f0c2e02742b385651a7609ac093828116aa2d7c23d8b64832b00dc026826b1a2601ec2d39273032a117c2fc807f07c601ec2d3856707ea371c0f586470c7e43bc43990bf0fa2110c4de847b139d06562fc807f0aca205440787ad21c6029c30f816311510526021915b0205049e0c88565156d044e304824a8193173c2e680a399e645a4686404f8cb22de2026c03719a6117c665803900f616ac1fa880f21c6119467585f9252900de04e807b0376070c01b804d19c2334c0cb804f19de338406480a319de338466584c1013a06ec0e181970aca2c5c0a4809f14d1028e2b38565014503262b385650a22028e66b83ed2226028665e82e9195d013e677807b0eb61da42118cdd0db61a9c25b80a3180614dc58e404d806e013402780a10226108c939875b0ed2159436d80c9024e14442508bfc824f1d8c3ad85651c2e12dc5fe8c030a6a302c2308736819315947138e0909560322089c04d006e013c050927321b6159c2b281131c4e385c250825a822701ec3b1875b0aca1a9c70484ab0a22118439b91bb1c45028603d8e070226028435391591bf1044e3ad876908461b6a050ce0724e637d42558567014214346fc40a1a4e637d42b384131bba133c5fa404f809a00dc03d804f24e606541ef85ab007202840898df51c0e12a432383f71016049c3e881e91a25049e2b385cf0b9a35348b48ddc822701ec2d59273022600e42548cb1103e0fda050c04f00f649cc0508113822610bc62f4113a4e610ea050c07b0142044c62d822b1a25044e217804e814300dc027807b014234ec115842f18ed02862c0804d009e0654254803900f616ac1fb880b10661444245848501a201fc09385ff0bf2204443588150f5a17d4050842f03de19d4389822b189631446248c7102260d8c13b8015049507be2d583f71022214c35484ef03de19b42a341ef8aca491c2f58ae8822703f40b18263014d0286027842f006e013402781950952160401c807b0b560fdc40588330a221214245811300fe049c408886b102a1eb4277875b0ed215940f786750e261c2c05086dd06562b545fc830103ba49ac3f140a18aca306c5758543068646dc03a80a083df01ec35486a5024e33ec67f8c45043e0d5418a8cf283d7159c2e785cd1a9245a46df419580f60894684404f809a00dc03d875b0ed21b6c0278dc31bb2372c35384b7014614449398dc6814715945fe404f8ed200dc3ad86db009a01ec051804f0d4e06540f5821f18c507ae0218d2105d24abc6bf41958ace35448b4840081af098c690404f832a013a051c07b0146173c2e680d6814701ec71380390b5607ac1fb880b217e381c051881707be1da43ad86db0ace1594027826d07ca0fb488983fd1b1a07bc3e882991ab210068bb84348533159480e829909ee13ec21c8ae687cb01ec06b8df10836087c63b426d9c4e159c2b28e1704b714445fc84f717dd07ae26084b51c4d065601c85ab0aca15fc2e785cd01ae13041fb8bfd1806204429a92b481af159c6ac91691be1013e0278e071c4e12d493985651c2e03262888bfc8177159c2b292928147159c2b285810c8a32c49498e16809f00e42d587630eb6159426083f710162044435804f17fa300c29a85370cea302c58e86450c92191c39d83a7024a35ea027c4c10b560f7c2b3856507da444c071849f0c8a165c2c486750e0a1c3c389804f03d20ba43e88d891af235bc2ff8d5b04ee18aa027c5ab07be344c69a8cfb1a0607bc3e885ff0c5609dc67b404d806e013401c80311b9e109c633404d9c6249cc706864700f6028c2d48dfd00fe0f8c04e875b0ace1da42b2804d08da38bc2fc84230db6386c25286a717ea2ff44e08481099e1f3c0278010809b01342308dce809b01349398e0d0c8e028c2d48dfd00fe0f8c2b284af07ee202c40a87ad0fa217fc05d8d651a4e03241318b5081931594127862904ee029c5ff83991b6502ee9398e0d07c6159c06b843917b5028e2b385cf0b9a354c8b48de6806f01ec93380c9006e38346e780a30946386c2178406809f013c6f340a3813a01ec0ca80c9017600dc6e7846d007216ac9338e0d00fe06ec0e1856507ee202c85f883303d6110c5cf85ff1b06359456683631a4e066c6d980a3072a2c5a0f5c04d0b8201ec2d592671c1a0f8c2b380d713662f6c4d8843903d6036c2418d830fa219642e486830c42168a0f5c83324ce38343ad87690f221224027864f1bce360c0288057215e450c6338d53085e0c5437140d789021e440278de7099e014470d842f18cd013e2b391691aa6106c0278c66809b) (ReplayFast.packedGroup 6 0x48aa44ac53b1131097e2ae889480fb097c03e49d38d3649324e7c38b248127161d291329383154c907488783ae47021efc3df110d21560f6885490131e24404447188e235524dec29b117926e62d58860936b48b4110822f1ce101f603e85fb046d26c62da83f6848b023c13a805b00be28ec8da8244935f167c2ce90b9005a103c275499f8d46480a481c5d30baa1dca480c1e5247923f627e8d6a91531a3c188483184763612416c08f01161d02414c40914fe11da3f1c2f305ee39d23ebc6f90fad1f7e0de81b5032d1f5e0aa848f0aa614aa3eac60b08951f3603281ce8f8b01bc116922c8f671ecc79b82e11e351ece17c82e31f411eb626084c71ee51e7e3cf903905fe3ce23cfc2e905ce3dda3c8c65d05a91d4e0ed81368e1714dc2b846ab9202240c2d1447f89ee11fa326c9d309f22792325ca9b01ee2c72319c4ff0a823daa300c60101f203c45614601952203dc58645f595ca2bc457284f518290c1616183048ad7023c12545698f161b6a2adc141070a1e040eb85370ae2216c42b8859111a1fcc88386b921f20bac0b9450980ea28a226ac1e507ad1346278888f237e15ba240c1d702e511fe3c0921888fb0bfc1758cfa80a713540299267090211f464f8e0908be179c0038e1b218211346fc447d80a6499c284847d08be383223ec5090902014c2f3847d01de001c22f8ca288fb11fc02984cf08be179c1f284d100a614241f7855b08fa349a2adc56718ce04b4569450988fe120402985e70ab6128426785310ace06ec0e18569162a065c07780070a1214442268c968ad3128426785670a1214dc5f8455b8a62120402992670376070c2f38c9b000e03bc2688197084e317c09690d28a13159c2b284cf09422fba240c46300a7179c02983e509aa11fc23883fd080110e60c6808f04ea47b202ac0430205014e02984d500aa02166bf82e71a410156238848100be10e426884d50b5600f41fb880b10de159432c8d2103d20bcc17c8d9b1b5e0c5467a820305a60b442c78283004a0d8c22581f71ac621546fc4053810a10e4268847f0b5600f41fb8811109220543d9880b1066205c064855b0ad614c493385f506261424283800d00aa014c35580fb03ae102442b8569090e050c3d08225185117d693386008ad70214268847f0ace15ac31985f515a518ce2b385650cae127a2b5c0850872134423f85ab007a0fdc40790e3102a1ecc2b380d101f6058c2b5888515a6434c2678e0c8ad715ac6c182e71a4d15ae28f81630b56159454a87050e6208942b58d3508a618fc68985f90c35021693384d5010a0894690408588fe17d421c84d10b5600f41fb880d0f2a16ac0648567010a17b4303c2bd14cd180623f85f5899e15a2240c4d508fe0ff4240443989aa11fc1fe85e7086a10e423e8d08887313546e5847f0bce0f9421c92731b8e133c6eb8dcb0ace18fc6098ae309fe2fca2e7c6590cf916be7258b188aff0bbc681456b98fe05a46934569844a346226ac42b09a915363c091808a3f147c67d82f91add147e17382e31a051356117822519fd120e0c7810088e3179c2388d510a3e001c1f28c8319e6011c26a8d5905d20bec6a084831a8d13560e487690856351419382db09a9147e2388d510a3e356467982f30856351228fc2ff19e5145e00083f688e315346a4851f1a9a11fc2b3856508e2320c2338d53096a145c6a784cf0a222fba28bc5670aca179c1f6911324e6499c6a0851707c911c62a68d490b5611fc2f3851f1a9a30ac06485670ab61594003803507ea13444058817106611c46a783ed2226499c6a0851785d63562238c0d5099e2fc45f78bdb0626122428c851708e211bc02a864b14ce2fcc0f08785222115362a68463190515360dd81c30bce027400380ef09a2117c6a98197084e05a4623812d1525147e22785e708a6320c0038d530c2634f4268844d1a9216ac01e83f708a6205464187ad02d20954930447d8ee2073417f82f905e60b9c28f8d591b7636846c6805f062a33d42c8847c8a3f0b9c17982f9084e35246d28d911ae619643b681cd00be0c5410182d106c61d02268c4d10a9a147c93382f905e615a46e38d91094e10ac6e54569a4ce12f426184b11c1238346d68c7b1b2d147e2a684d10a3e0bfc6ec451f8a9a134407785670aca131c8b883ed2226147a2a6c4d10a9a34242638d3a8a9b15342a7d2671a31153626884b11a11134622f842309a1148669d851f85ce3632268c4d124ce144c71884bf1c35144e26284b91c4d134626884d3897212b470444d19c1a129c70d44818bce10d2051c567014511fe240823108fd120e0c680088903106c1128d0c88fb0b441b1829488e706348f640c98bce17242e785cd0a2611fc9588483000e0f9423980c908fa12041708d231b5111f62e485cf0b9a144c23f92b109061344269847c89a34ac426844838b9e1734289847f0b92352c06482e705e61204241847c8a2b007c16944818ace1202289c22b019113568578d4089a717342e785e7000e0f9423980c905b60bb46bb90f51b5113466a5848380be33d2240cd7722d2350223fc56718ae45a4623447d8ace364c8b48d4488e7159c649445b842608ac6234459808e040a064c567019110ee2e092868873001c234925888571b448ac4407880e0b6c1768d6e880f363c1708d6c81231594048844a87cb)))) (q (q (ReplayFast.packedGroup 6 0x484c07b88030fc20c1a383c0730d5b2c7c5a241ed87f6171a039c07317ba1d6488081b503da1d9c61a85f114661c1c21684190f2613ac15e927683db1d643b38c4917ba44040da81ed085e106c37184eb0d5a18fc7f38689068e1ea655684f715511ab67f98fe90d5a1a22383cc35068e28ca0f6cbdd0eb244040f28c49186a48bc31f8e710256040478f407386e62f740f6843100e519a61b1856a8bef0af451745098a0613ec5ae407383da14242f88a330efe16fc2de85e7065616943168c3506aa10b420c899f057a22ec45f8a2b144e158427d868d1a3639b47f58fcd1fae1adc03986710cd20ffc44483f70fa6202c2fb87d08a1339cc2de8ff70be228cc61a86710a111a265588b6b09f22d820f6c1ed084e10bc344863f1fa23f9c0a48f1f097a1a2e15e8a288d133fcc3b0876d0eb21a244528c0a8d130d3438841ed83da0f82320c17f01690f862c385850c750e6e15282bd143d07b61e783cb03da0e6c31f8e71042e3e1a1cdc39b1fe507b6141862d104e31b431f8e711f2a17ec0f6863f186a0f847f3812d1e3e2d2477180cd00621ea21f0c63f1a5234b4320832b06f61694277841708463f642e38fd118ae0f8433386d11d861f9443d8fed0d721c1c44488610fa6204c344868b0f9531b67398c5f84623fca5a4c0471691316e18c820898af1c147f98fd1006622b25c2c1e3170931267db863f1f691ea603e87a92501311e4058817062530de1b48095236930d615e89f698671dbc3b682d305a20d9407281ce9863023c1484c2f81ee04da616c57501ee469a519c2bd146530563ac82b9168a44045b481e50f022abc5808503181f03c45754bfd86962aba5c4d18f21fa20225c2c789238e20225b9c67116a91f963f28b729693063407e8b39804a02d2598c0f7145121de43b82ab0552289243bcb31057e287a388c2bd0bd628ca1cdc2311d010dce1b9839b0eb21c442de8fc504d221dc59c8b4523322c045aa810101f23c7a59cc5bd1f8a1d843ac839116e21cf41c7855716012c3607b8afc90ef1c4458685bd1f8a09a42e28fd10ec21d6443d88770e792c5e15e8a0890ef119c7718039089e21dc7ee4b0d8b7a3f1438a8fed0e0a09a43ac876717ba0f648cc81b3036a119c7718b0d1ce2106c2178fe709d60af44fb8a2f09f228aa586cfc50ec20334586821706ee209c7c347118ec21d6439c8711162d02a634786b6814b02a400180a48e2309a43ac8b8504d21d843ac887b0e2a1c447f88ff516720f648cc81b308ce10c47738e75019a2c3410b8377104e3e2a59cc26917b92c5e3b087590e723f147e48b17163a095c7c88587011e09241458f7d0eb22ce48cc816f168f085c7334b3985622ce41568bd896731c3c2338fc2962f2c5c43d8b70962f2c5c5578a3100ea10c47334b1f857228c258bc5bf1f760af43878fc30ce6119c2278edb1f7e00e494b4affa2f215d243dc2bd14690e6e1b98fc710f60e6c7db82f11fed21ee2de8ff28b87223443d439b8ec21d6439c8fc707360ac45c4439b8ec21d6439c83731f8e3fdc5c282bb0b863f4c7f98fc707363e2415e821713ee28bc73984331fd217c42818a3290f3217443c864287371d843ac882707360f640d98377162d0e6e4138f970b0e16943b08b49054a303c59880330be22d1c33583f7101621bc1cd8fdf15fe361465f844a95ff2bfc5fe8b3886e70dcc6168b1f04d208bc7d54b1f8c7e1d641ea8b45185e3eac10c8f7b104e305458f4c2f867e2aba616c373045e3eda615c28b0c7530563b0875906ee48440d98b0107b20e3c5a24b1f96760e141be8b1f16012ff61ae8fa697b704448db4b89872e0e541c68b2f23322f621cdc283051621547cb437386e60e6c58ecb1d04d2099c7724b1d9db609ac7e348278b0e161458e439b8b0e0e6c13482531f2e023c124828b18150e6e7e382571f22023c124828b17c50dce3b0875917b60dcc1cd82191daa3e2441387050e721cf42e2844f1efe3e0401c88778bf222b2413c63f0b4a2dc438887151f163e142e2844f1efe3e042fc926524ba21da1cdcbe306e70cac3b08759104e0e6c39c873d0cf2155c11883730c7e2cf65aa8b6f16022da43c08b8886e7161c2c28e7300be46ac67a828b06e63e9c7cb835d167617ac59e439b8b12161c2c287590462303c31f8bfd0735303e2c385850eb239cc02f91ab19ea0a2c1b98fa71f2e0e6c58b835d05762ce2413cbdb0b0a3f1c76d82311cce46ac141828b1f2217ec03e882724c92f6e3b0875908ce1cf45ed8be3181618fc5b882190e2a3e12605c2191f112f8e10c8f7c97b71d843ac84670e7a16242c3858517b62f8c5fec3730a2b0c5428a8cf497c70e6c58b8bdd857a0aec5124bdb8462399c5ddc04122cd2e268e68aae970b2dc41cd839107322d143428b0087372dc459d839b07062c7e8cc8b44963b0a2c103801d04910dce3b0837306ea0a2c04a8248962f46641cd82bd161b2824511838b14690e6e580839b16e12bfe2c48585062a33d400f82d695e3493c8f54aeb83ba473a570c1f523a926be34d89ae89a314cc2684ac380720fd247ec77711f92ade29a921c9537489c7834a958ef62e22548c54523f122ae27b88aa8f870e1c3e148a5a4aa22924dec2a3137929fe25d89b08e17075c38545f5a2fa17d2533c5ab234128ee01c83f693cb4a8c95048998a6e) (q (ReplayFast.packedGroup 6 0x1de415e875903ca44043428223041a08941108589186a2dcc519866d166204f42808a28827b1ae444887bd027304f40d1813896e7288c1a68a2105a228a4161867301ee3a3c7fd91771e752cf607c918482ef07542a1888702ee216c42c80cd0f72441c5d147e5834e05ca1e5ce5d08623dda186c6ad00e61d6418683d517fa2d241108223245a39342de82ff1d410c36039839b0d5a2cf45a48225041a088c18685bd079607dc3f28b0118b62dcc55747e5879e16140bf87e518b639fa1e5c5bd044608945a482b1057a0f2c58b8c5b186a2dce0788e58879716f42c483ad073e0f2c33f47e58ec21db43ac8767186e43221e5ca23069a28841688c5b05863a32186c223041a08941cd8b3d0d5a2d245ee81f707962c041868b6f16e6316c55780f11cb90c3651881d506560d3459b8c5b155e043c07881331cba1ed417487e706190f2e1e78b4906f60f2c2c483ad02fe31c43f28b73196d31c60bf839f079e0d341688c5b1a6232c25eec223041a089459e839b0d5a162415882bd197a2c5c5ee832b18e12f761e78b4917ba316c61a80f11cba39647248d3106ca1c1a65ec39b0d5a0f3c1d6839f02fe21ec5ee8a330cda32de62d8cb19d8e1c1c7414bdd94462d241a68a2105a2316c1618d311d1d05de2a18887221205da59ec32b07361ab43ac919917ba0d341118c7103ee2cf2656c5030f022baa638cb1705620af461a8a33145e03c43bf850315d52f763ac83d9036e06cc2c485850ec22f740098015002e0824169837523692c5e1588b1687370a6c1cd8a3105462cca5eec76f0eb20f648cc81b70da602d4148801d05291ab64498bdd0d591f0e3bd87c2973b45a48878290893f00041fa437393f60adc57a4215856a0adc52c410b84ae3e3a039c10b00e60dcc1228b9d104e08546384373893e042c03983730eb22ff44494ca79f360bac7884bfd808244048768572949708bc10a8f86893f042c039849f17f927ee5258347066227ea525ca4b065e281a5fece45045a2e769128fb6893f042c039849f194d2bd657a834706622af257acb9d065e2bd224fc759220207940da81b30b121d843b3879d0b7e119c2298419085a14b42758bfd011e1b4c8f68017093e3c6458fc2b1163d2ff62f88bfd1861329e44980729733019c10449b5845a085472f4245936a2e62085c10b08620912651cf0d1f1a0bac7cc4641811a190264bc56b073e1b4a641cc831fa5324e0a8815b076d320e1358edc98db077455b42458216106c1b98073085e09146364c719f1209ac76a4c6d85360d544cf8c5b1dbe2ff615882af14ea281427d8a88848b0a6c44983cf0b0e1dbc3b0876d0eb21d9c1a688a5029209140438edf224201e400a8c6d073e48ec12581c517fa13ac1578a7514da13d45024c6d95360ac4157821914da286407c8f0a85370ac414d4c5b8082459c12242ad85620ab262bc15f06f101ae03582069893397c10c8e70986f019c62d410b80e60abc158810b15051c1e3b0876d0eb21d9c86290c882170dcc0398707055e0ac408585f1151230dc23a8c339cda085c7c1470786e601cc619810b0562224c54183fb086a1c1c5448c3708ea16da61bc82708ea30c2383c34d216628143838a6c98670abc0394c319fd2095c7c94c15948627e42818a3e98173f9c31f8fe8821710b421185c70da20ac4195837b055e2a24541810b14092ff654d863f17333e5c12a8ee496c303046184b1f855e29b250fc2571cc126d613582571dad1ff66988e748f2f04440878b9888eb13f4536414d829a096e12d8aef09fa2b6212dc5030a0230020a6cc2115ea13fc603410b8f0213bc0ee857510b61f840858a6c81eb19b412d40d38d1e23f2043c1bf186e0a42038c66d0eee02e42b181d90d66224444487bd0ffa06c492887d3026e04ec23a80d3010e1ba407880f500e205343cb494382be05541db429b855e0a6c520493f86ca0b5245fcb2718022a4461148bb83ba140c347810f0f0222ea156c2ad05362e0245dc57510b61ee43f5888d115204dc17586b291471e14436c1dd18591f2e7ae87ad1eed042e07b8671060d01ce039810b0f9601bc518886d16de2ff460a486d8eb21d9c2f8842f0dc51f2e5188aaf00ea39944da8bfd0be22dba3cec7c5136904363bb866d0d65042e086843106e601cc085810c87c713f45aa41ed96aa13f45b4410b94620a8c0f68b6f155e042c21785b70a022d52122c76f0eda010403c82452345042e3168b6f169a28c4557806f065624fc4a1882700be01e4022842f16d2140c7e6810b1f2507b62f881ed0ec21d643b6834d114a0f8a383c4ff0b6f3f9c10c8f8287c72abc5aa814901ee3c7c1abc2191e1507b6037832b168a07b42f385f116de1e0c2108433155e0d5c0ed88a3133e2d7a0f6c1ed06b1043603983730e0e04342f88b6f155e16f4518807507c50b163c081dd0a0615d2086c32b058a043455745a5802616da086c5870b0a18ec5a6828316de24fc4a1862d146201d473882191cbe209c73083e30b8a39a45b4810b8f02140c90a8b8d15d6042c0868855011200f43ce43e396e639d2162c3cf0b0a0d3459b8aaf058a2ccc10281fb1f0e08c472f42c5966e1a944a185890b4a28c403a8e731ce2086472f882721660a3c7308e6b1866173473185ed058a0f8c43641ed86f62d141958aaf03da199c33c8b7116aa) (ReplayFast.packedGroup 6 0x28cc3c0834b035a28c48f88b00835b0d2c0ee8d6b10b622343dc8781224a13fc3b087590c5a0af43888b17144e1ae435b80f30a82199c3a881370e7206b423b43fd98b617dc34584ff00e61d643b3882707fa1b6c371832b069a1a0c32b8797166a20a45188b7100ea361a414c4ff11451e5e27f84e52166360c20d8d9287fb316c27f81dd14661e046b5885b111a0ff41a5879716be2dc4335921887fb07745198d6b10b622343c084ff0c5a0d2c0548797166e28c45a68b71133e02e429f83fd1051209e62d85f70d1613fc413850b10f228c45af8b7100ea04441a18d8690f313fc31b863900e61d643b3887b057a14fc4608a2b117a168c08888770da219641ea910106f606d40f2834301ee0c9457d48778f0a13fc0ee87590ece1b741958c2c904f316c2fb868b09fe07743ac8a330f0235ac42d888d06961e5c5188b7100ea23f48e6837b23322c023cbc87b0e22209a397cc5b0bee1a2c27f863700e618ac89286170eb218b43b3879710ee1b6c371872f06560404099863310f22c0262dcc35155d21de51985f70c6e01cc31591250c2e18b462d479789de17dc31b80730c561d643458de30a1a21dc23287969bc717dc31b80730c56449430b862d0a1628cc62dc78118b62abc5188b0100ea0d2c8e645f78bee2da243bc7310da20f523cbc68b0c6e01cc31591250c2e1d843ac862d0ece1cec6a986dd06f60e841958879155e1e5c43b4879986a2c5c3c2887904624732519ca3316dd316e62d8c348d171a2c5aa4ddd867a494a6ebc0c5039d370e33687811b85374e2a8852c9b9f03e42654dc38ada1d2642d8859111a21c43598749227d33ae2758ceb09c936d604982489b2b0cac36e4afb83ba35942b781a7021e21646da8afa986336546184dbf83ba043c6b24db5a20e12026d9c71b0f931f240b94d9da3ba492a6a4c66d1a91365612882652025364e73682251d793626112820d1cfd361e3bd91b69b0708c410b82231f0d2a561288e86848b3bbc12248fd83ba23f43358749152915562aa91949aef4a2c3594d6b8a06359e3c085749acb469c2b74d5b82420ca26acc0f10732221c2a1885b10b21ee48838135034e1202415c2231e3d11de0ee855d06f60e84511814109021f04883882b0f42216423b810f022215bc1fe8a21145613bc4cf4b0da3ba1c7a53ec7810cda2c32039c07314fa2abc6aac2af140930d61588c34997f045c26d4b0d8a86221c1cc913a94fb0ac40398c3491770abc545487794622d345808b551676158c07980c68c8703c407b8b1a826703c458640a9821e1ee4446813b046202a2039ca7d18da29f409980730b7617043ac876710ee190c36e86db0a160cac277879703ba0abc53680f724421dec65f46438d5a04cc53e875906aa190c880487783ba16ec2e087590ece2cdc087832f11762dbc36d84ef16aa03dc910877b10ed35068c1840894fb04cc03985bb0b82185c3ac862d0ece350436e86db065613bc15882bd144228bc087878510f208c48db413380e617042dd86ad1aa604cc6a086438d5a07940d980730ec2185c22884650c4a14b432182af14320e5453e464396e22c041cc86429a8335040394d538eb21d9c6a7c34d0db935367cc82551dcd352e58082af143131b654182af16d104ce3ac86ad07b20dec03986170ec2114423286250266352c32182af14fb2a0c5458c6d14f9352e03986ad07b6350630b862d168a316e15882bd0bd628bc2818878968b0ac451947fd8462088c3fe489182822d123cfc79f0ffb316c6a08ff48f7b05943fe47b78cda1ddc3db87bd10e222446a4c7190e921aca6a2c2af151132c66588ed904a23bb2658c26304aa3e3a5b2c1411961190e5b48b6518da2dc22e1c6430b861ae26a0c2eb05fe3e9269ec67122e534be73882e91d1934a6078864a9a371dec29f857090f3077443c4ceb82361272673cfd104463ac2670c10f115132fe3128a8a997b0e345c24cb78f1245d440447ef8f021fba658c0f116891fbe0ee87ee995b1e142ba4c718f0a15b262dc79f1e3d2d160e9916d026d2cce79782511e4521de3128b708fdf48a428187ee855b0ab443b8b4505422cca043c087039d2f7627c8bf297471a3c19d86b690f31e1443c857496af13fc2818b5696e703a40e7440b8ba2102a598c15f02ae12724a1c5030f0204ec86586b2927f048419348278cd61ae23ddc2c3144514262848688861b3db4173902e82ef03a449f41659a6239741738e8e827b2e8c72c4133928614b2039c073061a083409982651dde098c4138eea82672cc4111820d044a088435685890eb21d9c5188b4d0ac602e409e83d522020dec5b481b503ca2abc58080f102ee04cc5b88b3707420c940928f450862393209ecb3104460834110813d16021ab45188b4d16d202e42b18aaf01e204cc59b834d195a2dba099c1d5077e043c09987b50f761ee43f387a10f5e216c0fe80cf0e8a0594204413d8446089411086ad0eb24664342912516e22abc59d837b146207645b98b6f0cda1ddc5aa850101ee04f25b9c34d166e2d5408782c30ce603dc90381329663088c1108b31056230d458b82bd145e1e148e68a2896630ac415e8223041a089435685890eb21a1489281e522022cc42de8b73069a19fa5d1c2e71d192dce51187610eda1d6451082d105863fe44528e8c96630ac4356912510f6))) (q (q (ReplayFast.packedGroup 6 0x38be108822b2001378e74c8fb104223ff2694cf1b02563ec25fac6631a512b6e122813286730cec6f1433386720cca560cf63095e3d6a240c1430a6e120219ccac106920ce2319c0f30c652b4e5fa84f915b5020e041917d15a62b5a715c3e907ce10d238ec6eb02821c723e4c76102ae1dbc1bc471d8f921c72199c3331221387e2e085ce9c37176c31d47e18fc20c12708cea1019a3be257fc66d0f0213dc57f847e9c1b0e4c53147e98fd222a23fdc3bd0d1e0cc416188690fe21fec6fec8a91bcf069c1b04db584fe0d8c1404bb58cd613f429f91fc80e30d1c27d868d022201c25d0c39117412c5e2a2918687270e4c508838b14991fd61a38b168fd31fd43f44b11870a0e1c5884b7d87322ed2507c4fb24310e4e1c18393141d0a9e5be8bc1054e2e1a6cec0f1133935960f1857495cb0eac5724ba1870e2e82572c629224d15be0ee856f15ca3592694c0ed0939102e02b840a96ff0eac8934af995f234a415f8b7e95f32be45414d6b947a29641548a6c9a532f441538b8a956b34a455a89fd055227e25bfc2ab16fd34a65648a05054e2ae257cca3f05522972560c339066a23ca52acaf90f862b024cec2c314a90cce4ce833312f52dce2a18d9c8edf1dbc3b680e516e5302e7b98fed05ce40d2587c65905a52c265848ba1070a2c3a325cd290c952a5e6058a9705ce35aa186c30d1fcd35ae817863f206134a669480f915b51c46475871091f342a44ce834711f12c2e1be838f07222c2a6aac1f304fd352e89b85db08692c261c7837d16110236046808b039d021e3b7876d05160a340434ae98ede1db45748db521d135160748365059d2a5654a8e7295a713dc5694cb18242228c1944c35837e0de23f2c0f30a8a1dec27f87e497fb379c3da40d381a60e6a3a4c66d0f021d225c6c537028642825a6cf0d04ae3c8258bc5031b292ba6306824695cb21640d3910702e1289e2808347144d2b46346811125161ada43ac26504c63b4a069c87501a631b255ec2651ef125a62808a26917719b42e1482f851620ba316d2251ded0c1e13282511e59096e3a881a701e64612069c13310ea351443a830701a604cc3b087590c5a1e0445d8969140a2af456882b30d1e2b2488083d5036607941bd8a99013e096c6f78b8d0a9a216c21b8ae9108214bc23c848f197e2b8a4b4c133112622ec3c08875060e04cc3ac910103ca0abc5248a190676043c3a88a6c917721d418381331aaa04cc449813300e61d6488083d5105e174c145834719622ff491a4875856204ca183c32b026621d46aa8133065621d458f8b450a061e04356830701ee1c7c8928d4b072a15043f24875826630d458f8b4503ba35ac42c91070a061ab4183871f224a2c5c1ca854116990ce647c833b12d1034e43a80730ba604cc3ac87670d5a44040da80d31bfa32b419388bb227245a428683e722c210d2069c133168a0ce4069487580e60d5445d850d0c6e18e409986ad163e2d1457286810ce23fac130826504a2419c84e90150c560e8443a40d3826601cc58f8b4501a630d4485890d2271034e3c086ad03ba043c06987510e3e4494700cb171a952d165a28d449bfb37f489c82b112f137f6158897691771d9c09088bb19720fa489c81f11bf307d419448bb8c6e18e43b383ed114644e40f883288e3f0ac445d430783ba1dec27f853f0ae22164438885b0fc20e5c07b86730e3e09941834def83c215d26f5c2231cf9379e0a187a09bc7043c3478d769b670fb41f48cb9127104761928323023a081a6cac77b01e2150c3f248fd91fa2d52063c385018d2d5e0d983d890f715146d946b98d722ac45ab8b6a8d731ae443d8b5296bf1ddc0eb8b5e9b2705041c2912c9b0f46942b84d598c0618aa656c1f103ea0c8a0d6d17903592d7e1cc8b5e98b7105c86a47e583a615c442d88590f72441c3f2813696bf150c33687498e9215c25a6c1dd01e205cc0d38d648ba7174c2f94a55939e0e2c0a08a54826704cc1cd4b358b22165c31d4afb8eee19ac3594a979ede18fc7b64a2781ee19c46bb48eb87da0fa427248a383ea0fb433185a290f71ae45ab8aa690f319c454b487791d623b42d147fd8ffa1ef2099c1330d5920a617e8fea904f07742818d6b0152216a3cbc2eb1f411d4627f81dd01e6469c7214745a01a413a397cf27041a3c7a35ac2231fcd16de35a85b68e2342e427546b5844a1ad235cc50109fa2ab235ac20d200d17de32b868087fb449408041ad8d721d1435a413586c60b3a099cc5b0bee07741fe863900e61d643b3868b035a13fc2f98133146201d4216813522021b7c0f28677160235645b8413589fe0774195834d166e03dc0878d651b0e15045b89125160104ce62d868b09fe1d643b382bd026a1c4488086df036a079433b86570cb213a458b8133020221ec79b8a2b0a824ae416d8f1a8e230cac1a68829021e288209ac1dd09fe32b442d87b9057a1e1436c850b220228ac0f28111162e03cc09a822d24410ff631b863900e60ff415e8941128a44e21fec8c1117a168a0d6c5f718b61a2c27f83fd224a06b4099810108ef3db41128f1a835b0ff48928c5b0bee1a2c27f81dd0e5e18dc31c80730eb21d9c0d6850b08ee25044a28b5f1602168c08880f30a8219dc6ca8d6488ef18dc31c8073057a230451588bd0b46044433b8876835b449434585f718b6) (ReplayFast.packedGroup 6 0x168a5ebc3a922790c0e3c7830294c32f5c15e82bb14c12f5e54482b917ad2f0653682b917812e961cc8ba498cf1a5c3518354978f1e346764bb7a08a12948244bb39ebe12dc7ad4b818e0a19fa586cb0d043208947c44b0d9fe608348044b058d2e13a2563c0731ab1091e3048246957b3c7c1718fa494c7298c7bf82191fa1298e112820d2009220610c8ee2854322041508a6294bf06dc14b42a185460a8452f4a6394820ae45c0447588ea2a0a249c3e9081a046c27484930b45265e49e8f7b04323ed249ec2251ce102ae05581ea924b0a04047827c848f044c1238093052d08be11782211fcd22a60f08d6691131a8c6ad487d90fa0b9c55e487d84ca40ea0d4c1a91fa920ee1c382c3176e48dc5d94147828e45a23fdcf6d10391fde104914500c61d023f9c2e905f60bfc79947f18fe20b9c17c902a8fe33d541708f3a8fdb13cc35b417582820e2c0ba47eb8b0e165c341428585760af4531407d850a01f21e2cb0b16222c120e5c6570d0506e61e283c70fd638940dc92631af906e668e81c7039606e40e082db24ea36623f5cd1d078a0f1c17f82e919b248146be47dd80a6194a3edc56723951f3e06e81028f630efc08787be8f331e6415c82bb15051e665df8bc709ea2b1a371c21b043e1ada358c4670501194637b91268b970eac79a45838ffe445226accaf08fa34ea1b0c5850b221a0a1afc2b115b10c464ff82bd15b10c3e1c38010860b1e3c26a4303869a1a6437142339c7208ca08ec58f0b2e0b5408e423797ea32e20efc47b247106a677c902d05ce3d7a052d1e5014906862c785870be5051e86a90b2828b267c035893e827f1a6419240fb83b6077c501404d9a4e0134111843118cd0166267925680771dec586401186620b0c34786eb0eee19b418887f303421f74444889710fa0c14181810d0d621c6c38c80ef007607a425c85a70a620c3c3fb89cf21f20d841af81a9034e06ac09f8145028e17ec12e88a90ff61fb43f8863d0b9608ac109801101f61e643d840118a0613ec11b8011103a20643cd80590b0508de4928997127a07941d481988023004441d87cf00b3121c32840118fb6004411b80590c6a100a187c66d0dd61ddc16183310fe61a3c44486b10fba0c0c3f58213061d068619882c303411fce3f387f31bf91f8616189cf01f21f843fb4fd78a86075c8fe488f8a72223a7e5c53b23d13e6e0da9100909b1a5c272483f909a20fa5fecbfd026d36c61e486390ee505760ae8f9a998b36c46d184c319893e7e8fb871a89ab0d3426a437582be1c041ba4b178a8a47bc58b4f9b82b200b21e6d1bd07993e560af91ae9f27154429346f98df21bf42d14f8f803200a407f41eb802a07aa2eac5d50d36168a001c5630abe000a412c4c11c3115267ae8169104a214c2a44f8d90323dda7c5c0391eba207c1fa4f878ac6157c04485ff0889213e7bc884f1f0120e613788388007206c40b8823101610fc00183f49ebb158c2af8f5c9f0b13047c0c55f0aba1c3c2a34f798ac6157c2fc843c9eef158c2b092709edb21242834f5d80fe10fa7a2c55f0ac20354243484fa17e213a7a0c05108091fa62ab87e89e6b1e341ea44438bf2110a65bc1e3196d3cb61e386990ee535366a6826304a23bc277ccef905fe0ba479a4f278d3e13aa783c36b17853be678a82eb1f3d3bde32e82d09ddf3bbc4e3867113e53bbe339866d13853bb6149874101860822775c0750f79196e32f865b0ee53b9e2558fca9dcb12bc7f14edd8d9e476a769c5d90411194e32a86530ee53b0e3678ec28e2f1ba429c87169d771dec29f86730dd6366e8f9856c9b33366c6cc81ce9d631a5434985a29d3b412c82984af208d343e68790d119f13a362f78e8c9bdf1e146f74e8d8be24412743c78b0e6d15a633b856883fb07ec0fe4d6b8d2e13aa153c2a71ad5177e2ef87729d0312a426090989cff493c016919300be0a5a738c20d04423ffa730c3eb07ce11b26f3c5c1251218aa24bc657092d08566f38215057e0acc5aa4de794b229b415a8a28842b2cfc10a8bc08fff16142c7862a8fd30ebc314873e8347181431541a1834606843f4431190061ffc3f587f31bce0c42029c05300f538ae2dd858f0c0a445c2f94ac38b622b0a455c533115530ae3068c2a9a9716e47304ce1831e42d25a7c33b19c129fe0198a7e8aab1bd42aa493f8d4624fa035c5e300d5274e08d89d293831bf44e04ad3874e47d226bc56309ad1ea671591368d1338ac6a545098d1214243d449cb8f0215c2487cad3180519364e5864d121d272e5a7890709f6272a5a7c50309ee1aaa553caa716a613e45a74aa989e213fc5544cb1996243525eec89b1ec212f42518f6890a32f74600452590a2203a04bc0970a4a05825eecbdd15b22b8e2788ae297bb13fc5ee4e6b99721432615c5dd1855392e26083f69b1313042548eba9b0707cc13e4c499b06362462442339e7e3d242578f40845308cc1148e711cbe087473242299c9608a41078e7e9c97392c74e42339cd608cc10d82271f0d39ae7358f7b043e3ed2735c22b04223ffa730c5b10b563fca72ec5ad0b6616e48404e4b842639e271cce39098e12c48264e39a09212cc8224e359c6a394472984af1cb938d671a84c709623aea71aceb309663aaa718c80b217e110a717ce2f1d4a399c1098e7a9c5f38bc7e2821f1ef9)) (q (ReplayFast.packedGroup 6 0x24147ca88f4850f233c0118287066f02d41578ff701690a1e467878d07560f640da85cb0656479c01180b503aa14c42ce858b0b32164c1f483ed081202742a8887d0aba0a1c05c856f120a243418888f509a21bbc3c2862f223e0ef419b456f8ade26dc4df89811f6a270c0a18785077a42822b7c0f309fe15ba43ec1d51352262448489bb0ac602e41de8141072a22848eb4409919e0eac3148280872b0fa41f6810f02220e264ba8cb913990cde355885709da1a1c3e9428787d20fb44bf89a9134a23ec4d084d101e613fc4d18dbf197225aa05ac8dd11c202d445c81d711a214c431787850812216442f9107050e238c19b88c10712232c1ca83ed07d63e5446c814303ae14c443e438983ae14c40a0838910fb05cc46980f311690cde3c788d10ac60fa41f691e7119622d41de8141066e219c343887d1e6e0f6446381b50d2213b446a487d86f62ca2143c7850a6202d445c81d711a2102442f862f0ac60fa41f6828711960ef415888c1066e219c347868d0a5f231c65c88d4866f0fac1f686e70dd61bbc47388d90f1a0eac5ab852e850f02d445c91e711820fb41f58f9511b2050c1ca8b3d11a502d646885630a620fac1f680b5118e0efc14388e30f021a3c470862f110e215c3e986e71a0a2364374855711cd0a1e3c785570b16009c2cc89010d0a4664460862b0496064c12240b583ca02d41ed88e2816b0fa41f68cb911aa1a3427b8781068a23842f582870ad9008e467802311c221f446e8337118e24ec27788d3116a02d46388859220e1e3c1ed8f37036607941bd91ad11722364079848092770cdc463887d0d320d34470878f0dbe0ac479b88c107562b9219bc8e110fa22d446e810f066e22d43c7878503ba24ec4ca912512021a148cc88d911ce2304465837b0dde14d4781493b916a22e43a888d2910f0b1445a487d90fa234c471859d0056162c1f3801b07da1a040818d3c90fb234c46e80b58a8214cc45c899511b1008e4678023016916862d089e70f0a27b22d0c77f0f02278a29ec30f12e905d60f283ad2291008e2d0912502ea26540f2859d0056008c2c5859907ce164c00d83eb0c56221c10483db0cf611b429e83d319ea21f229ec58b0b32449431589950b3a00ac1cf818d05aa14f2443c175004e48ec2c58599224a18ac2d089950b3a00ac1f383eb0d06221c1cf82d50a7a06342364887837e0794015801b1f411686443912502ea009c2cc8eef0f1e0d3434285a104960a4c1578132910f44940f291010f1e3bba43ec1030a7b0f9c1f68fd11e3245cc43e89490a7224ea0bac0b307523dfa05ac8cf004e006c730809d016a479c7f6888702ea2634572853d138e0f9c1f69161122601d47574ae58b3a162c341498d8b3a008c2c585930f1a18a457285cb07560f643b0873f036e0a5c104834d0d0114f67fe89ea82eb14f40ba48879ffe09d4800417583aa221c0ba82bd1319221e8838859110e0af44f149cf8586273a7fcc9191972247a730ce611fdb0af44954e619ff239842c585990c56479c7f6500187d60fb48d68527037e1d843a04fed857a3fb27ffc3eb07da46b429381b30eaa0f627fec53713bd3fee7f88fa305be3eca7fcce610c520abc7fbc2bd12893fb64c689f10f86278a063c563125e244c08780f1065e031a7f3c78d07422d5c8a5453d9fce14f42a189d69fcf249c29a89209fc73f8c2a2854313753f8e48e853f124d3f8628588eb8d2e23aa7efc0f90ce621ea4cdd06120d212a482e48cf93360af44674f9387d60fb437a8f929fbb154c4ca4fd9a11e41e4257909a956f02cc236499582aa46b2400c91d13763f644008155136e054c4c088d303c23f744ca9125138e0e1c55b4fdd9002234c7ec8e6102aa26dc0a989811fbe3f7431489c69fbf078c1c18ab69fbb0acc49b4fd991a602cc7e8c9bf056e24da7d2c0b91341270e28184f91f4a270c34b89b29f6b0fa41f6810f02223d2a7d2c4ef09f223ac4d94f6da15a466255bc3e707d611b430b8ab69e9725b465c89b2900300ac00d8f6d1002271c7a58397016624da7a5cf4b13753e8608181989e9716742c588010d06271c8d689b70a6a41ac29a802b00360fac1f68fc305fe040c7a548018b3a162c40086810e7e11a47bf4f5185f63e82400d1ad136e1674015801b1ea225b41698ad313020b0c47f8103065e06640f2899513760df4404880121f13dfe015801b1edb040c0ce4f51860a265415c88d29e973d2c7a885111e993cee55f90df01d2041a79bc34d07a93be61a68699064a06d41ed4ee987062ed26a0cd4105f61fc26a0cd411e460b947874d4185c60bf47d44be397c63f12525d27f08d9265e0eb85371a8124f649e8a4b132d2206774820d11013ba677482251da906a677c81a8881b0fa4206928f1609181630186050ee5375e281810f0676486a046c08d1bad1fd61cc87f494bf297c1ec4f338eb20a4a658c40d0d4632c201dc67309fe00ea78fc0f7163d27f615e82bb13f939c62e081ca9cbb3dc478d82e91e6d2d1631386230b4528ce5a28a329c4b2a2c15c8bd894b30aec52c4dfd95060ae45e8403b8a7e00ea6bec64301f22a626b3cf0707a21dca6adc04100f1352e4448d2781da435268ecfcd1fc212c478d4c1389fe304a564ca0505722b223ccc4ff0f3133b608d8b048b4f39746a58fd30b4e3f4266cc6770cf2) (ReplayFast.packedGroup 6 0x199c4a287e9125521a61f483ed1156274465c89790d1e1bbc2ae85330f630ef447587d310ae15b2268c5a109a226dc4eb88eb0f6224840eb85411087390c42c91071b251ec64be82bf11b117a62f490f089a316841de88e307d20fb42af86ef029613441c489bb122a219c42187b112ea32e44e6847b247224223d8c55f0b422454471838910d223744e7890903b21ec2443c47b197d13462d084d10c611efe346868f1e9518c6377855f077a238c46988ab0a5e1a3c31887d310ae221a318c62f11a113460a586ef0abe0ef447188eb03c237bc42b86310d1a13443df46318c62238a3dfc7d30c5e2682318c55f128623ac6f7886310ae07841f483ed0c62268c3e9868709da04243df80b912d5268e317896a8c6323ac6f788570d1e1f4c317863112a60afc00849958c5e18d44b0492d87d20fb4346868f1329238e4f682bd11c505d60ba88ce8e171e04385454d86563cd20b8c7810e16216488381d70a6e050c2a682ef02e102d61f483ed0d1a02d2488cf0d1e520ba479748f9873e21f2474c3910682202246ac3eb07da1f4c92886e91269120647583eb07da0cac47c88e912222f5c4f3892d0ef607741cc854301e215c442c91070902268c46a48e9865623ac336834712122f5c47483991fae1bac37484088ea704443a948f38b3a162c2cc859307d20fb4346868f0d5632e4479438987d20fb4346868f071127262b0855f1391273e05c89a888130fac1f6840893470e2c8c5496b87d20fb44b58cb9134514be1f483ed0a5d11fe3c088eb07d20fb4359847f016b1a3c05a49c387d20fb4346868f1ff126ce31a8b92932b272465c8970931f23ac7eb91fd131b0774474497da24a233a4bdc4a720e1256e2508f5692932edc25d84a3209924ee1dd83c10022257249ac9d71f2a2622499c28104fe0e7412649158c5e26a2478c2bf0556004447848eb927613bc49a88eb122a24244998910922b24544e189ba92870afc1558942928f155c49349438022256a49dc93b1376270c47f493b89e213d448449358b3a162c2cc85931366273427f86aa926713f447f491f8c6226aa48ac4ef11d6140427f89e6920b1a6436f48fb91a626fc15b82bf126e0eac46748d5931e3e544ee48c783861dca460c69906452286008895690fb054c1b8448d8ac2157c246487785f60be47b848618056006c08247f9a2c20cda3f2c78f07a91f062d88860866f0cdc00891910bff30cc1068dea866f0cdc15d88e0866f0ae415e82a300222582182d0f307ed07a63af87550dbd022604485ff1c6106c61f383ed1ec241ec063cf710962424a05ac97d19722752038c4ef17b9008e0a0838b0dd63f7a008c8cf0046004403880b5018d064e1cf8f6c82771fcc3f840b58612167401582d3016a064c2ab80b30275064e05a8193075247820c9c59d0aae0c2401582d3027716742c58683003600ac8b081b102063baa063cfed016901c600888cf004602d4298858b004e166403880c711d204ec0f48193073e0ea412588ed0c560912143c31b041107a62ce858b03d223b4479834d1226244433e83970cda07dc7e441e983ca479c1ec878f1212078414381e912f10a1e0f0911f10b221c40f4897d12ce25ec3758387227d07a6195859d0b1616642c983e907da32e4355891315fe244209dc58b0b322f5c315813a836316742c585990b2621dc15b890c8277009c2cc913d03260e7c125824511d9031e038912511d101c605a8071027645840d881e9069a031a0f4c01b005605d407e80750686393473282f905fe3a443998ea083634494496413b80e202d40ec853107d20fb40638cb9224a247c1a3811109f601d409d87b910b6272c49340c7a24a2462038c0b50b3a162c06381b10d4a19f414383470d4a4584038893306aa01d40fb8e6480e301d433683e907d631cc75b8eb51cea07a40fb83dd126a36cc2378070850f0abc4a441b1818e02d48b0807506860abc2ce802b122a24cc4a3834d060a39940c8839f1c9a0b541738e88818f167401591e705aa14c405a80c71df20fa41f68cb903b206c44c88983131e19b4088868d00ea0d0c4a18988836316742c5802b23ce0b5429880c71df219f48b081b1125a27cc8b783a9070e3aa474582e91ccd06c62ce858b0056479c16a8531016a031c77c867d003645841f483ed19720a1c08181b0850f0d1c29883870dd61ddc336913f113a22341438a0f123d0a1e1d48fc91dfe063c3f840c7923225f44b381e512020ea41c383d312ea1e3c195897b0a06370a008c8cf004602d4298859d0056006c1f483ed02c60754143833723ce004406382d501fa06c43f2896b12ce158c05c838701e20ef40a086eb02e61f043e387a1113e0424088913f12de25ec34b84ec8fcb167401582d50b163be48b0867d00ea006c0b1802b01fa167416a87bc836316742c5897d1df2458433e8eea818f004419b91e7016a058c0d889ad018e26420d8c1b107320cbc4c487e5130106c60ea85311b39004605a8011017223ea008c33723ce02d4298801111e6458447a814112260e2c37581d502c61674015858b00360b5407e8ef9122219f43bb866d0f7a03347cf40118362479c008814111e906c62b188fa8023479c1df81d5122623d41c5801103621fe44e740118b3a162c2cc859307d20fb408481170d5613b434b8011122115be3b382928813))))) (q (q (q (ReplayFast.packedGroup 6 0x42403783370a1a13b434386b30cce1cec232873881e70cd446783a10a99009e04f833511c623ac4dd893b072a3e4c4eb88dd03b2273c013834701e5009e08a8011016a262419a80270b32249c4a385a105ad045646e809f03b20e54471838913761e0c1a4896881e7157c079409f816a23d419a809f0aae1684013859923a2092400888b5056623b204fc3351f26027c07f89b7123a14dc4dd40ff81fe14cc2a0892081ff249c29d89d6813f0cd47c988e3013e03fc48488eb0f02097c721898c81ff238c47589b7123a1c2c4dd409f91fe03fc04f847b016a102207fc11510b6223447189090f020cd4475859d0b1616642c983e907da03fa08ac0b511e9027e05a88f510b6223419a88e311d616742c585990b260fa41f6809f12121e0407fc6ab11e632e407f86b306560ccc1d08f3481ff03fc47f409f90ae212c42d888d107a210419a8f9311c623ac1ee868d09b2027c4dd88b3124e275c44a8fcb0bfa1d0c37681150d5e132c26485cd0b5600f489a4115937603fe33888e2813f238c19a8f93013e26dc4908671066a3e4c4db885b107a23ac6e7409f91c61e04475885b10821a3426d81a710ae212c015801b07da146c28e85fd0dda0d040b8835d098e027c35480ff085a04147b240ff91d60fb419b84312121027e26388e30cde23ac42d88410d1a136c08a84d9111a00ac1f3801b07da1fb42e6809f01fe3d8204fc3350e0a0f741f6842f10c23d8c729846508ce00cc3d289b91ece3b3440588ad0fa2027c457435d91d613341f383ed0a1a41ba0b8c857109623ac42d884111c61a3426d81a70a3a1bb428d85fd09b2223419a870507ba0f9c1f688b1123a05c4838906f085a23ec23289bf20e6415c83a85cd04d217a20b8c8b111c61e0434688eb07ba16d41f8880b217e1f442e683ff0d6e110403f81708683215c42588eb10b62104471868d09b6069c28e86ed0a3617f43c084d9111a0f7435785cd068222c41ae85ab07050d762ce858b07ce0fb43409076868323ac471868d10b622343c0884109b21abc2e688571096136c0d3851d0dda146c2fe883d07ba132c264803d0b560fd440587d101f222ba079c0f317f90cd619a89eb06820ef4471866b0eee0cd41df85630b3a162c33d80b507d20fac1f6898912760e247ca89d70a721c5c23f889711aa11bc1ae846521190d0619a83bd016a0fac1f683410a7224d21a0c481077a238c3358777066a0efc2b180b511d60fac1f6898912760e247ca89d70dd21c6c44e8897111a235457d863512ba0d040084481877a238c19a83bf0ac61c2424084d1127625d437789e289a30fa41f68e6a88ff42142329086866b23ac47183bd08fe14fc19a8863100e216c4468eef016a167401583eb07da23a446784d105a614f44b38f9512e249240c989188a7b1a3c1988afa89a30fa41f68cb9077a16742c5867b11d600ac00d850d020606c223fceef077a02d447188eb07d60fb44c88f9513be14cc19a885b111a11fc1a38912877f0ef447183bf0cd626b2240c8eb0ff10efe1de80b511c623ac1f583ed135a25fc4d487771f2a157429f8335134a216c42b885910be1ba4420888d109621c438b83bf12d61a3423d84db034e457a1dfc77711d60efc34786af10ce18f44d543bd93420dfc4e383ed07d602d44c08f95136e1ba42af88e30eee134447589bb0a6a0cd442b8863100e1f4c31a895711d200421c1c7d1254d0dfe1dd83c111410d761f383eb07da41b484484af21150cd63c0856c85af09248e8424d87d20fb44c18cb912cd02d605a86eb0902238c1268927123a3f8c3358387131d093629e8335016a238c12687bf061e25b2126c8e3016a1ddc375859d0b160dfc33d835b11d600ac01385990cd614fc3f487bf00220b5c1269037202e0d746cd43358a62238c05a87770dd60ef447587bf070613444dd896d0aba0cd21c1c5310aa60e0c3df88e3016a1ddc1de88eb07d20fb429e855d0fd200443d886870d1e24b4276894d0296042447981dd0ae2215c3d08979016e18c23d8c531100a15743bb86eb0f6120163f48011132a247c4a947e98dd6078c774453d816a238c3df853c8ddf0e243bb88eb122a21944468afb067624221c1c7bf016a238c47583830dde27341c489d712ea221c41f888e8ddf02d447187bf07061bbc187896e8707272447180b50eee1bac1de88eb09a226ec4b6833593421fa440288670c6a255c008838306691fa642f856c8f7f0fa41f68cb911d614343fc46ef816a238c1c388ab0dd62ed40f088d8816b0dfc4f5837f090224bc37788e3016a271c1de855d0f021fa44ef85330f7e215c3e989ad0c5e27c23f4c37f09023f744974335866a20223dfc25f03ba244a377c3eb07da1b9c3778d0513bd12061bf88e311d612044e387bf13d61e040eb88428f7f15044f5448182c63f8c24088ff090213441c588e30eee1bac0a083bd03a63ed43df89571342158c4d947bf91c623ac0088349171226ea240c3e70716238c335859d0b160dfc33d83ed0056058c00d80ff20c61ddc375871b113e1f1c44e888d02820d6c47583b71652120447986b286ff3e4c1bf45a187ce0fac3148ab689a3238c1f483ed0f7d0dfe47188eb07d20fb42d084d1137e278c4ed88ab0a66274465c897910d215b442d888d06fe00444b0863513550dfe34788eb066a2e24359837f0702) (q (ReplayFast.packedGroup 6 0xdc4010838311be00644ec802b131607d4485807506860e1c745835d058625da00cc1e1021a02dc2ae81f50b1a07c42ca83370be6242c03a8343003239e446081fb12ed006648585950b1a17cc08683c103ea00a400c90ff069a1ef44bb80ef01fa043c3d181fd0296262a1c1c2a502190dfe0f291d286e326f4086402193d200840fa81f3070e0e644c388f91245008646d802103e200641bf837100f239ea1b8c8db06fe008400c837100f2399a1bfc075120d0dc60868021003207ec107821112e601e41aec58d0b2a0cdc748834d0be50436086834991b60af44f0410d821a008400c807903e20cdc21685fe8683086c7c1432f83ea07c4444859f0b1a166c2ca88c10c99043619a810d065d0cde0f88c48865f23dc27f8992821b04341a4833706820cbc1578940865f04340f881f305220cbc48081b712520f641d587c313dd0d2615e8336868307c40f98f32866f0cd44668337117a0ac446f4337821a07c40f991e7249e0a444648759036e0f6448083ab116e1f0c472433585720aec46f43338a4a0fc2197c1f503e207cc92782910ec230d44c543218042006403c42d79db609547c8425f81e2096e03a8138849b41ac7e182e9204d09260fa81f3074a45fa086c10d12a2257c15f88c283fb07d40f983a310f904361268931021a25941d5815f83e618a413e410d849a24c4086894b049207f40af894f0b3e07d42c6870504b6245c1d482c30d0640aa12dc25b021a252c19788ee84b704344a5824903fa057c4a787e112a90436477824903fa057c4a7859f03ea16340f881f31112256412d832b069a258c34684fb04be259433e86eb0eee043444588710e320b5c49881f704ae3e6216bc24904b60d344b1825f12ca1ddc0fe815f129e1bac19581f503e222244ac868d11de13ec086888b10e21c6430b81111b060ea46aa8917013a2d9212fc8ef03e2096c1a6824903fa167c010801904be24c41d588c300f201d471791db1d51097e47781f503e222244ac825b069a258c27d832b022209240af894f005207cc00c81f7224a245c07e80f11e1a0954448425b83ea07c419183210eae3e6a0fec1fd0493057c4a78385070e09244b241fd82be253c0fa8021003207f448b825b12ca19b44b188c304be0d34126894b11de01e449882c300ea0ea4745425f84b62594336896303fa245c333815f129e07d42c6859b03e2230480c894b07520b0c498895f0c56186481082f51f4d096e0fe8249a24a245a0fec8ef03fa25940b18029003203c407e82491e260eac498824d8562257a124c1f303ea199c48887f30756094449841fd82c600a400c81fd11de03f40af894f03ea07c4124834d12960b0c0788f0f041a3c92124c1f503e223044a5832f058603c479841fd8cda258a0afc1f503e623e448b859f0b1a057c8bf837112ca06cc0df81c3073207f4124868303ea1fc47e442498786006486141fd922e0e640fa8029003223bc07e80f10fe63c4a0afc39d12620e844b281f503e623e448b859f0052163400c89550d06041407c8673166500ae0af802a83bf075c2a189ca836313e43a941758d7a1b243b941178ece1d6436d41158d2a1792063c03d01aa3ae41fb40719ec2226c03880c6821312ec252907081ff12dc25a84a120ed03ce29d85450a823072015c1f503e61c041bc402797820af452c401b93fa2b22008c0ff003604540088785004e043c08882b70a5d009e47581dd0212488407b801b022a0adc4694011804e004400d8115053e2572013c01b022a04244758787197a0e340ed839503de03dc4dd401b8036045415e88dc803723ac3fc801b00de03cc216802b022a1e1408488eb127224dc01388ec8057045c00891911891009e088886c803723ac3fc8109004e00ac1f3801b07da10bc081817511fe38d43688e931d2e12c47264175822a1e1408488eb236e2bac07b8fb4822f045408488eb170a231415f8391071e0df447388b9138a232a08ac8e1022a23ac0798175021227444f1890d0d22045c15c921b00221ed44b087e703f9045608a8978834f3a0c72f82e91ced05d6486807511c1045608a802711d60fa41a688cf07da32e4084890d13a2278c4df811101ee1e24922417184ea3c1a08ac90d07d20fb465c89d1022204540ed810911d6278c3c48c2d137d045601388cf0f1e00448c88f9b016904261a180ff916a23c448640f39fc2009a05fc7610e7502d634c8326813f1564548402791c6027c05a8027069203ca013c3ed07d602d47ca80bf013e009c0ee88e30f0223ac084891d138603fc43c825e821302d405f8335074e04242ab8800821302d419a8ad311d61674015858b00360fa41f6868102060b4c73581b0816b02fc04f802703ba238c19a80b511d6260448d81091f262614299825f10b61ee4617809f066a238c195834902e902fe47180270f02027c19a80b511d602fc4c08e431f26216c4c2884102121d4419d81df0499042604f80b5021e044412640bf866a1bdc1f683eb1f2a238c0138781013e23ac1f480bf069205c412d875102121fe4286837b09da1d5c08a417191c6027c1dd80270f0223ac4db8fb5171a3e9446940bf866a1bdc1f683eb1f2a238c0138781013e23ac00888cf0f1a0e84079811506fe26dc7da8957171a02fc4d0411591c6009c3c0809f066a23ac1f483ed1c86216c4468751239a) (ReplayFast.packedGroup 6 0x1d6c0dd839f17564404195883b172e0f6c601867f0a1a19b471341ef83c606640f78bbf073e2eac15a8c050ace2fc42b28bf90eb606ec880832b10762e5c1ed8082867f14c429041ef83c607bc0d842b583c606640d883ad177e07be15a8c0083b7076c56b41e3a4e606640c680ef03c60e9c05e8007193612842558c9f195610ac19f8c88817b49cc0cc818d036214c405e84a1095610b464f8e270e62388c1389156817b49cc0cc818d0362326c2168e09096e385c39880bd1c29078e9398199031a03bc0f185a91936001c0f78d97071a385c25b84c11c1210a46e3438da4e6164c68c865905b635ea0f7c5670b41078e9398199031a03bc0d885650a7219cc0f7839f175e0e5c1c681e3069a48145cd82c303ee33ea1cbd273067e0e5c70b84a10952389c2148dd8872f49cc298867f159a1b348ab82db1af612846bf433f81de001c63f8cab05b62b3464341ef8aca14e40cc818d06f62f2c288877d0a7219cc0f741e3839a07240dd81c31b2e32246d084a1000e1b346cc41b1867e06c41cb853903c6066429881bb0386065c0598a2f16da0eb45a182bf16d10cfe0f181b1033203bc0c692730b3e0ebc1d6847b1686326c00384f31b2e0cfc55644f38ace2d742798b6b0d9e1b6470b84b71c1113ce27986711c1210ac70b459fa4e606640c680ef03620e5c29c81e30ace2db42d483a91936001c2cf8d970b43168470485ad8db214322d0c567182e13cc25b8c250d9e385a2cfcbd5067e2bca1cbc1e3036206641bd85310376070c2b28b6301660ea41d7819717960e5c288c33f15cd0e5e2b28c1d0ce61df40f7d27301de0e340f784a11b2e326c70b86cf000d07be07785650ace303457381db83b607ba1c6c5670aca429c33f850d1c4d078e0d881990aca14fc299838d03c60e5c5b383a9179d0e5e1d783ad16810e362b3856518220ebc5ad41e3836213c4299819906f6078c1d78b850aca0cfc55541e3836213c4299853f03320dec2b28b85067e2bb20d8c1990a62159c0dd81c30aca0e345fc8b5117de02cc1d483af032e2ef45ff80ef03c60cf46ee88030f7206c456a438d83320dec29881bb03860e341cb851116b202cc1d48197178a167c19f8adc8b3f2f142b38bf701de202440187b903622b72288c199075e0eb459f8a29057e2d521cbcb53075e30121c6c1990a6a2d4c1d48bbf14d60afc600426f8db20d620ccc5310376070c2b2819b016616841378199071a2d6429a8b50871b14fc2998b668333070c29881bb0336066405985a104de14441cb853f0a661d6c0dd8565071a0f645e74397838614c40dd819b033202cc2d0826f0a221d6c1cb8535071a0f645e243978aca0e5c5ff4511a4e615946d6846308a611a46d28dab1b7212a42888bff16a218645fd426f838614c40dd819b01661594137847b0b5a118c2298da50b3e36aa23dc5670aca2d745b1847b16a516b62d0826f072e16a2137c5a10a6206ec0e1819924e6066c0598dad0b5a114c23480a70e2a2db41378d188b5b15945b18397183916a62b38565182e307423d8c048b4729a429f8a808b4314c40dd81c303361d8c3ad84690e79167e28884a917f116766d58d79031a0b9c669459b9a26144468c44d599860f9436c8cdc892f159c2b29273110a125c26a45218376070c0cb925901de001a23ece1705fe3462050c47d014233ba23ec47d0a4116666b182511a4116562d485ad1a7515a627e8e428693127432b86f10e750cd600a90ec855301048ef429f8a0213fc5f5418984ea0624369411b8ad2046c273429d8b7a1b3c2e7424985fe3cc20f7c11103dd00ae7b590a31eb500a60868029055600ac0148019021a239419a88cd07560922015c029069204342ca82a9021a233414e88b7053e22f401587c31191165601482ab02190a7600c810d0752092614f88bc805700ac46b8537028600641bd839d049223344728789196e492417b89968053006408688df0b2a24a4014829d075225022cac9e111be00640868029053a25041d5839d13de1f0c4c545938b7a1a0a2c6caa715522ab427a8b5c8107020c2fa890e80d301a43e6458b8be217bc1f6457183f245442ec805285d73f241758f9c8adb1ccc32b8b31229515a6272899f0d360b4a245c0d50915155e3b387590db915360248d428a7b17640f885bd0d8e433c329861107d914ee2ed85de8023004466c452f80222d1228ec0110df1146e00885d482bb00440ae44fb802239fa0a7c011029d13b60088e8c89b7004475844d9802246c2268c01115e1133600890fa8997004489c44c980222b82240c011114d11fe008887e88df004488d419f8022067a220c0112209037e00880de8813004485b43ff802242e2016c01100590fb600885a2877f0efc85843eb9d960bfc77843e985160f9e13f8ada87bb098c1328f00877f098c1328f08877b16c43d243bb8382231a198c1d706610c863c08320821312dc084439586f635020fecc690fb9021e04381fc871f1e246b243898f1e3cda1c1c6f51ba503ee0f180fa86fb1a4c2b44171811e05c21b8c011050604348c9435d8eee352219bc38b0e390cc63bd8b7281530cc405443218676209a0fec60d15d107ee1cc8d9482bf09d464b414b86fa2c42014c10d05060a8200cc10d137a057c19a8019021a0a944cc40218072498200cc01911ca0af44f740198642))) (q (q (ReplayFast.packedGroup 6 0x34820e1c2fb05fa32bc04292af19f506ee17d82fd195e021467d80e12565049e0278d191c2e0bec6d6404f88f2499c93981b0806f02ec0278da1006e363c17d8cfe806f02ec0278da1010a35b4044804d19fe0bfc66180e1032200dc8cf8d90806f02ec01b8d9f0eb606ec88081271aba0224026804f1b4233fc17f8cc3032215942b380851ada497c6cb84af0386322413f823906b60ec20e1c0bb19fe02146b6804f1b420bfc66180e10112496c026403781760224026804f1b4233fc17f80371985049e05d804f1b4233fc17f8cc3010a35b41b181250b221da40e49205064e0224026819101c21db43ad81bb22020ec41118c4f0086017c26891aa809f02ec027807b00a6084c67f404f817602146b6804f0b7a1964044804d0d061ccc1d3404f8b7a02ec0428d6d0cb207d4044804d0ee21d8c0e681c90eb6159c0dd81c30ed2049c85780e1159a013c193925b06ee367c67f91430d0615c464482710d9a00446cc82410b19021605d808505ca0b8c1708d3b19fe10ac05e8d210d9e029a05ec089009a0f94003848318fd021616081db0a3e076c17380bb19fe076c17380ef05820224026821d00f6028463d926700a6021468c84a7067e02f420d8d0c843b03bc1608089043a0132139ca03140213dc50341db858202ec044804d03b607bc66183e5043b3b0c05041ef81124ab402641db83de076c68141ef8176363c2b3842b1b5e07bc367808283df331c044804d000e120c64640bb817607bc03d821d00a507be05d827303de0e341804273817616f41c6833d06860cac044804d0ee21d8c0e4875b0376070c3b482d9024e32b4192832707ae19640708acd009e450c2b883ed24b60ddc3668c9f048236bc711827315490e36044804d0176499c19581c90ace1da41c683ad072e0ebc17682d9024e36b419384cf22d236a21d7c0bb24ce0e341d6839705e6159c1d7916919ae133c66743ad843a086c107807b1a32311426784211a190e3619e834306561d6c2b381bb22022b1205dc3ad071a02ec0708054872f346426780a281770eb41c680e1068a022402683971a760bc46818191011201342b28559020a1c14017804901750e5e17a822718ed02ee9398d191a76342405d84af23350e361c683971b190ebe65a82f319e50eb61d68d3b05ee32ba1d6c2f305ea33ba16cc32b011201348578127080e33ec16c8d0284bb09743ae43a7874e0eb466182ed198d0eb617982f91b1d0e9e67f857f195d0d7e2b3835e872f0bd467d438d85be0b6c69d435f8bae104219fc4cf042a49ec6ab43019a420bcc66e42b5808603f20edc1db1b760b846c642b3862a0d5210ccd470422314210ac4cf2039078e6a8821118c5076e17482fb1add06c62b285670142497c23e8cd68123191c32480911a3102ee322864701763462048c88519f5022604880890333014c10c807a814f159c0414089833210c40488089039a07240dd81c3085a029a06bc5bd23b616442f940a78202029c06b83431b31066604885bd0d9e1a04048859121fd035e2b380830d9e035c6618131187d035e096812f189d029e053808921a502f60fc845b015f087c62240a78112029c25684a1015e02f4214810119b902f605384ad011204041f240af814e12a425084ad012207243b48ccb1b9610ac6c8842d00a607e46848327215e0b6c6b940a78122499c04480a71b8e130c05740a78122499c04480a7015f040466b40a78122499c21184d281231d6c3b18531014e024439b40a78112029c0578ade814f159407980a70a6614e459540a78aca03cc592853f164502460488199014e49cc05e84c501ad02f667784c30179066625584a9017b11846ec40a79c2e13042308dc6812302240578adf0c52024404480af15be18a42b280bd0a6e2d445fd8565014d02f65358089015e2b7c3148b53056e3002057c0890aca02bc6c58b18815f159418040a7856e29a2048cafd16360adc5094089811202440ed8e07056a0bfc689409181120ad429881c3037602f40cb9267012212b42618df508ae371a048c531038606ec05e8197033202241bd809108ba1cc45ba8d130cb21672048c531038606ec05e81970332499c0d88091042a02bc1328453014d02be29881c3037602f40cb808908a6344a048c531038606ec05e8197033202240d8824f06f61c143f580911a26381412e8d610cd21672044c2b50a62070c0dd80bd032e02bc0d881990aca0cfc0f1838d06be29a410a87050fd60acc2318469177a342469a815f007a16c41fb808919ed0e3619f8497067e078c21b8531038606ec05e81970362066469d859b042a1c3c2348d3483c70ad4256854f056a078c289435f867e10dc933859a867f07dc0d842b5817a06c40fb8cae842b15945348bff075a0acc5de41db817a14c40e181bb08a6065a06bc1db01ad07be366915883c714c40e181bb017a065c0ed84c50986118c6ec41db87ca33bc26084291995035e25b8cdc817b06640c6833f03b6078c05e89e509e206640d8818d085a035a0f1c1b10332063412781db03c608540f7862b13ca0854304842d0b3213e41af42158a620914309842508d907be0cc83ad0362093c10a41e38a6216ec2df846d0c2609120edc1e3056a30141c68bbf0efa03bc0cc81ef0ace2fc41bd81da81af035c64f438d83de078c15a8c050ace2fc42b28bf90332) (ReplayFast.packedGroup 6 0x29c8f6423982d6119c2298469034609847338fc71f763efc7e185f90f82203c87182311f8a10b420c8fc11f7a0144157829b04c2095c7c882890b6205ac1e4824f077a0ac4636812d0c36150c78980a71c01068e0d1826904a605ac130829b049e10c4213841b085e11a47f985a71fa63fa47cb8fdb08ce3fbc25a83f1101a1e5411c86a501a6023c02084fb003e356a16bcf1105fa3ee2133c7670eb201cc06986031ab2004436e41a384c210c45f18bbb02d709841eb826702d610c471e826107ae099c0d182171da9068e1278261163a05ac2dd82d70c1218ac14d83c9051617640d183e482d709841eb82671dc605ac1188e3c82d70f5c1338881084e10bc20d826107ae099c58e824f08ca1004764819d1dc205ac70043d7885609841eb8f7d08622d1a215c26117c60f5e13082d705360a2c58e86090792093c1eb85bb0bb2068c1f2862a87af09841eb84219cce08c47e243d784c22c741eb84611f750f5e1308fc504c2106c7de82b1055e3b6c01c85ab085e3f048bb8f13097a0fdc406879508ea08e2130c26504c20f5c1318efd08420834801442197763a9a053c08f014e060c03380bc883f410c17f8f3c883b08941118ea4880f136c04443e5912644540488f3487af11a4131826107ae10c41118e4087af098413182251df50ec62818a6a85af0b5c12982671dad0ebe17b8fc8875b038401641cb8b8a072a1d3c3a701ee03e44fa43a793fe03c450943978f16110439b415d82ba14aa1c6c72701a90dde0b0805686bf09dc04d435b84a23b2a19fc8490a090c4e17f90668603032416942eb8c1e112a171c51d0a590b6686f918d24bd0b0672e82ff05ce40ca0abc15b02ae00b209dc13b05d63c4a15ac223044a3b1a154c36321bd0a76033806300ad0906076866319c508e62d585cd056217b210ec4eb1ad6470a10cc219043a3da42608f56843b12a42558f5e84332b047ba42158dee0e8439d42138a061e045d190cb1bad07be1e1831b063206640f1c09500ad076e34c8d4e80a7014c02b41a38b7611fc0d1406980d2076c098812d1e21076e732812f1c8d01a66948e6c800f001c03441cf800e477a0e6c00705510726003853c8387001c29d4175800e05d20ddc0071ded0236003808c8363001c3024199800e359a0bcc0070f9d04d600386c08253001c6d84127800e1e42082c0070cb5039e003865281bf001c71540dd800e3cb206ac00712050326003865c818f001c90640bd800e133205dc00701cd02be00390c8814f001c86340a3800e4542050c0071149024600391168113001c2374085800e433a040c00701bd01ee00380dc80b3001c3b94057800e073a02ac5010671014e00381792185013e00381f10e421ca4310915107d901360a18996806f16242f9400780aa022402692ad000e014c01b81b1009e015c69d8caf00b21b6403d85950d4a02042118d088103032406a84b318520244044804d0aca299c4058811101a205c419886b0f2a122c24486750bda1c1437487790ab2058c063842f089e31146898d010252146426b4059a2b2001a02bc057000e0bfc05d84ef09aa456202bc007006e159c2d6805300f608ac63b842f000d013e0038567009e01648b4841d083e11c41088080809f001c68680a3083a107c057807a800f015c02780071a1a311405184190109001e0cc804f000e106402cc053199e0bfc6f8400780b2001a042c21f00f5013e02980550112013402792ad036102060298c7705fe30fa02cc053014d013e02a8089009a4ab4003804f00b207240298dd905fe332a02cc4cf0ace128c3038850809f001c027805300aa02240268d3b0122346426784a500b220743cd848901aa4ab46574059800e015c6228051009e3464267808519f6015401b876d039a085402c831319e601ec2e483151a6e081400f81350e81001e02b8055006e0214044804d1afe34840408cdd0322038492d8105193e004c0038d3703c5015e02a80850112013405e80571afe337407081910569015e09380bd00a600dc0cc80a1036233bc65783e5094a10840dd8ccf196a015c2e881c9199600fc6239232833307bc02a412780aa022402692ad017a337402981b107ca133c2108cce817b10c40298081014f1d6c3b486db014d02060298e2705fe3482029c055006e0224026873300a60a740cc4053810a33ec0408053042601ea040c05501120134761803680ab0154093805300f6084c01b80550102021467d8659024e02f40278053011201345bc81c30393022422f804c838734642158d21094e106c68c8d0d1a6a342410a85b1007a0c12093c0550b7a00dc04084330d9e02142b39143010635fa040c055006e0214044804d010231446228c4b05f2196461f80e124b630ec76e80068103020403d8055043e014a040c055006e021436785bd0446450c67d4055810a020469d8d8d1b760be467780e100aa31dc04082231a75020609380851ade340c17f8cc701c2015404041bb80be34da040c1271a0602146b7803701020c5410c4081810200da093c0850112013417d82fd19f632bc0708127000e496c63f4127824e0bec0dd8d09095e0bf4657808519f600dc0e4821d1016205c0ed8cf31a6e004c0e1421d8b6a021467d8089009a29fc62280430012063c51d8c7e83b70bec0e481270386004c1af82151a19072601b85670b5a)) (q (ReplayFast.packedGroup 6 0x31a4626821119f9034e113820f1cf9032e921849b03b5028e63480a2814f126c038409f878e1024016805701d20ca2043c343067a0d145654077892a041a039c533164901161278077008a01cc14d8893025e032c04f834d03de4494080804500e6093c449829b019601dc097809f069a1b640f78087224a380439a80a702fd027e065824f00ee0114039812f112605fc14d878f0b7600a48808087036e07943a08e010ece132c56387310e6a1b7c219842901e22c7c0808b33013e08cc2a082f50cc63fea065c24f00ee0114039889302fe16ec30480cb0e6a0e84892824b1c02005401280fd010e10b4053c633163d027e79582511e21025602090ed0561023e0e290c5052d01ce022842d010e01cc0bf83731dbd021e127809480e7011403b824f01a60a6c1e4810b0db22d240398c31060e224c1e78189014e04b40bf4073849e01dc5a480450d861b3c1e48029011e05c404880730c6e132c145828d112615ac0af923b079e0d341b183a10026005c70080870cca1c7c0918b1f091e027a085c045021610b40d1410b80ee034c14d88930f1e44040bf81b7079200740478b6102160a5487a8ef8834701dc14d817f0792093c23982b10345034e022842d049e034c03b82b7068e0f0c1e78189053620b4239817f06b6029c618812d060d0d6e02281a1049e28cc0bf80770ad60e7c1d08e010e3e1fd404a434786b20ade12780d300ee0a6c1e4882d08e60ac40d1817e856315cc0c4412f8b061cb435683c3025e160a157c9af0926274a143c6ff0df6162a097c38d222904ae06a90fe82170114183810b025604bc2198c3084d71e043bb8c2284d30de437d842a84cb01c4188426187e63dd20d1c06904ca068c130412b814e042c095830684c71d9c3ac86de84ab349c87042538bae3c9a0e3c76b038e13aa0fbc75f03ed09160d8862a83ef18541f541db8e02315a0e6c1b10e050116022829a8217042c80782511f6d042e132810a8313010432081cc8183189431083ea814f2a541328a1e808b224c0c4824f014e0114069834d03ed01160c48893014e076c8928045049e1d0470080c102fe03c403b824f048a11cc18341db8f1a01141e48077049e1c9c39881db01a60a4c3a08059036e0c6c88040a784a6224c0c48045014e0f6c0f283dc814f05fc12780d3008a1d04060825300ee091423980a684a7093c03b8893158e06240228741036e0f6c51981c50e3e05fc1a3866d04a61d5c1e883251c3e0ada129c24f00ee224c563871f031201143a081b707b628cc336829303f20a1c2348d4c848f0fac02c418991260624022824f048a01dc0bf81ef224a1cc470080f102020d6c13182551e1907be3ff8ac71dd9018e0318208831301dc1278045169205fc23480a79e3e0c1a04ac2b118d901160c48893012a01dc1278045048e034c053824f00ee28cc03c80150082010c1358269073e4494125871f170619b41df417f855e0ac45024045849e01dc0c48253112607941cf817f224a02540f7878f22021c7c1b58edf086e029c03c804500862c7c1b484bd04d510de31b83350495029e00e80a682ff0f240bf81cc84a7094c0c4824f011e05ba1f2cca71f71091e3c78ef903b60f6c123836303ca1c941db4189812a062454d82311c890dce27f8b1e86d71b4458f8673077d094e04a83e483df0dcc1aa862c8313224c03b8171031207bc123c78f07b60d3441780dc83df07bc1448c4883df093c44980d3031201dc14b879d079e07ba0c4cc4900ee05c444983c9049e0a240c4801308e20f443ce41898da606241cf817f0ad6015c2c78b9883ef18e421b409580ee07dc39887270e5a093c04a8609050604341e4862511260e84089801d004a0304123876701a6094c26581171aa60f3c16780570cca137c0914247850604341e48059052e0fac2f0820883ef093c06580730ffe224c1e4807703ee07941cf8113048e005400e80c100f208240f7879c83ef0abc1588a05068607dc12780cb0b8201cc38f8077076e38041b580f108f628cc3c780590d2e29d46368543257111ee50280f10cda0404791447985120ca2238c0a30411077e0ef80a910b5046e87b811a86b70d6c764446f8986086222ec219098e45ca053c013014d116e3ed869f07d90b0672e82c10f2e3faa01dc1dd0075115e5388a6f148e0c3c52744418b4614cc29a8a70886f0a0c08680d30c6e00442ab442b8dfe0fb20d1c1a31cb604bc75f4233843238d40958232817702ec8a34401898e131483c43b1876229ba1f9c4bd097e12e483f43eb8d421a741f643dd82020f72139ca7704e50f96134810104d50f761348307860e2d321ebc78b0506043435f812900210ef6307805886d30f74641426b90ea3b241358f2086631afc365805885fb091c14942b79f720944808426384a2098c1f5428783fa44ba0fdca8d150a07ec50d409586d202540894269874e0adc133c6431afa0c42130cf471d3e04b482842579432294c54183311515094e31c82668473178414341a3826204ac7b7416b8412053c2048056814f007c27d407780ee029c0d1826102d609a473382171ef905ae73982171f11029e234816a80ef05ac23181a302d6098414d83c9049e11a4233823904a609a47cb8e731fa63fbc1448033014e3c842618c5f07e610b420c88151fd23f6c3d3812d00a20abc03b40a7811e) (ReplayFast.packedGroup 6 0xcbc07e85f10bde1a641318089008a16340a2893f21c243541b990df17ea090c6c289c107710c062f88260823b465c00f811c85b30adc0f742558be20cbc49f814521c2095486a8373157e18dc1438084856f42cc5cc8d6a84c31b1c35d808901ce164a11cd0d52166139427385e1173108de1108e6c846b0d0c1a28ab084370d0c1968aa084330d047364213883e3eaa0e7c2d321ee33b20c3d24321ee0dd2039c0f30a7e01ca0bec91119460b9c17f900a812b1a6404a402ba14600ac25c895a8057428c4bd802a82df09841b54095899602520b0c59708f904ee021818702fa073a08ac50b133d03a636d81050b15025608a808880f30b84816406f872a04ea030c4bd09463d3202fcc0522162fda02ec42b1f89016e78d8f7105f63d3a020c431085e0254037804100f2017c02d878f12024334037804100f2016c04a805f0f1e24040308469042601746b585b709d612ca02dc0e9012a01bc020807901664334037845308d2119c04a80b3084e017c10981e700de010403c806100ba35ac02d845b066a027411a8057069e1a6419482d902de09f41b78abf02c2124c293416f86ca05dc1be83b4812b017c04a842f0431025619a806f02de0f0c3c781e5012a0f6210cc213127a0d3c037804100f2084c03080450841084e5dd806e83ef1d9c0fb405f80be0d5407441fd846e14320a4c2d5166a049a02fc06f008201e402f8061085e267c27a40e980de010403c805f1279039607280e880df0524213806e83f3086c10c84c5056d066634c86da81430ea40ce406f886210bc0cc806f1d8a07e4181878f014224f20fcc01b004e03dc24b847680df066421784310836011403781fd03f219fc2e586b9045d07e60fc899f010608ba0fcc1fd03f2172c5eb821313f60af457a421383fa08bc267814d23ce13dc15e8f491e7e12ec22b41fd8036021c530802701ee14047a141f9808a084c519419983f208e4266878f085e10c418183c30332116c0fe8b0f0602240428f43018d7e0114099833101ce451c180830d152e2d541128d1c860317040d887210c5507f608b8301058107e60cc84b3099a08e43c780450b1a240427b842f08620c0c22d83570d7e103428c84eb03f245542ee81fd0b0a1a0a206c0450b1a1e3c2178431060618a41e181b10b8212cc15e80450b1a10c40148e710d06164423291550102298c8f390a3081a0c4427c8a6a896712cc42843578f1e0c0c1e1811709260c04050879f044a0d5a266c199085e10c400d8027091203dc23b419984721a942178431066a00a420d899f0d2e21346b5834f0e2206d40e2878f005e0f6436d86570876066448083ab0d0616148aa84cd09d713dc586863f0e5d13362d3804504ce2c3453183f5101a203c3ca90e30c3a15f42f6872e83330e6c09981990e8110365288a1514f21f0c539411584020452175c27f09d60a0211cc42f0862116c19a802908360d641aa83c3133e144433f878d01820bac28c84cd02661034009823900b1147e27b8476818318a406087210a2514661d582808a2704cc02c4511885e106c1aa899f0862020c1aa82c1062a16da175c7230dea0bac2364509a31a437a1bbc3c3079e0e741bb433d86860cf455244fb86860cf41968aba89ef0e9c15e826689a31cc4738446f8f961344237412f8f1a04ba1dec60b0779135e1e18301059e0b4c26b813289eb020c2db42cb85960ca2279c2eb0faa037209cc13903ba361a278c129186e02ba238c0dd08e113ae11d83b489b31e3c48044d7a3ce2cd226acdb505a9134e1e38699036113463e587ad0986427a109c213045d071e0e38210848f0f1c12344cf829a0af41528c1488bb08fc22e40b580ae0a2405a44cd826613ec1cd44b389662b8c57744b389ea304a24bc01b09fe12566fe848b857a122a249c75f0eaa1b6a109c437057a17ac4fb8a2f0426288201bc591006d123e254909289170aec52e4489804e12063cc801a88ff2c6458a84f9152511f62c4862a845f08bc3a2447b88f60a9415e8a4488f72a2c1518b9088e711cc15282bd148511ce5c782a3151111be84184c520f90cde2a2833688bb08041f6445b802e456a21bc1ed16dd10ae21582f905c23ce2215d02905ce3d4a214c855217a49ba210c99f0b1a16da206c0450a1216da027c625009d100625f840084bb16cc12e4409805212020e0c661038109ae3bf826a87e7075c87342158f1a0852051c1f901450f762068d6a83a7074c58b43cd8efe1d321dfc3991fbd06661e18198877732c44cf438d870e3aea06fc60301bd04ce022813286e7438410088a286db0be417d8f4884c312d4130436b86d60fcc5d9436ba0f241ec2628f5884c312ec130436985f60b947d1435b883a10821a3c325195a1022183c6b51d790ade256846f20ed0ac6751823120d10a6e65684d8852b0414274428d9f56088c74840e981d2015a0e6c1cd18d109461b683ba84971df41e642338f663d3c7e082e72049052e0a58ba4844f0ffc274421ba2e611748c482188423116c02c420f8ede0b3a0f7c1db1cca085c7bd41db841a088c1108e78839b083467e41c186ce0b420d1c29d040d062611882251cd9048e0aa812282ff3a640b8c2231f61057e3c08671035a15a20a9c0e723b504be37a8058824707041dd81530399042e8208fab04563a4207ecc6901fa086c1078c4081fb)))) (q (q (q (ReplayFast.packedGroup 6 0xa84145832f04a61222105c1010966012c15741b998920c543fe40fb856a3fd41188e7480f3082c0dd828f041d00ee01d80fb069a01e401483a9079e0f441ce86270c46136c62490b3086a1b4408087fd028f35140e084f1041503ee624803b00f20eac1aa862707520e741bd832b062a03ec2778435028e49a40cac1010ff903ee30b80fb0372065415e8c208373185c07d826b0372092c126866d0f6e097c5778acf0bd618bc2e1424d857a308a125c26b04ae299454385eb0c5e22ea0dcca17057a2c9a07dc47701f606540f0857510b61ee4596825f14a903ee07d88a910b621641ba87b9111a21c41ae8af704be2cba07dc47704ae03ec1ba8a7d058a27d203cc46900f103ee5468a1d15160dd416540798076092c3c78901071201e4314832b08ca0a9c27786d10a16093407d8e3b00ea08c4237831081f703ec8f3815a81f703ec15e88be81f70aac03a82bd04ce06e459780fb0e1a393a155c311151e0e3454e424d874e0aac71d82b10462093476842ab941a284c50b8a1d13ea14fc6df42a787120a5e21a90b3189109360b4816d1ea5092e31480790cfe0d5423e806e83f732e428481fc83f30dc4148419583f6281a03cc03b00f21e3c480810080f3119401d80792392040203cc46501de18a401d832b065a04040ca867f1202408c94687750eb20a5c159807909de09340fc824b057a0a9c600424b849629aa0fcc44103f20cf418840798cfe01e4126832f05560af40a6432d86fe0402166c33f070a2df20adc2bd02b50b2e0eb857483732c9c0dc8a9885630ac471d8231083d0a9e60c85391845092e543853914f507e6220853f0a660af460f41f38462089473741bf870e1d220dcc40f1641056e1518b02822f0af41518b8a820b08c41128e6881f7395c0668ece81870404037403b8076030c6158c4881870a8462480c308ca189c01d8277079207cc1ac834f0da21b5c18a845d020a009c126836906de0dca035c06b1891030e624803b086a09dc0f9910d0bc6119429781470cae01e4013403b88d2030c01d86d10681030e07d804b004e0a84313846503f211bc08b8241018643da08bc2310f7903ee01d810104f606140bd819100520d64678802705420d3c36b86c50c4e114428580fb229a12642c882e281f70cd462484f104021d84297810502120cb41158368818715bc165403b84f60d6401d80c3022e1afc21d86cb0caa03ea08bc2a708fa0d3a061c03b009618a40ad8359018617041b08e710d7e0d3c16590d50371030e08b8741037e06dc2328196807700ec06140fb869e0f1c1e240c38812312201dc3590052189c311803b05260a4408b8639038a030c1ee87a8807709ec0ad818502f60f2414e862907460dec014861706560d3c100852f0f521f5c00d802701f600ec27f8285170a2f6207dc48b18462f445d883b901f6092a0adc62900520d64313862309b609ec080804b076a0de421d9131059a056c016834f0dca115a1bcc359022e124c314834f06f211f618a8c4886f309ec1da8379037e1d0415042a7854e2ad457c84ff0581115e0de83650651102603584348597102414881c505960dc21e2c4570869052e1e28b0b029511de135877b0f0a309a1e6c3cd00b1115e0d88e1b00b102fe3ac80be881f01d45ed43cd814618ea06ac0d5222901e61e6807904990f3620783cc883f3dcc0b38f0486d3107c1b4845686e7266c1b9845b84560cb219aceaf083e08ac19a4421820a4532084ce81084103fe07f810888af3b9c7ea4421a0e612ac841441f9fe23b947e74335a13e41f42579094865b362475584ab1d6503fe07f833509820cb219ac0ff091e41ea03cc335096a12dc03c8fd4881f103c25a84b720bd103e83384c120b1103686a808282133f64084907f0946425a1e6d06520d612ec82d43b98a7229ec15f8c18872b2cac29c8b2286eb17ac1e6433d80ea2baa126c33d04990dce1b48fba81d7067415580751c7616ba04bc0eb012d0dbe17082fb207208ac7474369898212a47f242e59cea0b94731435797ea20c486f43418c5219fa19fcb2b070e2c1a19ec3691fe20b8481b432f865e0cd619a82e51ea10cd681982e11fd50cbe833902505d23f02108c75f0ece1dac108432d895641ba053c0a700dd070e0e183ec83c7033468740938126078a186c0171671049e070812685b7437477a42d9803e031407242b79caa131c76042ab888229aa14ac9491d39094e12983ed0a360a5212acea105fe3932121c24305ea0b7c73142439d1e0b6c73a4237a0363eb41749048846b02c402540bb89c602ea036c40f00d907be76981da82ff05fc11b822d02fd076e0f781db1369086e2ec87f6843316f42f94115822a0ada0dcc6e50f5103f640886a7067d034e3ce80d3008a08d407e80d3028b011435c40fd8f2645ec6f140d38f3a0114069821b01fa05fa069c5ef0be203f40dc8699195a05fc19e878f0dbe051406982430cee022400884cb023a0e841ea40d381a60862121c1b90be20cf43338343156627dc55781e105562a7c16c80851df21964265414586862ab207ec79d008a051407e821a828b17bc022825501fb051407e804504850b6655785ef0be21b9c143851d15462aac1c38535241248fa0a2c1450f1e011436f86970b1905160a28045067a17bc12ac2d90b19051602280fd028a090e12a858c828b) (ReplayFast.packedGroup 6 0x1e3c1a6890484a3097c2ec81da849b09340208e8e849b088c7d44245853a3b4a11ac05b0082082e12f842d01a505d602c817523b2067a04cc09908d9081637991b283d3017c14041c78a4a0fda05dc0bb00ad070e23a8a88837716242c28514836743dc9218bcc8363282415e8b0083470104069419d805611fa0ccc2630ba5061e1cf8186832b12a418541898cd606b468d416180b20c5c0dd405b88c2016a094c31b0251053e1d48280829746340a3c5db2205051636680d6813f37e404f412998560162091c2e505c20bec747405d88562af402e411b807609fa082c189060d03ae6978ec681ab1dec2ba40bf820a339a057c99f0235016e02d805f0d59016e02d8029015e1b0c36a80bf09da017c36a86c30786144a05fc5bb00be035412240af8082017c02d80af017e1b441be87210d7e1b2c2e08029086a030406ac3c307920ab2060c1b1038502fe02f816116ea02be02d80af0f1602fc0cc80c0817f016c057805f085e1ab43c5834d08ca0854892810124ea31243fe81bb00f20f3c05f40af80be1ab402d80af069a03060208296815f017c02d842f0d5a0d343ff816118920824009801f02060b4c3fe405b80b60d6203dc6a10251016e02f805b00f61cc46f3407b80f60ff402f805b00f62d2407783d10656160c0808685028a065203dc05b00f601041e883c301821c9c06a80ae818301ec02f80410b0602be21a8041189244343fe405b80be016c1e1802906aa379c3c680c080f711a41ac80af0f1a01ec39386250c42017c01483550266091a03dc78d078600a403d80c106a902be1ac842f085a03ac0a5805f079e1ffc301863b0ec21d643b3802906aa048c6248c3703fe02bc0bd804b029d048e02f83b706aa1d843ff86030c761d643b3802918920a2c61b81ff015e0a3c3e48c93005a0456080804a81d7017c0b080eb07a2051a075c0eb00be11940b0842f085a13bc195814b079e04541aa868505fa0c6c091819701de06560228a3304d6065415e824d16d22bac5574195944628a451a838d145d04561aa805f02c244bc6248315032903ae07583d1029503ae02f83c302c21ffc217842d02960f3c0758115189103ae1e7805f07861ffc1db80eb1891052e02f8161028f2f4c03d4115840a068c18d812281d708140d1831b04a103a61d481008137084407581c680c315742b0856317c9017e314804100be03a40ce85ef0832052c0a381db02fe0454244405f805203a42dd819d0c46136c2f7852f08ca114420c84250296051c030827904ee0ea41ce878f24621b7c0d981b5036e39c410e809b020200a40bf820b0056017a0cec0e90b76051c12b414b885a03a602081470f390186314846101d22dd40f4865906c219fc73880410792051c2e0802900c20404059827b0296067446081ff21aa0a2c13087a8833b0d8402082350026067211ac0410206007c0cec20903b5052e33f8041054d018623482af008203a411a8b750caa07a432c8883028e19fc3f287eb005217040cf8e7104f608f41a384fb00c211940ce406182960182157c147008203a433f82a78d9a1e720f4c14701d219fc3f282a080c307a481e8061004d09361118231019a3b8a0f4d03f05b60932074c0e9054d03fe11282311c8d03a60a3821308ca00a43f282b10dc207a42dd85ef0c4614bc26d80e9004e0abc07f42b1808210b43ce40e98092153407481028337084c092901882df482c109415989de05ba015c4ef005501de0ac8076825f0f0c097416b87422f1a0afc1f5075905460f8816a80a7011c02941138a160f72039c4fd02bd01ae2d780730729016e234846100f601ac153814500b501ae153804100f605440f29199224a1d642c1843508ca408c089874100d50546020835901a5044e8e4819b02a2044a157c8a320310aae5eb810084b71e0409c41fb8696096a03dc46908ca01ec08082af06aa105c22881fa80f70abc1aa82ab07860a9c0f2850d08ca0674811837f00f60ac420b8cb88563458c0b0878d06910abe155913d0202084a155c6ad054f118415341fb80de07ec28642a78c4e00ec020825682130da419a845b02110a161b8826f89961d02129d12b03fe1d9c14d42138426094c13783af1e2509be17882ef1e45084e109836d05ad08463ab821084bf01043ce42578f3a45ec0ed425385e60bb417a8f548497092c43b88291e350936706839314ae0e0450e424b9e9e0c4c7e0420f8516465a0f5c2851c49051e230803b808200ea075c65f09c903a6070866481bf0c5c1b38058814f07ac85d8226807711a401d842d01d2083c01d86d51202040401483c301be162c2f7834d0d861b3c2dd804b08ca114412580e91202040401d86290b76029c1ce83cf01d612cc0b7805f80be11fc15e8a4f0f8629aa075c5ff028e0b02053c10100520f640d982e300b6029c188847f01d638ec1118f1c80b7040427b805a84970abc20c84511ad606f40da81c506be0f62107c03b21d644542eb8355133e020c2ff40e9807609bc01d835901d216ec1a786d509a6092a074c35900761b541a784d3062a083c1e3801b054200a4367802701ee03a416087bd035212ec1118f2281d31b0c36a86cf020206440bd818501fe1c1c074420f841e00ec1a783590daa134c2dd824b8776009c24085fe841f0d6401d86d5069e134c2dd8315218a1b3c13d8029078e)) (q (ReplayFast.packedGroup 6 0x10b465289b91016205c19084171921071e2d583f681fb071c19780fd19420c4c6488333191e130c18d43338ac6109c61c8461089a34046548c951036208c7bc4313882e071e07e8ca10ac2157464e84b90626323c01e81c7194a16ac1fb831b102232444248507025a106c61c41c781fa328464e84b90862106461c81c719210c4e07e8ca10972109c61c81c70826324207ec0fd08be323a07ec0fd007a12f464e8313065f10b465243138b5611942278ca90626325218dc32f14cd03f622f8c8f007a113c64a846506e632a2028c33d01fa014419f833319520c6c22f844d1942213c64a433d866603f4028831b08be108c65084b719390cce23180fc838f15842ae812d0ff60c8207ec05106360db407e81c7191e37342628cc91a0e0bec6918da2865b3de46e041c781fa0db4028832d063503f61b6833301fa00cc1be833d067e114c0e38e2d06e637ea0e3c31b0b6a0fdc4088853101642fc19f855f0aba071c2a38e030e263e1c6db84391ad10cf61b6833301fa00cc1be831b067a0dd41bf838d08a6105c1bb438d867e0c6c6f281c71bd90cf619f831b19be071c674433386da014419f831b191e375419e8dcc81fb0db4028833f063603f46478dd51b9a0ccc19ec84f08a63702199c0fd18a60db46e6831b096e10bc6e440fd86da0c6c07e84c1067a10bc63240fd871a0db419f80fd1c5a349401f8373070103f607e83331a3e10bc6214333867e0c6c01f81c718de10bc71040fd867e0c6c1998c6f1a6600fc07e84311c650cce18d85b506650e3618d85b506da014419f8ca919421304199c3331f010cb626084af065a328470580471a850e062298dfa838f16d40e3437f864243cc86c437d863616d4028833f195232840e3c1c71f010de6019803d18790dde19f831b1c42336c6fb803d098e0dca1bac4c70ac2157453f812d108d0dce95b8f7886db014419f831b08ce113c6548c8f192a17e47bc90bf101621cc86c836d18f10dbe1858c7c86db014463e8051067e32a418d8839255a322a1b4cf8d10410cc62b18561081501461988051084610b4217813b9ba208c4629405186620cfc0288dd5084a109c7198c6f045634ca028c3310ac6158409d834906d210942138de918d60144202881b104633e42268dfe86d337442188c5306bf088c6834349882610646e8413b86620c6c1a4813b0826106c629835d096e373422780311b82158c0f1413b86360cc41a486a70ac615842ae813b1b7a0d7c2828845217e33e42268dda86bf0c6c25b845f1bc904ee1a486a70ac615842ae8f77103a206c42488230a0a33e425f84a5096e0d7c2138cc91b9a04ec8ae435f8bce10d41af822b18ba153461e435f9a22115469243499b92109c1188c6086630cc41a44341865e4472198c341063616d47c58039067e0d7c7018ded066213042278e2c86bf16d47c58039223a202c408881710a63ddc6ed844f1f0a37921a4c34100720cfc1a4842d085e37a47198c6b223a43cc1904349863616d47c5834906bb158c2ae8bde86830c6c2da8f8b00720cfc20c841706ba26c41a088111c6637fc4298f81089e38a21aec31b069312ec19e844f1bed0d0618d85b51f1600e419f89b101fa20447108df710a63e042278e18867f017c2b1855d008a2d2a19ec4bb104903f62b0855d01f90cd62af855d18b21524632433193620cbe8798f7681fb03f44d8432d8982131c66f41e3808a078a18dc31b1a710c862b185611e810c6e1118c75044a10c471b431387ea207c7bc431189f604fc0434307a50609fa159c2b314210c065278a4714e229ac2a1899c859328f415e8b8684d3179c16b415d805a12440ae406d83fe01b207ac0f5180d09261f2824904ee0b9c126424985d20922123c24705e2177461584cb059209a2049c0931e0d073608082ca82f307340bc40bb839a02ea049c1cd012505d60e68174848b07341224161839a0582094c1cd0251037e0e680de8183073406042fd839a1082178c1cd079904ae0e6812a824f07340934153839a054a177c1cd060104ee0e6813a81cb073407242ed839a0ef2172c1cd08e10a760e683308533073420341c9839a0a720a8c1cd02a1001e0e68006811b073404640e7839a039a064c1cd0191031e0e680c6812307340484089839a0222042c1cd010902060e6808080b3073402c4057839a015a079c1cd05160722035c06b113203cc14c8bfe858b130c1624077804a4764340807708950b6617a8276829307340a4802505b1013e0e6804e826b073409a42e3847609f2170c82b1cb10b6e25d84bd04ed0b5e0208c4885970b2c0208e4e8597088c78942c5898209da15ac05f04fd0ace1c28a4c80fb00ec140402180fa1f6443787ab102621cc01083f70a8a187a157c4dd25210ab62168dc8852f0a5c15682a5147e0c8451b42ad94920c845414297822e0a8c15e8296854f0dac20081590986426a14bc32116ed0a3e44685030f021fbc34786e3242d0a1667690d505a5014e0e68052817b073405e426f87421942101c2090b2207c42c2826f0405047608e9144812b0f1c04a427b87520dda053cf8f014d02d61e480b484f300a41424079a50a01e2008c78b00f6004474342779e46088c11283ca826b04d404880d284d707141928062840b18dc10241cd878e0f0c27d9275039902be057849a84c73a841748e8884c3) (ReplayFast.packedGroup 6 0xc419f846708a6000a005c001009e374409d8f768003013c00080f91042206407e40018062114c233833f000a0004001c8171016000c0058df68007206c41185630abe000c2bc843c8017380c6fd85b1096a0fc2000c03108a6158c2af856106421014201800b000215dc1fa880b217e10fc2188c58800b001402a803100c2114c6f94061800a01540278dc5006201842348e1280c3158c2b085b11ef2000c85f84051016127a02ac04f00aa018462983210277206c41180f9806211a4229832d1ba9018602a804f006211a42298dd51b823de441088191eee10cc6e8405580aa16ac0308f7680ab015440b880b0eca34b45d4805080c300c440b800310161d942298d10809f118c01840058062118c002804f00c23322027c04f1e8a20d440c80f9000a3724156842f0625013e002803100c2013c256813a80c303e40028dc900c2036c41a8819064210bc629406181de35c4070806081f3001401880f90942118c09dc4671b9903e607c883510320014018846301fb3ddc1978dd081f300142af85611e8a121c06880608183087c659406180621164027c031001b118c66440058ac6157c2b0804f094601842438485000a0032030c5630ac220d43cd88191022100c20285770a2d013e018804f095201842338e1880c3013c254806101b620d440c805480c301841908817101626e4018846700a238a46c085bd0d9a450a030c42f0062119c632404f80c2202c40b804e80c3157c2b08333106a2064027c3211eee013c02ac42f085a0c4a027cc6108623872006c00d0af60c142024035897a12d466f40318abe15742b18be70062154401a874b0ac606ac0d287470aba0cd40308bde8063011407e803100aa00d402783ef0ac615745898b4b06ba0304662816702da337a060c74b0ac606ac0d287470aba0eac030c3bf17d901562b1855d17d203e453240358aba158c2af8be7009e0154227845100c200c40288bdf018204ec66f84a9096a335466d8491055e333401a842d19c904ee2ae856317be157c5f380610062014426184bd0962382c70c8491055e379421680351c510306027803119d2130c71640558abe15742b18be702aa00c41f780510aaa154c2948e7108d9013e027805102e6195c8a6813b00aa03bc01883ef0ac615745ef89a717da03040b4918d08da14b45d386170b8213445e986fd032e2c4c8558112832f06943a3833682d315742b18bdf02761d2c0d581a50e8e154c1df8b12818315742b18bdf00a2195c333874b035606943a3815516622c4c0f18ba6809f01440b98657229a04ec02a80ef00620fbc2b1855d0dea0e0c2a881bd166211b456685c109a21ca4310804f003208441f6832901823c9c0b48b9482e7015409d803107de01440b98d2b0a4e11b432a8b7482e704ec02a8f950aa60cd409d85510a6203bc02886670e96158c0d581a50e8e15740cb81730f8e227c38d8bec832f04ec2a985510aba0b320a3c83701b5015602a8419028e42cc16b40558aba158c0a38b950abe2f9c22784470892269c5ef806101de00c41f7805102d2015432b8acf032e1a5c2c58711008610d20cbc55d0ac62fac0288667034a1d1c14f833882d301443338563034a1d1c2ae84ef0a162b3c19c8bea828f01840a38197133d051e228806102d222240d783e9028d06be2b1855d0abe2f9c028806102d2087429190e117be0a740d7421d98b632e202ac0510cce157c0d287470aba139442684e70ebe06f42958bf91836015457341e3871621ea0b4c44f00a242bc56681690cb245340cb80af0832158c2ae835d17d229940d7830301f106be2ae85630e9e06940d7874717d6289c56741978e9e158c0d281af0e8e15742858beb159e289c1ae4169a48604ee2b1855f0aba2f9a01ac0fd006200e41a04031827600c401a85630abe15745f3815514ca154c0cb8be903ca03e615f8bb8806b33242b1855d1626158c2ae80f8806304ec01880350a621f7c0288413084601842e2821c806b04ec22f803102c603f466f8d25006a11842268e2d1bf609c47ae90d124d900c607e856308c2113422f831b00620cc419a81691c5a078c6fd43358ac615745894331863611346688f5d10422064190841319990c6e18d842718790c6e22f844d084e319419a84b90846318207cc0f917bd04ee07e813b0587104c20d8c5304620d2209dc0510ac6157c2ae813b1b7a108c226845f17ce01848c6899f159a2e9c5ca82c31ae904ee18d813a865f0c84198431b86360cbc198c43118a50cbe18d835e8277010409d831b8ac61574230844d084a109c5f483131036208c7ae8dff0c7e380a189cf77064231aa07ec0fd191e1184654844d0826109464a8c91194a0da47bc40fd863632441978c9906620c4c27780fd18f201442af85610aba106420d8ca518720f7c4058811106621245cf8505190a1a9420690ae865f014407e8c7906620c4c2af85610aba350c080802f02c631f42dc83f71016204485f884910a60cbc2828ca10d4a2e042a54331862603f463c8051096a128c6508c991a7e154c080431b862603f463c80510662206c411833d096a128c650831b19310cf6198881710160dba199c485090e15ec00283f6866303f463c8331064232048bb8c38865f03f463c80510637195c1a88c951ef2119465440db8c9e036c24643138626010461c4313993a))) (q (q (ReplayFast.packedGroup 6 0x7c031858b047e09e2031c02b0f1e0d34769801f09ae240486686cf00de00ac3c7834d1da6007c26b914523ce0a0c48090cd003a17bc0318c370d9e1b0c2f88029008201141e7827b048a143c28e80910cca30ac04b84f704ee34c40be822308523c5a015c0a900821e3c894910107aa1e740ed8251005207440da81b70be2082c2e5839d056205fc05d86bb010203cc13f874108c618dc26581130cb2195c2338101096613dc77c819d00560af41804081823a020205dc78f0052098436f8199228a086c11f84da80f702ec03d8254817739943f18e4680a7014c723820d1c9102be27b80ab81fe0b82054c05f0469029e007867e814709dc12682dd0491026e78d84c71fd50256140827f07460644525408d8b2e026a045c0c909a901ee17982d880ef435415490e080db16d4725406197ea15b2029c223042e3c2a028c37b004a2c2415e82bb0565009635682e305410046872825c8007196402987330e62476c00880510006018416981b30049018612f8055862a0b5a028c05300aa0144395872500660104069831702c20e841a9405380aa1cac392805301ba498c1d086ac80a719e40fa86590e66014402a801100c2132c0298285008210d4032d16905ad018636781a280231cc400840558e6200441d287331e761cc4001809904fd014e07690df015e052c24e4025804a1f5423640518e62000c0288011001e0404217804a80a3004400186590e6611b4029858700a20b4c0d980250895014602985bd0022000c399846d0e56014402a80df00660c7c217822880ab1ccc001801108da014c02882c706c619e432c81770e4a07d4217841707c20dc40fe810723f6032c0ae84df00d90146399872b0cb20b5479d805080a71ccc001801108da1964395872503ea014c16981b3004a1f540ba40538022000c3998417085e10b423686590d021964395872503ea1a64368809505da0bc4114401188461cac32c801105a21c942e2805301ba1a02029c4250cb2004416885c50e56003c0fa84cb02921a0418181e680230d8c2e2872503ea0044019819f089a1852008c6590022007c01283a10b8a003c0fa84cb018a079c0724011874a04cc32c82d306c617140fa8033089a07da001c0110b7a003c00183a5061a19641698053062a097a029c5bd05ad004632c800f00060e9418685a5074205dc39587250cb207d4169868101ba132c008831d00a500460208c490256076a001c00f0cb20b54229830d04ea0b4408c801f0e561c940fa80610022015419387670d421854001893c80230184007865905aa0c34231845307560b4439990df159a1cac39281f5040a01ec00882190f3a10bc013802b045d0186007865905aa0c3422983ab05a2046400f81770e4a014c10283d706b10156051820680a7079c0464051804a112c279858700ed013e277840c807b0a0c08684ca806b0c5c02c400180021e8a019c72b0e4a0162018c15f068d00b60e48208801f480489286ac801b41547d982e9203d002e0ac836b054e0b147b540058f0227dc28181dd021e0cec3478005051e216c4e58531001628d489281b101e204dc6bb87b50cce1f9c10a87bb169d002e4e5853106120fcc29a81b1145a061c1878a22800b28943c0850303ba02a442d838e800716f407383ec8003001420c80011a160004018800f000200140018de100a21b342de800b0bee377a005c00100063784002803108c636f402886cd0b7a0654405883301b6450c6ba40058002002c6f480050456342a005c0050006105c1188e1c800b000c000800b000a3182005c003000210bc20d8de0800b105c62a400380161064001802d1a59000e005802d001a000c20c8c6a8007000c00284bd025a0152016c00d000600b40968225188500b60018005097a00f42b0855d108e071a006c41b001700040058c551a1610c41128de8801700040018005097a00f401885610aba04b4283884910220fdc2d884691bd90016000803105860012001c03100060034001800b005a104c01880471a8600246e28d71028e03e2016c00b0062011c2b1855d031e350c2098dc51b9a12845ef400b800200c4002c4631b79000e00180050062038c016800b03064292016c0310052038c0238001011600b41ae8065096a003e2338de4801700c400581bd00a5002e01880510cae4534014804709de00042ae80570176047c27083ff014e338405e8d0b1bca02ac0c68d5f096a369c12c8b52800b00c41ae84670069000e0008003199a106c0018001199a001420c8ce4800b000c61e837919aa128c019800502623302002c0510abe15841ef880b1066121c06d80d119762c3c18a80c08007000c01884a30009000e001804f000215842ae830b1016204485f88331092214c28286a5001610646ef400b8ac6157c2b08487090a003c06885810c8a111401880510abe157424190a52352058c382854b0701000e02780030062157c2b08e0f0946002a02ac5610aba211c18540338ac2157425180330a0d013e00180011a5a106468540338abe158442288491066204423584848007000400182250836342a001c0310abe15840018c5d0946310c005c30b101620cc00540038b5600cc00183f7101620cc11580310abe158468b800b890e034422c40038062128c25a84671c150006000804100060c4a002c4b50906382a001c00b000a) (ReplayFast.packedGroup 6 0xe436785bd228604041194019808a0064367842d0b7a476c33f91d9033e195c027808306a613a40da9122808b1b3c33f86cf0e5601140998152808b1b3c02283ab0cfd0116367835880731b3c0534021800a093c2128e93008a38fc01c802108ca113c74f8e950b6201fc2fc8ac301b222b440581630e0a42fc221850f0ab10086002802100be3a7a010c425008a185c010846c808b3a4c2338e9b0b7a01140608256804338fc2268e930b6216f430b844f1d3600840228a3b101620cc04e85d922d6195c32c8e971d122e7c2878098813b39e41068e64808b12d421680ae804301142298e3f007216c430b8e850bf602740108e78813b16f40f885d901420fb41f38655013902862de860f0c1602760428256812710b404e809301420eac2df9201016a003485d40938142020404e83ab012616fc02190df1c72009a050c09d075616242c381f10b16021a04ec093240216240cd81bb0185024e1d285bb0d621cfa030c2871d890166298826e809b0304000c001178202745368c07068a2b640508267018a01d437a805b000a2dfc2988c01029a096a000c0c1180e0d145e0804d0f1a027458d8bfb028629b40ea8ad904ce031403a805b06aa00141d58093070a2eb437b816b23ce09bc8ec806105920f0405b800102222fcc6338cb91c360162026cbfb013a2c6c604839918021dec133804c8143027407a867f0202099c13b409d95b230045f08bc1019202745eb8004813b028c603800f18120cac53681d901aa21743d7885b0f72079405c807503f6033c00280ef013a0ea4050919d0a6206fc5d640a383ca1e3c1ed80a3225103260f284ef029a13641ed80a3034503160808267010103060158026814700ac1a7401d83ca02948a04013802600740ff829a8087092405182f5008502960598004802f0ea400b409f84fa063413f40958026094a024c1b90f39010e16f82f71e1d00ee00692ae802f02cc0f4401582421a8c04f400d800a0124006803b001a0314052834d000a010c0248047002e0054140827f020202541d1817b0322061411f846d004e015c22590d7111212042ff842d1891015e18c828900ad02960068359008e0014045c05f019101de0e28478801b001402f800d000a011c06280430092005c2c886a109aa0c8c100809502290036021879d000a011c13f8281018a010c00b8015002610b403b80cb019a0344107808b001a030410c80db015e0294139400d81a2035c00680dd8686006a06bc013002a011c00280c5002e032c066842d01a2022c13f828100ee0c9409f869d0432453402180d701b708b412140d7809202d614a80268117004c002804704fe083c11d8281018a005c092831d011600dc3c5878f05d605ec0c280b481a3010c0ed40cd92660a82065c27f0b2e08fc26a820711820682062c0c5000a0aac02480050076001406280470193053c08040c5869e004c02181ef0f3903063c783891df203741b38126817b196400186828177172c33f40af82e2010474c40a580da38440668ef305d23b62036c2631cc900be1d38601057e099a006c0af0bb2019c104831d023243140e281b5008202f40bc810108b202ec7dc8e65005e01240b18ed9046e406402280cd255a0034052806c817b02bc2ec806704120c7408c8121218a06d40408249252202f47d787592202051401384a71f6102f62ec81f105de035a057c5d900ce082418e90c5008202bc05d808105ce088c74440bb8bb2010403382090232465c862810108b2003c33f86cd01e60ad406940af8bb201040338209063a43141118262812f05ec0c280568127190c0e6409185fe3a0a047c2f905f609da046c0b304fd020604080411c9902061118f10800b1ab40158004806b19cc13b4005808a00d415e89f7006a28cc1a28045057a28bc2f5877f0d5a04cc0ee8503000a28840408a35001e1e340d880f115a228ac3518059025e1bdc516855b144502060228035057a28bc0ee8a33068a17ac03c808c806b1ab4015804501022dbc01a8345073e06c41d08b7116d20f8c5af40358d5a00ac0228b6f006a2cdc0478f35227a2dc40d8804516d2075c3c08aaf03da077a047c0350d5a00ac1aa40358d5a01140408133011e179c048809316e23f9c37b878d0069024e0228b690d5a2abc0ee802b16de0d1403c8b5481231ab4015804516de0d1479a913d00822dc40d883990519023e356802b008a02045b7834505ae023c79a913d00822dc40d883990215023e0228b69062a07b47f3819316e22d7c0d840818d5a011404081b1001e00ac5b78b3b16e2023c1958387155e23f45b4408f808a02040d8800f16e21ab40158b6f03ca0f4c5b4837b068a23f45574081808a2abc0228a310d5a00ac519834b00ea28cc0228b69086e1e04607407989fa0622031c04103b500ce35f80330cee19e4265402b8f1e00ac1a6804100c6142c36c86d105ae020426c81e50d0a466409980790ffa4ab417e808d08460422046c0450d150206020808c80c700a4015834d00821e3c03182d7020a42cc21a83fb01022404046c101015d0206022878f0266163411c8697011a33ac36d812f0395018e014802b069a01043c78063026604d41cd808f050e0204769821b003a2f0a040ca5f05260f3c04940638f1e2404080806300821e3c48084f700a5018e2f8802900560d3476991450026)) (q (ReplayFast.packedGroup 6 0x2678d80038152003400280030082002c004800f04460042005c0030082002400780010446083411281a701d64314136827f0512025c08040098016006411182250011002e001804104460592004c003008204f2001c003084a01043ce800308c600140018425003a0b5a001c0410006002c004800f00320d6c17c80aa8013002c0018009002a0012004c041011e088c004401581c2116403e400b8002000c020825f085a02a4069892504fa08ec016800a800700ec00a80030cfe00540178019004219640208055161e07040e7801f0d120a72017c015005b01040ed879d0b7a001c8bd4021802a00841584015800a00b40178315002a0e741a7400d80820032017c223008208340488052805b0104111807a801b088c110800c803b016c00e4029815e02040028029005701fc0454029800e0d641584025a3ce0002011c0410019008600183b2801f040400780070cfd00766da8015862a00b2008c1230011002e0059018801b003474984250f39003600680a91d3d00360068e650022002417d80148023007473280211d3610e47428011002b0054750402188ce003200ec07b002b00543ce400d8c2e001c000800504fe08ec3ce8e65002a3a8417f8081006e0494006401580320082009c00714c10036121806c8017084c0b7800d012a057a000c00700260a9400582a10546070c541800100820d6c16b8473002a0cac1aa8315003a28645af838508f63f9c5294001800e0054239801d0bce0cac00982a505462a0c50c807300010076002800b0136005600982a3000e11cc00a8013000a0a941508bd7150628643fa8a04802b002c1508f3508f5004e0098117147d004e003847300260af455c82970016010400982bd157201d4004800708e6140c1a587810542001400a847b001e172c0ad805b01e20e1409c805916f50056005804100260af455c80750012001c23985030696078415080050fea19b41c3815b16f62f5c480801d215a14c418a89cb04d206b2009c00708e629044fc85eb06960774009800f08f601e41644013800e11cc52089f9069617ac50580730591002e1bd800505420ea41d5839d08f6002c0098a0b054a2862009c00708e61ddc3368013054a294c3758141140a074c026401394721bac0a089f90eee19b40e982c88017001c2398777057a0a8c0ad81d516f6008c0264007800e00ac1504007805200bc0158007002600cc00a800500b6002c11f85c7007e00c200ac013006600ac00386c30061002e002809f060e002a003c0330056004c02d8005000e0e8c0124007802600640158033001e07ac01a80470056004c36580190066003c017802900b60014059811b047a010421a834f000e11b404c806521aa437c29181291111001e0c581810322001c02b804b06c210446a58371002900d65d0838707220af45264033805600a40098005006a00e401e803300f900e60028013005600d401c803d80b60baa01cc029005e00ac080803d000a0e9401c8026807b00d4014801300fa001201ac02b0026016c028802b020200bc0148013000a00f400c86bf00be00cc13a83b5015a02c41b08041086a2e74053845308ce00d48c6806b03e6302a02fc013007a0064023c04106b500f60158101005e00a4233800a806b090407681f8805f001401784d900261b143688031869e006c00781eb00b600140138035001a00ec052809f020601dc0638280805f00ac0098041005e00a436c80bf004e040426380aa805f1b6436880fa8053004c017834d0036010434c84950062105416b83190bc600f436885c5005204140e584f9160a020a018c013005e0d3424a801b0082109401e86d1133e00c4082403d809203ec0808027001e19cc0f5403189f2020a017c02b069e004e009825e805b0b3c168801f1a29004e031802b000a017c01680f304fe00c405985bd0bb21aec01480f3085a004c1da8061010a00f405e9131037a00bc1888080806300b407985bd0bb21aec01486c7085a004c002805f001a027c1da90cd00c202dc76982e50c6e0282016c00500be011c13f802d001a027c05690cd0bb200c4769809d017100b6002805f008e09fc03380ad0059019e00285d900be011c13f809308ce02d2016c0050bb2017c009804700ce010c13f83b506ca079c021802d01621322033c08d0009011e002823f008e004c002827505120a2c11f823d0bb2017c2c480a303d60bac00d8067006a009a033c00d012e061403381508027001402f802b004a249413e80f30336084c80c816f0d260034009815e81731a6413540838106296c15d8a7481070ae415e8bc880630a443a082030ece00c2038c3b113fd00e603890df010500a6014803880c300a40304033805200ca050c029014102de0148156816b00a41cb40a78052089a051c0290531011e014858a807f00a426d40099cce00240514011807e1c3c26080108013029c05a8e6700323aa417f82cb05d202940238008814f029c73340b583d20012053c2211d2100260048e8a8147010420e401180220fe204dc05b23fd022602080890446026c7598e51097e3ab204dc2db056d0226044809b1f99021604282188017002c01340a187d6091a04ec00d02bd022616d8f15097e3f5201ac0f70069020e0d482db05810116022807f814a0402022c05b050100e633b803d011100662168019008a) (ReplayFast.packedGroup 3 0x5001610c40018001000e02ec0044003800600ac00440038002002c00484250426010c1ce90df085a000c1324009801610c406e8001001203bc00680288013002c000842d0006006a000c0070002011400080e9001d00060058009085a002c00c806f001e092c01b80250002013c1684009801610b400783a90016109400c8089009a0af41d380710011003e00383588017002c00b810104be002c00b8007001e01041aa82d701560c5432582670bd60172007c00700160eac33f804100920d52005c007010e002a006c01300361404013400b86b21f14011400186ae0002001c00300d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27956 : (runProg 6 (evenMask 217) (s27956,get4 s27956 0) p27956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h76 h82 h88 h90 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7350,(R u1 Z3 1)⟩,⟨Z961,(R (R Z4745 u72 72) u76 76),Z961,Z961⟩,⟨Z1783,(R (R (R Z5847 u106 106) u112 112) u120 120),Z1783,Z1783⟩,⟨Z2724,Z6620,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z206 1),Z3841,Z7766,(R u1 Z206 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4897 u72 72),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2096,Z6039,Z2096,Z2096⟩,⟨(R (R Z3015 u90 90) u106 106),Z6777,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4098 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1309 26),(R Z5085 u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2258,(R Z6190 u82 82),Z2258,Z2258⟩,⟨(R u127 Z3166 127),Z6999,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,(R Z4488 u106 106),Z707,Z707⟩,⟨Z1503,(R Z5461 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6435,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7180 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7576,(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z4786 u72 72),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R u100 Z1854 100),(R (R Z5869 u112 112) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2787 102),Z6683,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3879,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R Z4939 u76 76),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2137,Z6087,Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z6828,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R Z5180 u120 120),Z1388,Z1388⟩,⟨Z2326,(R Z6216 u82 82),Z2326,Z2326⟩,⟨Z3208,(R Z7051 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4624 u103 103) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1530,(R Z5660 u120 120),Z1530,Z1530⟩,⟨(R u113 Z2539 113),Z6492,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,(R Z7222 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7640,(R u65 Z62 65)⟩,⟨Z1058,(R (R Z4810 u72 72) u120 120),Z1058,Z1058⟩,⟨(R Z1894 u38 38),(R Z5962 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2874 24),Z6720,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3988 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R Z5000 u76 76),Z1235,Z1235⟩,⟨Z2153,Z6123,Z2153,Z2153⟩,⟨Z3105,Z6877,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z621 15),(R Z4302 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1407 26),Z5368,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2361,Z6244,Z2361,Z2361⟩,⟨Z3229,Z7112,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z749 79),(R Z4665 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5735 u106 106) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6539,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z7243 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7720,(R u65 Z118 65)⟩,⟨(R u24 Z1087 24),(R Z4857 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6011,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6749 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4040 u72 72) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1293 26),(R (R Z5043 u76 76) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2230,Z6156,Z2230,Z2230⟩,⟨Z3121,(R Z6913 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z669,(R Z4360 u120 120),Z669,Z669⟩,⟨Z1470,Z5406,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6320,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7158,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4710 u112 112) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6583,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,(R Z7278 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7395,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R Z4752 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1789 u36 36),(R (R Z5851 u106 106) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),Z6656,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,Z7804,(R u1 Z213 1)⟩,⟨Z1167,(R (R Z4901 u72 72) u120 120),Z1167,Z1167⟩,⟨Z2107,Z6056,Z2107,Z2107⟩,⟨(R u63 Z3019 63),Z6806,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R (R Z4108 u76 76) u112 112),Z512,Z512⟩,⟨Z1341,(R Z5135 u120 120),Z1341,Z1341⟩,⟨(R Z2266 u36 36),(R Z6196 u82 82),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3186,Z7036,Z3186,Z3186⟩⟩,⟨⟨Z711,(R Z4500 u112 112),Z711,Z711⟩,⟨Z1508,(R Z5492 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z6444,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z7186 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7585,(R u65 Z31 65)⟩,⟨(R u20 Z985 20),(R (R Z4792 u72 72) u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u100 Z1858 100),(R Z5886 u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u102 Z2799 102),Z6691,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3884,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1191 24),(R Z4946 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2141,Z6095,Z2141,Z2141⟩,⟨Z3086,Z6838,Z3086,Z3086⟩⟩,⟨⟨Z576,(R Z4178 u120 120),Z576,Z576⟩,⟨Z1393,(R Z5188 u112 112),Z1393,Z1393⟩,⟨Z2343,(R Z6221 u82 82),Z2343,Z2343⟩,⟨Z3214,Z7069,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4636 u103 103) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1540,(R Z5688 u106 106),Z1540,Z1540⟩,⟨(R u49 Z2543 49),Z6500,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7226 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7651,(R u65 Z70 65)⟩,⟨Z1072,(R (R Z4835 u72 72) u120 120),Z1072,Z1072⟩,⟨(R u102 Z1906 102),Z5972,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),Z6732,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4002 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1274,(R (R Z5009 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2157,Z6131,Z2157,Z2157⟩,⟨Z3109,(R Z6884 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z633 15),Z4312,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1413,Z5372,Z1413,Z1413⟩,⟨(R Z2370 u38 38),Z6256,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),Z7117,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5740 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6551,Z2594,Z2594⟩,⟨Z3458,(R Z7247 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7727,(R u65 Z129 65)⟩,⟨(R u24 Z1091 24),(R (R Z4884 u72 72) u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6018,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u26 Z2969 26),(R Z6754 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),(R (R Z5048 u76 76) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2238,Z6163,Z2238,Z2238⟩,⟨(R u63 Z3127 63),Z6929,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4428,Z689,Z689⟩,⟨Z1481,(R (R Z5412 u112 112) u120 120),Z1481,Z1481⟩,⟨Z2466,Z6343,Z2466,Z2466⟩,⟨(R u127 Z3258 127),Z7162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4718 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,Z6591,Z2658,Z2658⟩,⟨Z3574,(R Z7285 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7433,(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R Z4757 u72 72),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1817 u103 103),Z5856,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2744 113),Z6664,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,Z7834,(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z4910 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z6067,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6818,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4116 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2300,(R Z6203 u82 82),Z2300,Z2300⟩,⟨Z3195,(R Z7041 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z716,Z4512,Z716,Z716⟩,⟨(R u26 Z1513 26),(R Z5507 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7191 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7625,(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z989 20) 24),(R (R Z4796 u72 72) u120 120),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5918,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2815 63),Z6700,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3946 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R Z4950 u76 76),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2145,Z6106,Z2145,Z2145⟩,⟨Z3093,Z6845,Z3093,Z3093⟩⟩,⟨⟨Z585,Z4254,Z585,Z585⟩,⟨(R u26 Z1398 26),Z5316,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2348,(R Z6226 u82 82),Z2348,Z2348⟩,⟨Z3221,Z7095,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),(R Z4650 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1547 u90 90),(R Z5699 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2547 49),Z6519,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,(R Z7233 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,Z7680,(R u1 Z92 1)⟩,⟨(R u24 Z1077 24),(R Z4843 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5988,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2935,Z6738,Z2935,Z2935⟩⟩,⟨⟨Z406,(R (R Z4020 u72 72) u103 103),Z406,Z406⟩,⟨(R Z1283 u90 90),(R (R (R Z5033 u76 76) u103 103) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2192,Z6139,Z2192,Z2192⟩,⟨Z3113,Z6898,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z646 79),Z4326,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5398 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u102 Z2382 102),Z6276,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3243 63),Z7124,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z758,(R Z4684 u120 120),Z758,Z758⟩,⟨Z1645,(R (R Z5747 u112 112) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z7254 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3808,Z7755,Z146⟩,⟨Z1095,(R (R Z4888 u72 72) u106 106),Z1095,Z1095⟩,⟨Z1990,Z6024,Z1990,Z1990⟩,⟨(R u26 Z2981 26),(R Z6761 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4064 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1301 26),(R (R Z5052 u76 76) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2243,(R Z6170 u82 82),Z2243,Z2243⟩,⟨(R u127 Z3151 127),Z6945,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4452,Z693,Z693⟩,⟨Z1494,(R Z5416 u120 120),Z1494,Z1494⟩,⟨Z2477,Z6411,Z2477,Z2477⟩,⟨(R u127 Z3262 127),Z7166,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4728 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5839 u106 106) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),Z6600,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3579,(R Z7289 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7567,(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z4765 u72 72) u120 120),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5863 u112 112) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2768,Z6675,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3874,Z7841,(R u65 Z239 65)⟩,⟨Z1181,(R (R Z4918 u76 76) u120 120),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6079,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6824,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4140,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,(R (R Z5174 u106 106) u112 112),Z1375,Z1375⟩,⟨Z2313,(R Z6212 u82 82),Z2313,Z2313⟩,⟨Z3199,(R Z7047 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z720,(R Z4542 u120 120),Z720,Z720⟩,⟨(R u26 Z1519 26),(R Z5640 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),Z6474,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3322,(R Z7201 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7631,(R u1 Z42 1)⟩,⟨Z1048,(R Z4801 u72 72),Z1048,Z1048⟩,⟨Z1885,Z5955,Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z6708,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3980 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R (R Z4963 u76 76) u120 120),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2149,Z6118,Z2149,Z2149⟩,⟨Z3097,Z6870,Z3097,Z3097⟩⟩,⟨⟨Z589,Z4292,Z589,Z589⟩,⟨(R u20 Z1403 20),Z5352,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2354,(R Z6231 u82 82),Z2354,Z2354⟩,⟨Z3225,Z7104,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4657 u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1552 u90 90),(R (R Z5728 u103 103) u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2551 49),Z6528,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z7237 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z113,Z3759,Z7692,Z113⟩,⟨Z1081,(R (R Z4852 u72 72) u106 106),Z1081,Z1081⟩,⟨(R u102 Z1958 102),Z5999,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),Z6745,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4032 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1289 26),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z3117,(R Z6905 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z657 79),Z4346,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5402 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6292,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),Z7132,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4698 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1656 u88 88),(R Z5751 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),Z6568,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R Z7262 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3823,Z7759,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1122,(R Z4893 u72 72),Z1122,Z1122⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨Z3002,Z6767,Z3002,Z3002⟩⟩,⟨⟨(R u26 Z478 26),(R Z4080 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1305 26),(R Z5056 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2249,(R Z6182 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3162 127),Z6981,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R Z4460 u120 120),Z702,Z702⟩,⟨Z1499,(R Z5447 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6420,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7172,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z917,(R (R Z4736 u72 72) u76 76),Z917,Z917⟩,⟨(R Z1737 u38 38),(R (R Z5843 u106 106) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),Z6612,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z7329,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7351,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4747 u72 72) u76 76) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1786 u36 36),(R (R Z5848 u106 106) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),Z6623,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,Z7767,(R u1 Z207 1)⟩,⟨Z1129,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1129,Z1129⟩,⟨Z2102,Z6040,Z2102,Z2102⟩,⟨(R (R Z3016 u90 90) u106 106),Z6778,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4100 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1310 26),(R Z5099 u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2261,(R Z6192 u82 82),Z2261,Z2261⟩,⟨Z3175,Z7029,Z3175,Z3175⟩⟩,⟨⟨Z708,Z4492,Z708,Z708⟩,⟨Z1504,(R Z5489 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z7183 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7577,(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z4787 u72 72),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u102 Z2789 102),Z6684,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z4940 u76 76),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2138,Z6088,Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z6835,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4174 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1389,(R Z5183 u112 112),Z1389,Z1389⟩,⟨Z2338,(R Z6218 u82 82),Z2338,Z2338⟩,⟨Z3209,(R Z7052 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z727 15),(R Z4628 u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1534,Z5661,Z1534,Z1534⟩,⟨(R u113 Z2540 113),Z6495,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3345,(R Z7223 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7642,(R u65 Z63 65)⟩,⟨Z1064,(R Z4811 u72 72),Z1064,Z1064⟩,⟨(R Z1896 u38 38),(R Z5963 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2880 u40 40),Z6727,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3990 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),(R (R Z5005 u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2154,Z6124,Z2154,Z2154⟩,⟨Z3106,Z6880,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),(R Z4303 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5369 u112 112),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2364,Z6246,Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z7113,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5736 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6540,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7244 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7722,(R u65 Z126 65)⟩,⟨(R u24 Z1088 24),(R Z4858 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6012,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6751 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4044 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1294 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2231,Z6158,Z2231,Z2231⟩,⟨Z3122,(R Z6914 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨Z1478,(R Z5408 u112 112),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4712 u112 112) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5822 u103 103) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3569,(R Z7279 u82 82),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7422,(R u1 Z8 1)⟩,⟨Z969,(R Z4753 u72 72),Z969,Z969⟩,⟨Z1791,(R Z5852 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2738 113),Z6659,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,Z7814,(R u65 Z221 65)⟩,⟨Z1168,(R (R Z4902 u72 72) u120 120),Z1168,Z1168⟩,⟨Z2108,Z6059,Z2108,Z2108⟩,⟨(R u63 Z3023 63),Z6807,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4110 u76 76) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨(R u100 Z2276 100),(R Z6199 u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3189,(R Z7037 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z713,(R Z4502 u120 120),Z713,Z713⟩,⟨Z1510,(R (R Z5503 u112 112) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6446,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7187 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7587,(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R Z4793 u72 72),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1859 100),Z5890,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2801 u120 120),Z6692,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R u24 Z1192 24),(R Z4947 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨Z3088,Z6842,Z3088,Z3088⟩⟩,⟨⟨Z579,(R Z4180 u120 120),Z579,Z579⟩,⟨Z1394,(R Z5189 u112 112),Z1394,Z1394⟩,⟨Z2344,(R Z6222 u82 82),Z2344,Z2344⟩,⟨Z3216,Z7070,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4640 u103 103) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1541,(R (R Z5689 u106 106) u112 112),Z1541,Z1541⟩,⟨(R u49 Z2544 49),Z6504,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z7227 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,Z7673,(R Z87 u82 82)⟩,⟨Z1074,(R Z4836 u72 72),Z1074,Z1074⟩,⟨(R Z1923 u103 103),Z5980,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2926 49),Z6735,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z364,(R Z4004 u72 72),Z364,Z364⟩,⟨Z1277,(R Z5010 u76 76),Z1277,Z1277⟩,⟨Z2159,Z6132,Z2159,Z2159⟩,⟨Z3110,Z6886,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),Z4318,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u20 Z1414 20),(R (R Z5393 u103 103) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2371,Z6260,Z2371,Z2371⟩,⟨(R u63 Z3239 63),Z7120,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4678 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,(R Z5743 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z6552,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,(R Z7251 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7729,(R u65 Z130 65)⟩,⟨(R u24 Z1092 24),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z1970 102),Z6019,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2977,(R Z6755 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),(R Z4058 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),(R Z5049 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2240,Z6164,Z2240,Z2240⟩,⟨(R u63 Z3128 63),Z6930,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,(R Z4440 u103 103),Z690,Z690⟩,⟨Z1482,(R Z5413 u112 112),Z1482,Z1482⟩,⟨Z2467,Z6402,Z2467,Z2467⟩,⟨(R u127 Z3259 127),Z7163,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5833 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2665 20),Z6592,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3575,(R Z7286 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z7481,(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R (R Z4761 u72 72) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5857 u112 112) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2745 113),Z6667,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,Z7836,(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R (R Z4914 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6068,Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6819,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4120 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1366,(R (R Z5168 u103 103) u112 112),Z1366,Z1366⟩,⟨Z2301,(R Z6204 u82 82),Z2301,Z2301⟩,⟨Z3196,(R Z7042 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z717,(R Z4526 u106 106),Z717,Z717⟩,⟨Z1516,(R Z5601 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6460,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z7197 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,Z7626,(R u1 Z39 1)⟩,⟨(R u20 Z990 20),(R Z4797 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1864 100),Z5922,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2820 63),Z6703,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3958 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1196 24),(R Z4951 u76 76),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2146,Z6107,Z2146,Z2146⟩,⟨Z3094,Z6847,Z3094,Z3094⟩⟩,⟨⟨Z586,Z4264,Z586,Z586⟩,⟨Z1400,(R Z5324 u120 120),Z1400,Z1400⟩,⟨Z2349,(R Z6227 u82 82),Z2349,Z2349⟩,⟨Z3222,Z7096,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R Z4652 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1548 u90 90),(R Z5703 u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2548 49),Z6520,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z7234 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,Z7681,(R u1 Z101 1)⟩,⟨(R u24 Z1078 24),(R (R Z4846 u72 72) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5991,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2940 113),Z6742,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4024 u72 72) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1285 u90 90),(R (R Z5036 u76 76) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2193,Z6140,Z2193,Z2193⟩,⟨Z3114,Z6899,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z647 79),(R Z4340 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5399 u106 106) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2383 102),Z6280,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3247 63),Z7125,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4686,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1653 u88 88),(R Z5748 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),Z6560,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z7255 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3810,Z7756,(R u20 Z155 20)⟩,⟨Z1096,(R (R Z4890 u72 72) u112 112),Z1096,Z1096⟩,⟨(R Z1999 u40 40),Z6025,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u26 Z2984 26),(R Z6762 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z472,(R Z4072 u76 76),Z472,Z472⟩,⟨(R u26 Z1302 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2245,(R Z6172 u82 82),Z2245,Z2245⟩,⟨(R u127 Z3152 127),Z6959,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,(R Z4454 u112 112),Z694,Z694⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨(R Z2478 u40 40),Z6412,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),Z7167,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4732,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5840 u106 106) u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6607,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3589,(R Z7290 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7568,(R u65 Z23 65)⟩,⟨(R u20 Z978 20),(R Z4766 u72 72),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5864 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2774 u38 38),Z6676,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3875,Z7845,Z244⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z4919 u76 76),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R Z2133 u106 106),Z6080,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6825,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4144,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1376,(R (R Z5175 u106 106) u120 120),Z1376,Z1376⟩,⟨Z2317,(R Z6213 u82 82),Z2317,Z2317⟩,⟨Z3200,(R Z7048 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z721,(R Z4544 u120 120),Z721,Z721⟩,⟨Z1520,(R Z5643 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6476,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7215 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7632,(R u1 Z43 1)⟩,⟨Z1051,(R Z4802 u72 72),Z1051,Z1051⟩,⟨Z1886,Z5956,Z1886,Z1886⟩,⟨(R (R Z2855 u103 103) u120 120),Z6713,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3985 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z4980 u76 76),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2150,Z6119,Z2150,Z2150⟩,⟨Z3099,Z6873,Z3099,Z3099⟩⟩,⟨⟨Z590,Z4296,Z590,Z590⟩,⟨Z1404,(R Z5360 u120 120),Z1404,Z1404⟩,⟨Z2355,(R Z6232 u82 82),Z2355,Z2355⟩,⟨Z3226,Z7106,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4660 u106 106) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5732 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z6532,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3436,(R Z7238 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7693,(R u65 Z115 65)⟩,⟨Z1082,(R Z4853 u72 72),Z1082,Z1082⟩,⟨(R u102 Z1959 102),Z6000,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),Z6746,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4034 u72 72) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1290 26),(R (R Z5040 u76 76) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2212,Z6151,Z2212,Z2212⟩,⟨Z3118,(R Z6906 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7133,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4700 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1657 u88 88),(R (R Z5817 u103 103) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6571,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7263 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z7762,Z194⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4894 u72 72) u112 112),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2084,(R Z6034 u82 82),Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z6768,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z481,(R (R Z4092 u76 76) u103 103),Z481,Z481⟩,⟨(R u26 Z1306 26),Z5075,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2252,(R Z6184 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3163 127),Z6989,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4464,Z703,Z703⟩,⟨Z1500,(R Z5451 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7176 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4738 u72 72) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5844 u106 106) u120 120),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,Z7331,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7359,(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4748 u72 72) u76 76) u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1787 u36 36),(R (R Z5849 u106 106) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),Z6624,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3848,Z7793,(R u1 Z211 1)⟩,⟨(R u24 Z1130 24),(R (R Z4899 u72 72) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2104,Z6051,Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u106 106),Z6781,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4104 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1311 26),Z5127,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2263 u36 36),(R Z6194 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3177,Z7031,Z3177,Z3177⟩⟩,⟨⟨Z709,Z4496,Z709,Z709⟩,⟨(R u26 Z1506 26),(R (R Z5490 u106 106) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z6438,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7184 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,Z7583,(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4788 u72 72),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5871 u112 112),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u102 Z2796 102),Z6686,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3881,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z4941 u76 76),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2139,Z6091,Z2139,Z2139⟩,⟨Z3071,Z6836,Z3071,Z3071⟩⟩,⟨⟨Z569,(R Z4175 u112 112),Z569,Z569⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨Z2339,(R Z6219 u82 82),Z2339,Z2339⟩,⟨Z3210,Z7055,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),(R Z4632 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1535,Z5662,Z1535,Z1535⟩,⟨Z2541,Z6496,Z2541,Z2541⟩,⟨Z3352,(R Z7224 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,Z7646,(R u65 Z65 65)⟩,⟨Z1070,(R Z4812 u72 72),Z1070,Z1070⟩,⟨Z1897,(R Z5964 u82 82),Z1897,Z1897⟩,⟨Z2912,Z6729,Z2912,Z2912⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3992 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1239 26),(R Z5006 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2155,Z6127,Z2155,Z2155⟩,⟨Z3107,Z6881,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z630 15),(R Z4304 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z5370 u120 120),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2367,Z6248,Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z7115,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4669 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6547,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,(R Z7245 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7723,(R u65 Z127 65)⟩,⟨(R u24 Z1089 24),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6015,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2961,(R Z6752 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4046 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1295 26),(R Z5045 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2236,Z6159,Z2236,Z2236⟩,⟨Z3123,(R Z6915 u82 82),Z3123,Z3123⟩⟩,⟨⟨Z680,Z4366,Z680,Z680⟩,⟨Z1479,(R Z5409 u120 120),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z7160,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4714 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5824 u103 103) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6587,Z2645,Z2645⟩,⟨Z3570,(R Z7282 u82 82),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7429,(R u1 Z9 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4755 u72 72),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u100 Z1799 100),(R Z5853 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),Z6660,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,Z7817,(R u65 Z225 65)⟩,⟨Z1171,(R Z4903 u72 72),Z1171,Z1171⟩,⟨Z2109,Z6060,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6815,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4112 u76 76) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1362,(R Z5141 u106 106),Z1362,Z1362⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6200 u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3193,(R Z7038 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z714,(R Z4504 u120 120),Z714,Z714⟩,⟨(R u26 Z1511 26),(R Z5504 u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2529 113),Z6448,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7189 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7596,(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z4794 u72 72),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5902,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2806,Z6695,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z283 102),Z3886,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R (R Z4948 u76 76) u112 112),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2143,(R Z6102 u82 82),Z2143,Z2143⟩,⟨Z3091,Z6843,Z3091,Z3091⟩⟩,⟨⟨Z580,Z4184,Z580,Z580⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5190 u120 120),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2345,(R Z6223 u82 82),Z2345,Z2345⟩,⟨Z3218,Z7080,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z735 15),(R Z4648 u103 103),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1542,(R (R Z5690 u106 106) u120 120),Z1542,Z1542⟩,⟨(R u49 Z2545 49),Z6512,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z7228 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7677,Z88⟩,⟨Z1075,(R Z4838 u72 72),Z1075,Z1075⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5982,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2929 49),Z6736,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4006 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1280,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1280,Z1280⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨Z3111,Z6895,Z3111,Z3111⟩⟩,⟨⟨Z643,Z4320,Z643,Z643⟩,⟨Z1427,(R (R Z5394 u103 103) u120 120),Z1427,Z1427⟩,⟨(R Z2373 u38 38),Z6264,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3241 63),Z7122,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4680 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,Z5745,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7252 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7744,Z139⟩,⟨Z1093,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1093,Z1093⟩,⟨(R u102 Z1975 102),Z6020,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2978 26),(R Z6759 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4060 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1299 26),(R Z5050 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2241,Z6166,Z2241,Z2241⟩,⟨(R u63 Z3136 63),Z6934,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z691,(R Z4444 u106 106),Z691,Z691⟩,⟨Z1483,(R Z5414 u112 112),Z1483,Z1483⟩,⟨(R Z2475 u40 40),Z6404,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3260 127),Z7164,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4724 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5834 u103 103) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z6595,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3577,(R Z7287 u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7482,(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z4762 u72 72),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u100 Z1847 100),(R Z5858 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7837,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z4916 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,Z6071,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6821,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4128,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1369,(R Z5172 u106 106),Z1369,Z1369⟩,⟨Z2302,(R Z6210 u82 82),Z2302,Z2302⟩,⟨Z3197,(R Z7043 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z718,(R Z4528 u106 106),Z718,Z718⟩,⟨(R u26 Z1517 26),(R (R Z5628 u103 103) u112 112),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2533 113),Z6464,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7199 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,Z7627,(R u1 Z40 1)⟩,⟨Z1025,(R Z4798 u72 72),Z1025,Z1025⟩,⟨(R u100 Z1868 100),Z5934,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u63 Z2826 63),Z6704,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3976 u72 72) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1197 24),(R Z4955 u76 76),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2147,Z6108,Z2147,Z2147⟩,⟨Z3095,Z6855,Z3095,Z3095⟩⟩,⟨⟨Z587,(R Z4284 u103 103),Z587,Z587⟩,⟨Z1401,Z5346,Z1401,Z1401⟩,⟨Z2351,(R Z6228 u82 82),Z2351,Z2351⟩,⟨Z3223,Z7097,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),(R Z4653 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1549 u90 90),(R Z5704 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),Z6524,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z7235 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7684,(R u1 Z103 1)⟩,⟨(R u24 Z1079 24),(R Z4847 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1955 102),Z5995,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),Z6743,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4028 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R (R Z5037 u76 76) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2203,Z6147,Z2203,Z2203⟩,⟨Z3115,(R Z6901 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z648 79),(R Z4342 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5400 u106 106) u120 120),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2384,Z6284,Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7127,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),(R Z5749 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),Z6563,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R Z7256 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3813,Z7757,(R u20 Z158 20)⟩,⟨Z1110,(R (R Z4891 u72 72) u120 120),Z1110,Z1110⟩,⟨(R Z2001 u40 40),Z6027,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2986,(R Z6763 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u26 Z473 26),(R Z4076 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1303 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2246,(R Z6174 u82 82),Z2246,Z2246⟩,⟨(R u127 Z3153 127),Z6977,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,(R Z4456 u112 112),Z695,Z695⟩,⟨Z1496,(R Z5436 u106 106),Z1496,Z1496⟩,⟨(R Z2479 u40 40),Z6415,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3264,Z7169,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4733 u72 72) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5841 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,⟨Z3591,(R Z7291 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7573,(R u65 Z24 65)⟩,⟨(R u20 Z979 20),(R Z4767 u72 72),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u100 Z1852 100),(R Z5865 u112 112),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2776 u38 38),Z6679,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3876,Z7848,Z247⟩,⟨(R u24 Z1185 24),(R Z4920 u76 76),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2134 u106 106),Z6083,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6826,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4164 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R Z5176 u106 106),Z1381,Z1381⟩,⟨Z2318,(R Z6214 u82 82),Z2318,Z2318⟩,⟨Z3201,(R Z7049 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z722,Z4548,Z722,Z722⟩,⟨Z1528,(R Z5650 u120 120),Z1528,Z1528⟩,⟨(R u113 Z2537 113),Z6484,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z7216 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7633,(R u1 Z44 1)⟩,⟨Z1052,(R (R Z4806 u72 72) u106 106),Z1052,Z1052⟩,⟨(R Z1892 u38 38),Z5959,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,(R Z6714 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),(R Z3986 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R (R Z4988 u76 76) u120 120),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨Z3100,Z6875,Z3100,Z3100⟩⟩,⟨⟨Z591,(R Z4299 u112 112),Z591,Z591⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5361,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2358,Z6236,Z2358,Z2358⟩,⟨Z3227,Z7107,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4661 u106 106) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,(R Z7239 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7694,(R u65 Z116 65)⟩,⟨Z1083,(R (R Z4855 u72 72) u112 112),Z1083,Z1083⟩,⟨(R u102 Z1960 102),Z6007,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),Z6747,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4036 u72 72) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),(R (R Z5041 u76 76) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2217,Z6152,Z2217,Z2217⟩,⟨Z3119,(R Z6907 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),(R Z4356 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R Z5404 u112 112),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6304,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7134,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4704,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1659,(R (R Z5818 u103 103) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6572,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3563,(R Z7269 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,Z7763,(R u1 Z200 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4895 u72 72) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2089,(R Z6035 u82 82),Z2089,Z2089⟩,⟨(R Z3013 u90 90),Z6774,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4093 u76 76) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1307 26),(R Z5081 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2254,(R Z6186 u82 82),Z2254,Z2254⟩,⟨(R u127 Z3164 127),Z6990,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4468,Z704,Z704⟩,⟨(R u26 Z1501 26),(R Z5457 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2514 49),Z6430,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7177 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z943,(R (R Z4740 u72 72) u76 76),Z943,Z943⟩,⟨Z1765,(R Z5845 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z6616,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3613,Z7338,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7389,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z4749 u72 72) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1788 u36 36),(R (R Z5850 u106 106) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),Z6628,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,Z7796,(R u1 Z212 1)⟩,⟨Z1141,(R (R Z4900 u72 72) u112 112),Z1141,Z1141⟩,⟨Z2105,Z6052,Z2105,Z2105⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4106 u76 76) u112 112),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1314 26),(R Z5134 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2264 u36 36),(R Z6195 u82 82),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3185,Z7034,Z3185,Z3185⟩⟩,⟨⟨Z710,(R Z4498 u112 112),Z710,Z710⟩,⟨(R u26 Z1507 26),(R (R Z5491 u106 106) u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),Z6440,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7185 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z7584,(R u65 Z30 65)⟩,⟨(R u20 Z984 20),(R (R Z4791 u72 72) u103 103),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5872 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u102 Z2798 102),Z6688,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3883,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1190 24),(R (R Z4945 u76 76) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2140,Z6092,Z2140,Z2140⟩,⟨Z3085,Z6837,Z3085,Z3085⟩⟩,⟨⟨Z573,(R Z4176 u112 112),Z573,Z573⟩,⟨Z1392,(R (R Z5187 u112 112) u120 120),Z1392,Z1392⟩,⟨Z2342,(R Z6220 u82 82),Z2342,Z2342⟩,⟨Z3212,Z7065,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4634 u103 103) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1536,(R (R Z5683 u103 103) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2542 49),Z6499,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R Z7225 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,Z7647,(R u65 Z66 65)⟩,⟨Z1071,(R (R Z4831 u72 72) u106 106),Z1071,Z1071⟩,⟨(R u102 Z1905 102),Z5968,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R Z6731 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4000 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1273,(R (R Z5008 u76 76) u112 112),Z1273,Z1273⟩,⟨Z2156,Z6128,Z2156,Z2156⟩,⟨Z3108,Z6882,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z632 15),Z4308,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u26 Z1410 26),Z5371,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2369 u38 38),Z6252,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),Z7116,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4672 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5739 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),Z6548,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,(R Z7246 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7726,(R u65 Z128 65)⟩,⟨(R u24 Z1090 24),(R (R Z4883 u72 72) u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6016,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2965,(R Z6753 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4048 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1296 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2237,Z6160,Z2237,Z2237⟩,⟨Z3124,(R Z6916 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z688,Z4424,Z688,Z688⟩,⟨Z1480,Z5411,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6340,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7161,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4716 u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5828 u103 103) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3572,(R Z7284 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7432,(R u1 Z12 1)⟩,⟨(R u20 Z972 20),(R Z4756 u72 72),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z1800 100),Z5855,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),Z6663,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,Z7833,(R u65 Z226 65)⟩,⟨Z1174,(R Z4909 u76 76),Z1174,Z1174⟩,⟨Z2121,Z6063,Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6817,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4114 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1363,(R Z5145 u120 120),Z1363,Z1363⟩,⟨Z2295,(R Z6202 u82 82),Z2295,Z2295⟩,⟨Z3194,(R Z7040 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z715,Z4508,Z715,Z715⟩,⟨(R u26 Z1512 26),(R Z5506 u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2530 113),Z6452,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z7190 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7624,Z35⟩,⟨(R u24 (R u20 Z988 20) 24),(R (R Z4795 u72 72) u112 112),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5910,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2814 63),Z6696,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3902,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 (R u20 Z1194 20) 24),(R (R Z4949 u76 76) u120 120),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2144,(R Z6104 u82 82),Z2144,Z2144⟩,⟨Z3092,Z6844,Z3092,Z3092⟩⟩,⟨⟨Z581,Z4188,Z581,Z581⟩,⟨(R u26 Z1397 26),(R Z5191 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2347,(R Z6224 u82 82),Z2347,Z2347⟩,⟨Z3220,Z7081,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z737 15),(R Z4649 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1546,(R Z5698 u112 112),Z1546,Z1546⟩,⟨(R u49 Z2546 49),Z6516,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7232 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,Z7679,(R u1 Z91 1)⟩,⟨Z1076,(R (R Z4842 u72 72) u106 106),Z1076,Z1076⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5984,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4008 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1282 u90 90),(R (R (R Z5032 u76 76) u103 103) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,Z6136,Z2191,Z2191⟩,⟨Z3112,Z6897,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z645 79),Z4322,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5397 u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2374 u38 38),Z6272,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3242 63),Z7123,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4681 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1644,Z5746,Z1644,Z1644⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z7253 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7754,Z141⟩,⟨Z1094,(R (R Z4887 u72 72) u106 106),Z1094,Z1094⟩,⟨Z1989,Z6023,Z1989,Z1989⟩,⟨Z2979,(R Z6760 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z459,(R Z4062 u76 76),Z459,Z459⟩,⟨(R u26 Z1300 26),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨(R u63 Z3140 63),Z6944,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,Z4448,Z692,Z692⟩,⟨Z1490,(R Z5415 u120 120),Z1490,Z1490⟩,⟨(R Z2476 u40 40),Z6408,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3261 127),Z7165,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4726 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5838 u106 106),Z1712,Z1712⟩,⟨(R u100 Z2681 100),Z6596,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3578,(R Z7288 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7485,(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z4764 u72 72) u112 112),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5859 u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2753,Z6672,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3873,Z7839,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z4917 u76 76) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2130 u106 106),Z6072,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6823,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R Z5173 u106 106),Z1371,Z1371⟩,⟨Z2312,(R Z6211 u82 82),Z2312,Z2312⟩,⟨Z3198,(R Z7045 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z719,(R Z4539 u112 112),Z719,Z719⟩,⟨(R u26 Z1518 26),(R (R Z5634 u106 106) u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2534 113),Z6472,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R Z7200 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,Z7629,(R u1 Z41 1)⟩,⟨Z1046,(R Z4800 u72 72),Z1046,Z1046⟩,⟨Z1871,Z5942,Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6707,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3978 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1198 24),(R (R Z4959 u76 76) u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2148,Z6112,Z2148,Z2148⟩,⟨Z3096,Z6862,Z3096,Z3096⟩⟩,⟨⟨Z588,(R Z4288 u106 106),Z588,Z588⟩,⟨(R u20 Z1402 20),(R Z5349 u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2352,(R Z6230 u82 82),Z2352,Z2352⟩,⟨Z3224,Z7102,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),(R Z4656 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1551 u90 90),(R Z5705 u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2550 49),Z6527,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,(R Z7236 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7691,(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),(R Z4848 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1957 102),Z5996,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2946 113),Z6744,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4030 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1287,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1287,Z1287⟩,⟨Z2204,Z6148,Z2204,Z2204⟩,⟨Z3116,(R Z6902 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z656 79),(R Z4344 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5401 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u102 Z2394 102),Z6290,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4696 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1655,(R Z5750 u120 120),Z1655,Z1655⟩,⟨(R u113 Z2623 113),Z6564,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7260 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3816,Z7758,(R Z163 u36 36)⟩,⟨Z1111,(R Z4892 u72 72),Z1111,Z1111⟩,⟨(R Z2002 u40 40),Z6028,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,Z6766,Z2992,Z2992⟩⟩,⟨⟨(R u26 Z475 26),(R Z4078 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1304 26),(R (R Z5055 u76 76) u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2248,(R Z6176 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3154 127),Z6980,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,(R Z4458 u120 120),Z697,Z697⟩,⟨Z1497,(R Z5440 u120 120),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z7171,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z4735 u72 72) u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1736 u36 36),(R Z5842 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2705 49),Z6611,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3593,(R Z7292 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,Z7574,(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R Z4784 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1853 100),(R Z5867 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2778 u38 38),Z6680,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3878,Z7850,Z261⟩,⟨(R u24 Z1186 24),(R Z4937 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2135,Z6084,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6827,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4168,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R Z5177 u106 106),Z1382,Z1382⟩,⟨Z2319,(R Z6215 u82 82),Z2319,Z2319⟩,⟨Z3203,(R Z7050 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z723,(R (R Z4621 u103 103) u106 106),Z723,Z723⟩,⟨Z1529,(R Z5656 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z6488,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z7217 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7638,(R u1 Z45 1)⟩,⟨Z1053,(R (R Z4809 u72 72) u112 112),Z1053,Z1053⟩,⟨(R Z1893 u38 38),Z5960,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2872 24),Z6719,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3987 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R (R Z4995 u76 76) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2152,Z6122,Z2152,Z2152⟩,⟨Z3101,Z6876,Z3101,Z3101⟩⟩,⟨⟨Z618,(R Z4301 u120 120),Z618,Z618⟩,⟨(R u26 Z1406 26),(R Z5366 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2360,Z6242,Z2360,Z2360⟩,⟨Z3228,Z7108,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4664 u106 106) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5734 u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,(R Z7240 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7696,(R u65 Z117 65)⟩,⟨Z1086,(R (R Z4856 u72 72) u120 120),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6008,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6748 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4038 u72 72) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1292 26),(R Z5042 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2219,Z6155,Z2219,Z2219⟩,⟨Z3120,(R Z6912 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z660 79),(R Z4358 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1469,(R Z5405 u120 120),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6315,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4708,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6579,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3564,(R Z7270 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,Z7765,(R u1 Z201 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4896 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2095,(R Z6036 u82 82),Z2095,Z2095⟩,⟨(R (R Z3014 u90 90) u106 106),Z6776,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4096 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1308 26),Z5083,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2255,(R Z6188 u82 82),Z2255,Z2255⟩,⟨(R u127 Z3165 127),Z6991,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,(R Z4484 u103 103),Z705,Z705⟩,⟨Z1502,(R Z5460 u112 112),Z1502,Z1502⟩,⟨(R u49 Z2515 49),Z6432,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7178 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z960,(R (R (R Z4744 u72 72) u76 76) u106 106),Z960,Z960⟩,⟨Z1782,(R Z5846 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2719 49),Z6619,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z7340,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27956 ok27956)
