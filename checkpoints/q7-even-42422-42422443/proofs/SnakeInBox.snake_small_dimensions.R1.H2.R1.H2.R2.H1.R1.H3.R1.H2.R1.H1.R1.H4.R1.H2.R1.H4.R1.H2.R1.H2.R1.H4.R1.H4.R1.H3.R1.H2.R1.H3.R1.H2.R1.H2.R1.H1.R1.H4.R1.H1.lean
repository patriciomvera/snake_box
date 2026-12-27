import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s35696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657838145) (lf 105014501244966) (lf 57349)) (node (lf 1351139265865949220) (lf 107215269134376) (lf 891802890870751252) (lf 1351139265865949220)) (node (lf 58829979639883) (lf 138546787287056) (lf 9003056040948131495986) (lf 58829979639883)) (node (lf 132506789388489) (lf 1080963973643927606) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885902347) (lf 3391789) (lf 108858027065404) (lf 2885902347)) (node (lf 33538661834773) (lf 1116991674574110772) (lf 945864778902454292) (lf 33538661834773)) (node (lf 1089990970752647314) (lf 109956800512040) (lf 909834882774548548) (lf 1089990970752647314)) (node (lf 16040943791) (lf 8855446067257749012544) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416376969) (lf 3490127) (lf 115461539430482) (lf 12416376969)) (node (lf 136901614297269) (lf 1008916280780783688) (lf 7453367401470543560740) (lf 136901614297269)) (node (lf 138003407855771) (lf 94563637755948) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641205941) (lf 1117015860944044116) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1026919682631049378) (lf 3252619) (lf 7453232278088559411208) (lf 1026919682631049378)) (node (lf 1728707) (lf 105557411561488) (lf 7231925411090868355114) (lf 1728707)) (node (lf 1990851) (lf 7379562419573154644020) (lf 1990851) (lf 1990851)) (node (lf 16846250203) (lf 122609103093780) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335431) (lf 3285391) (lf 882810541734133802) (lf 1335431)) (node (lf 11745452199) (lf 783720904101576748) (lf 1062940778772611092) (lf 11745452199)) (node (lf 59928551710789) (lf 963864884028997672) (lf 909828285704781880) (lf 59928551710789)) (node (lf 15906726091) (lf 102260219150394) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973575) (lf 3424567) (lf 1004411581708681284) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 963877534855512118) (lf 127550328864788) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 131948912214056) (lf 9003056050843736145988) (lf 48933972254741)) (node (lf 1974511) (lf 981894675970031688) (lf 1974511) (lf 1974511))) (node (node (lf 12550627467) (lf 3342681) (lf 129755190755416) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 131954482479180) (lf 8117513238520078680100) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 8265123224305089069100) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130791) (lf 738665112055087112) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981531652258) (lf 3383707) (lf 7748434226463977652232) (lf 1035927981531652258)) (node (lf 56630687899719) (lf 95663149137936) (lf 1098971775351881770) (lf 56630687899719)) (node (lf 16443580645) (lf 9298059832039456702516) (lf 16443580645) (lf 16443580645)) (node (lf 114852675792889672658288700) (lf 134155384815636) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 882803389875388466) (lf 11074084997)) (node (lf 16107700396) (lf 878300895061114926) (lf 945853783786012692) (lf 16107700396)) (node (lf 16040714439) (lf 927840484519739432) (lf 891820483057057852) (lf 16040714439)) (node (lf 62129722466349) (lf 8043681241621995257920) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3473729) (lf 1062957271447494724) (lf 1204243)) (node (lf 65424633258023) (lf 1008908582051905594) (lf 8560036937906308562980) (lf 65424633258023)) (node (lf 999917328870719638) (lf 6641611587432091074604) (lf 8560280153176907939914) (lf 999917328870719638)) (node (lf 7718199347) (lf 113255335444556) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269903) (lf 3490145) (lf 1099005867393450088) (lf 1269903)) (node (lf 68723839311925) (lf 117660831105108) (lf 7231889380094826070054) (lf 68723839311925)) (node (lf 1827031) (lf 7379562416274619760686) (lf 1827031) (lf 1827031)) (node (lf 113643749955258445950943320) (lf 945860934235734024) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10920940896786378424328) (lf 100066497314832) (lf 1098953083654209544) (lf 10920940896786378424328)) (node (lf 8486466157489704943750) (lf 1135007169977434128) (lf 9003056036550084984874) (lf 8486466157489704943750)) (node (lf 7449927719) (lf 1116991671688134708) (lf 7449927719) (lf 7449927719)) (node (lf 1056887) (lf 1004411579561197604) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 882810542673657912) (lf 13355901063)) (node (lf 133602945179827) (lf 1135002774548742190) (lf 108856349261844) (lf 133602945179827)) (node (lf 63228026200147) (lf 864793387331960872) (lf 127550328864828) (lf 63228026200147)) (node (lf 9298240007368016167084) (lf 9298086860234290741312) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981059645083369476) (lf 3424585) (lf 1062958376529264710) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 981890282822516800) (lf 8707664933691781955620) (lf 9076653869361651925142)) (node (lf 12691900407449987498068) (lf 9297969755648862617644) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727597867093) (lf 981897974504915022) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 3309933) (lf 6272631650169745866760) (lf 1368227)) (node (lf 1581121) (lf 1008926174237950042) (lf 91265371176998) (lf 1581121)) (node (lf 942187) (lf 819754093865517108) (lf 942187) (lf 942187)) (node (lf 1121531563521933496) (lf 105014769303572) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 129205167038635) (lf 123156241842192) (lf 9002920909869565952008) (lf 129205167038635)) (node (lf 13490512069) (lf 109956800512016) (lf 9002893911361545863218) (lf 13490512069)) (node (lf 66527500755017) (lf 864791189114060854) (lf 66527500755017) (lf 66527500755017)) (node (lf 2056383) (lf 1098968476817285156) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 548869) (lf 17249050817) (lf 1004423674323501094) (lf 548869)) (node (lf 11611234469) (lf 113260637044776) (lf 990882084149297172) (lf 11611234469)) (node (lf 99739700883462732043010058) (lf 1135026961187029008) (lf 1062950674377441336) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 7379562422871689527354) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1400971) (lf 3457327) (lf 122609640030268) (lf 1400971)) (node (lf 64324987412501) (lf 1135006070465912884) (lf 945866977925742612) (lf 64324987412501)) (node (lf 64327403610195) (lf 1117002666804314152) (lf 945863679793578052) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 9298239982621621616704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12349259912) (lf 3277139) (lf 1004423677276291154) (lf 12349259912)) (node (lf 12953526453) (lf 1135017070347386952) (lf 8560172045895129923620) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 1116987273641558060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1135043461982863540) (lf 9150593984532266614870) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1368103) (lf 3424633) (lf 8560036922513145774088) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 123151745089552) (lf 8117369126630537445418) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7896071253637961613364) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 12818513940) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1004411579963850794) (lf 1597579)) (node (lf 16040452263) (lf 837764093187670060) (lf 93462515236884) (lf 16040452263)) (node (lf 1495245658989871172) (lf 1116987273641295912) (lf 945857082723811384) (lf 1495245658989871172)) (node (lf 16846250187) (lf 1008908577555513402) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3359035) (lf 945863686705791044) (lf 11745222795)) (node (lf 134702322573477) (lf 1080963977066709046) (lf 1062970465587003412) (lf 134702322573477)) (node (lf 64327672045589) (lf 1080981565829988392) (lf 990900775847395398) (lf 64327672045589)) (node (lf 17248952557) (lf 8043744296414825070664) (lf 17248952557) (lf 17248952557))) (node (node (lf 1802394) (lf 3490139) (lf 134155384815704) (lf 1802394)) (node (lf 855786745484361882) (lf 138549404860492) (lf 990882084149723172) (lf 855786745484361882)) (node (lf 139103322218715) (lf 9150666019036560490540) (lf 139103322218715) (lf 139103322218715)) (node (lf 16577880247) (lf 860285394489851912) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174565) (lf 3506559) (lf 8707664918298619166728) (lf 31338833174565)) (node (lf 98530627489893313900199942) (lf 98961147199504) (lf 8560172049193664806954) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 1008905279020564532) (lf 15906676933) (lf 15906676933)) (node (lf 139105067245805) (lf 1004396186398179364) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 909832140035276850) (lf 13221798021)) (node (lf 32439150206995) (lf 878307492130979886) (lf 1098976173398310932) (lf 32439150206995)) (node (lf 15101190345) (lf 1008905279020367912) (lf 1044942872669356092) (lf 15101190345)) (node (lf 110016824881924623630630988) (lf 9298059838636526469184) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570453523) (lf 3178821) (lf 1099000917779185732) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1135009371618508858) (lf 765702100633337892) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 6715425585324827770924) (lf 1044950569250914386) (lf 53332287348821)) (node (lf 16443662547) (lf 119852807913548) (lf 16443662547) (lf 16443662547))) (node (node (lf 1564823) (lf 3195235) (lf 738665108095533064) (lf 1564823)) (node (lf 95509714830349899919687724) (lf 123151745450051) (lf 6789203551122010554406) (lf 95509714830349899919687724)) (node (lf 12986944728738600517664) (lf 95663149383726) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 113643749955258445145505848) (lf 990866691188293640) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 58827831877675) (lf 105564055535632) (lf 882780299661443080) (lf 58827831877675)) (node (lf 40136939708425) (lf 1008908577555300368) (lf 9002839868166017318962) (lf 40136939708425)) (node (lf 16577798375) (lf 9150548929844295155764) (lf 16577798375) (lf 16577798375)) (node (lf 1007727) (lf 1004418176631062564) (lf 1007727) (lf 1007727)))) (node (node (node (lf 22541129293831) (lf 3326247) (lf 1004411580903374904) (lf 22541129293831)) (node (lf 133603213598867) (lf 900827139937992756) (lf 120952453562388) (lf 133603213598867)) (node (lf 50033618214931) (lf 900825483422728232) (lf 1062970465587003452) (lf 50033618214931)) (node (lf 1135039063399366828) (lf 1080969471202066496) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3691175955) (lf 3244363) (lf 1099000917913403462) (lf 3691175955)) (node (lf 35737953558581) (lf 1080969474624847936) (lf 828752497295687716) (lf 35737953558581)) (node (lf 51133398278219) (lf 8264961094718503436332) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329169461) (lf 8265105228598277226574) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 3441009) (lf 7231862342004387381256) (lf 29140078370853)) (node (lf 11806492703664705601568) (lf 1135026963804553306) (lf 7748515307749944885286) (lf 11806492703664705601568)) (node (lf 1892581) (lf 9150404814656219037748) (lf 1892581) (lf 1892581)) (node (lf 8389615731) (lf 122607492284436) (lf 8389615731) (lf 8389615731))) (node (node (lf 129204361715851) (lf 138549404860432) (lf 1062924286098604040) (lf 129204361715851)) (node (lf 128106595147913) (lf 5637767184) (lf 909824987169898546) (lf 128106595147913)) (node (lf 66528037642281) (lf 8043645207327418089526) (lf 66528037642281) (lf 66528037642281)) (node (lf 1958079) (lf 801731999512805414) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 1062972118746890278) (lf 77978150488493595035746308)) (node (lf 15906218149) (lf 123156241842216) (lf 765703198936973332) (lf 15906218149)) (node (lf 129207314800843) (lf 783720896249823272) (lf 7748515317645549535288) (lf 129207314800843)) (node (lf 1117024664621449416) (lf 7896071256936496496698) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11476885643) (lf 3227955) (lf 127556167467068) (lf 11476885643)) (node (lf 31339638464533) (lf 878307492667850806) (lf 1062960569982205972) (lf 31339638464533)) (node (lf 51132995624981) (lf 123151745384488) (lf 9002956971651933814852) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 963880277192048712) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6107127819) (lf 3424597) (lf 1062964973599031378) (lf 6107127819)) (node (lf 1116998273120780468) (lf 13086916684) (lf 8560181053094384680996) (lf 1116998273120780468)) (node (lf 53332555817045) (lf 963864884029325356) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023543) (lf 9150666047623862812768) (lf 2023543) (lf 2023543))) (node (node (lf 30239724199943) (lf 3539321) (lf 7231889363602151653384) (lf 30239724199943)) (node (lf 125357748953282) (lf 810742494416699408) (lf 7231952432688632627242) (lf 125357748953282)) (node (lf 7047258149) (lf 9150449850652492824628) (lf 7047258149) (lf 7047258149)) (node (lf 68727732019261) (lf 120952655151124) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1089541) (lf 3211529) (lf 990896932791222314) (lf 1089541)) (node (lf 12953444525) (lf 107213927055404) (lf 1044928579017981972) (lf 12953444525)) (node (lf 61028197556295) (lf 1008901980485435432) (lf 1062950674377670712) (lf 61028197556295)) (node (lf 1941613) (lf 9150566947541339553850) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3522875) (lf 107764958036036) (lf 13892968591)) (node (lf 134152768102578) (lf 878307492936286266) (lf 1099008059235991572) (lf 134152768102578)) (node (lf 1761367) (lf 1080983764853276712) (lf 8560280150977884684358) (lf 1761367)) (node (lf 2105585) (lf 9298122893429356281928) (lf 2105585) (lf 2105585))) (node (node (lf 778273) (lf 3277149) (lf 1062970465587028060) (lf 778273)) (node (lf 9224227823600260169882) (lf 963883583041880142) (lf 8560280132286187012132) (lf 9224227823600260169882)) (node (lf 138553499295962) (lf 6862999539014284247086) (lf 138553499295962) (lf 138553499295962)) (node (lf 9150697582724241866934) (lf 882810539452432392) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 57728185999399) (lf 113262784528419) (lf 882780298319200264) (lf 57728185999399)) (node (lf 118211393167559) (lf 981883680853491728) (lf 8707755008982864412714) (lf 118211393167559)) (node (lf 15369543845) (lf 8043708256622689763380) (lf 15369543845) (lf 15369543845)) (node (lf 139104664527069) (lf 1004403882979688484) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 122607492595762) (lf 4765048839)) (node (lf 63225610002451) (lf 927837191689322542) (lf 909828284765110292) (lf 63225610002451)) (node (lf 15034073288) (lf 864791188308672552) (lf 1044943972181000252) (lf 15034073288)) (node (lf 110016824868412175078228012) (lf 1008911876090331200) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013756563) (lf 3293509) (lf 945864779774967878) (lf 12013756563)) (node (lf 101717107859607) (lf 105564055633984) (lf 8560054952304818077732) (lf 101717107859607)) (node (lf 66526963769431) (lf 810742496027377708) (lf 9003074072938827055186) (lf 66526963769431)) (node (lf 16846315731) (lf 138546787287116) (lf 16846315731) (lf 16846315731))) (node (node (lf 6509830161) (lf 3342691) (lf 74770817384456) (lf 6509830161)) (node (lf 532543) (lf 138549404860500) (lf 801731999043043366) (lf 532543)) (node (lf 17248821469) (lf 1008901980485746734) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456441) (lf 1062924286098661384) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 90068884532267570048622626) (lf 13086851088) (lf 9002893888271801679880) (lf 90068884532267570048622626)) (node (lf 57730333745221) (lf 927847081589604368) (lf 990889780730888242) (lf 57730333745221)) (node (lf 16040911015) (lf 8855446060660679245876) (lf 16040911015) (lf 16040911015)) (node (lf 2105595) (lf 990896932388569124) (lf 2105595) (lf 2105595)))) (node (node (node (lf 40134925950981) (lf 3506473) (lf 122607895248952) (lf 40134925950981)) (node (lf 8929061900174174208146) (lf 107214463991860) (lf 891820483057057812) (lf 8929061900174174208146)) (node (lf 102158438002440724053245970) (lf 963875879145439272) (lf 7453376426261984362564) (lf 102158438002440724053245970)) (node (lf 7584211023) (lf 8265105220901695832128) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237127) (lf 3375437) (lf 990902975072010314) (lf 1237127)) (node (lf 66524816023607) (lf 1135014321366990912) (lf 9002839860469435924516) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 7600923344060025405484) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 112434528969722038816768052) (lf 1008923970718318676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414894044227608610) (lf 3539313) (lf 8117306057544056471560) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 1135030262339436640) (lf 8560199068592405823526) (lf 1597507)) (node (lf 1876131) (lf 837768491838160948) (lf 1876131) (lf 1876131)) (node (lf 8255332411) (lf 14965768212) (lf 8255332411) (lf 8255332411))) (node (node (lf 8633913990596238000266) (lf 95668450738216) (lf 9003056017858387312648) (lf 8633913990596238000266)) (node (lf 15638012041) (lf 113255335444496) (lf 8560235103986494619698) (lf 15638012041)) (node (lf 108807456308923179341512744) (lf 9298023804341949300790) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 8658067569) (lf 105014501015590) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 860285396771553322) (lf 1335429)) (node (lf 11142112669538808283150) (lf 136347495235619) (lf 882796790993436692) (lf 11142112669538808283150)) (node (lf 1053955576127045770) (lf 900814488306286632) (lf 8707746009480191049784) (lf 1053955576127045770)) (node (lf 7315742763) (lf 9298023806540972556346) (lf 7315742763) (lf 7315742763))) (node (node (lf 1417349) (lf 3375413) (lf 134148203995196) (lf 1417349)) (node (lf 64325524299813) (lf 107214598144054) (lf 1044950569250865172) (lf 64325524299813)) (node (lf 51133264076869) (lf 1117005965339246632) (lf 1098986069003272260) (lf 51133264076869)) (node (lf 1657395039200706664) (lf 1135017065582264392) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1532059) (lf 3178841) (lf 1099000918718709842) (lf 1532059)) (node (lf 67624059232307) (lf 119859854393420) (lf 8117477209723059650596) (lf 67624059232307)) (node (lf 68725718605909) (lf 1116987273641623596) (lf 68725718605909) (lf 68725718605909)) (node (lf 7986798647) (lf 105012487421960) (lf 7986798647) (lf 7986798647))) (node (node (lf 88859811120682653817520134) (lf 3391869) (lf 801715504489578504) (lf 88859811120682653817520134)) (node (lf 125357547602052) (lf 1080958476085461008) (lf 882798990016872490) (lf 125357547602052)) (node (lf 7852564549) (lf 7896107282434980642868) (lf 7852564549) (lf 7852564549)) (node (lf 68727329235005) (lf 129755190755348) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 1099000916034355242) (lf 2483200005)) (node (lf 12886327468) (lf 1008900885470511148) (lf 97860561813524) (lf 12886327468)) (node (lf 12322920488879339913230) (lf 837768490630152232) (lf 9003002001051137835064) (lf 12322920488879339913230)) (node (lf 59930564993069) (lf 9298239979323086733370) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 149534722342920) (lf 3350935) (lf 1044942878508122180) (lf 149534722342920)) (node (lf 1499191) (lf 927843788759089210) (lf 747687702123823140) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 1135030259721961512) (lf 8117513259410799607882) (lf 103367511432038939215052822)) (node (lf 7852679251) (lf 9150593976835685220424) (lf 7852679251) (lf 7852679251))) (node (node (lf 778263) (lf 3375457) (lf 1062977062656868447) (lf 778263)) (node (lf 33539064504365) (lf 1080977171206242382) (lf 9003074047650059616292) (lf 33539064504365)) (node (lf 778327) (lf 9150395804158429397038) (lf 778327) (lf 778327)) (node (lf 66528306077785) (lf 891787499385962504) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112224777) (lf 95668450738192) (lf 74772696760328) (lf 57727112224777)) (node (lf 8486466157489772093634) (lf 1135006070465789968) (lf 1098971775352111146) (lf 8486466157489772093634)) (node (lf 7986815079) (lf 963869282075836468) (lf 7986815079) (lf 7986815079)) (node (lf 1153060609606910172) (lf 882795693293994020) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 1062954527366152242) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 1008901984982138926) (lf 1044936275599491092) (lf 92487031319405306755432466)) (node (lf 16107962568) (lf 1008906378532012072) (lf 1044946171204288572) (lf 16107962568)) (node (lf 139104396091621) (lf 7896134310629814681664) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801122323) (lf 3227975) (lf 990900776048754758) (lf 46732801122323)) (node (lf 135801968418967) (lf 105564055699520) (lf 7231925407792333471780) (lf 135801968418967)) (node (lf 66526426865737) (lf 8043591158634331406380) (lf 1099005860212703320) (lf 66526426865737)) (node (lf 66528306159701) (lf 1117015860944044108) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 319523) (lf 3342697) (lf 1044909887320129544) (lf 319523)) (node (lf 1581247) (lf 1008923977362178134) (lf 828753596807315494) (lf 1581247)) (node (lf 942181) (lf 6863008549512073887796) (lf 942181) (lf 942181)) (node (lf 141303956185273) (lf 90166329114644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102816082665643) (lf 13086916624) (lf 8707754990291166740488) (lf 102816082665643)) (node (lf 12101532535098123534404) (lf 1080969471201902608) (lf 882803389405626418) (lf 12101532535098123534404)) (node (lf 9076870068535266164902) (lf 9298239976024551850036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105535) (lf 1062954526426628132) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13490004103) (lf 3244331) (lf 107764957872188) (lf 13490004103)) (node (lf 31339638579237) (lf 1008905283517022260) (lf 990899676335603732) (lf 31339638579237)) (node (lf 133605361344659) (lf 1116998268757737512) (lf 8560181070686570725444) (lf 133605361344659)) (node (lf 16175194343) (lf 8265123235300205346880) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 3539277) (lf 1062960575552520266) (lf 14429642899)) (node (lf 66524279119913) (lf 963880284506996808) (lf 1044925280483246116) (lf 66524279119913)) (node (lf 138003542139083) (lf 7896107278036934131756) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641320629) (lf 1080983764853276756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517413499013) (lf 3228021) (lf 6272640657369000624136) (lf 99517413499013)) (node (lf 680003) (lf 1135043456478969976) (lf 8560280133385698639910) (lf 680003)) (node (lf 1892515) (lf 8264979113515059462196) (lf 1892515) (lf 1892515)) (node (lf 16980599003) (lf 108858027065364) (lf 16980599003) (lf 16980599003))) (node (node (lf 59926403964965) (lf 98960543219752) (lf 801730896981164052) (lf 59926403964965)) (node (lf 58829174317131) (lf 119852807913488) (lf 8560280139982768406578) (lf 58829174317131)) (node (lf 136905372803303) (lf 1116992771199696950) (lf 136905372803303) (lf 136905372803303)) (node (lf 8658034785) (lf 1004411579695415334) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 91265841168422) (lf 90117)) (node (lf 11611234469) (lf 109964249595944) (lf 909817289648668692) (lf 11611234469)) (node (lf 50033081278475) (lf 981902372551442448) (lf 9003074055346641010738) (lf 50033081278475)) (node (lf 136904835899593) (lf 8265105215404137693238) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033517067) (lf 3506477) (lf 122608834625596) (lf 5033517067)) (node (lf 64325524299827) (lf 1116991671687995444) (lf 108857557303316) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 963880277192015912) (lf 8117477227315245695044) (lf 8929206034056095482002)) (node (lf 16040911055) (lf 9150593972437638709312) (lf 16040911055) (lf 16040911055))) (node (node (lf 12349259912) (lf 3539279) (lf 115455096979538) (lf 12349259912)) (node (lf 12953526455) (lf 1080973874818842696) (lf 7748515306650433257508) (lf 12953526455)) (node (lf 138003407790235) (lf 963864884029259820) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664461493) (lf 1117024657037197396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026915284114751620) (lf 3277175) (lf 7748380183268449107976) (lf 1026915284114751620)) (node (lf 1613893) (lf 109955994943504) (lf 7453286339975785627690) (lf 1613893)) (node (lf 1990819) (lf 864790089602433076) (lf 1990819) (lf 1990819)) (node (lf 16846250171) (lf 115461539381268) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597575) (lf 3293443) (lf 882798991828877354) (lf 1597575)) (node (lf 11745452175) (lf 810742501865848876) (lf 1098969576328445972) (lf 11745452175)) (node (lf 59929625469003) (lf 981879282806915112) (lf 8117477220718175928376) (lf 59929625469003)) (node (lf 15906726059) (lf 981886979388571706) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3473719) (lf 909834889686761540) (lf 3154255887)) (node (lf 93091568025198314593222676) (lf 981884785264377910) (lf 129749620555796) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 136347495596072) (lf 9003074065242245660740) (lf 64327403610133)) (node (lf 16175177961) (lf 1008916274136907848) (lf 16175177961) (lf 16175177961))) (node (node (lf 14698111115) (lf 3359067) (lf 129749620613208) (lf 14698111115)) (node (lf 138001260109995) (lf 136347495530531) (lf 8560235096289913225252) (lf 138001260109995)) (node (lf 68725718556749) (lf 8855446056262632734764) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712130775) (lf 747672311309844488) (lf 16712130775) (lf 16712130775))) (node (node (lf 1035923583015338118) (lf 3408255) (lf 801715506368626696) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 819754091852234768) (lf 7305793452179133595690) (lf 56630687948871)) (node (lf 15638241477) (lf 98961684267060) (lf 15638241477) (lf 15638241477)) (node (lf 114852675792889672121417788) (lf 860278799299035172) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 1004410480989077554) (lf 13221568645)) (node (lf 1466419) (lf 819750800632234030) (lf 97862440861716) (lf 1466419)) (node (lf 13893165199) (lf 98961684070440) (lf 909834881834975292) (lf 13893165199)) (node (lf 68726792429645) (lf 8265042170506912530496) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3422724115) (lf 3506497) (lf 1062972120760156228) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 1008913531397734458) (lf 8707610890496253411364) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 6862972516317008347180) (lf 8707854105766852788298) (lf 1108007568553951382)) (node (lf 111830139851395719213236274) (lf 963883575726948428) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1564827) (lf 3514795) (lf 1099008064269221996) (lf 1564827)) (node (lf 68723839311917) (lf 119857706909780) (lf 7453250308979743342630) (lf 68723839311917)) (node (lf 1827023) (lf 864786791604420654) (lf 1827023) (lf 1827023)) (node (lf 113643749955258445950943288) (lf 945830694914506760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1400875) (lf 107214597963792) (lf 7305793433487435923464) (lf 1400875)) (node (lf 1646665) (lf 864793387331960848) (lf 9003074050948594499626) (lf 1646665)) (node (lf 7986798631) (lf 1135006070466052148) (lf 7986798631) (lf 7986798631)) (node (lf 1056879) (lf 909832139095752740) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 882806688410271800) (lf 13356032135)) (node (lf 102816485367955) (lf 819754099167117364) (lf 111055640952852) (lf 102816485367955)) (node (lf 50033483997203) (lf 1008908577555300392) (lf 129749620555836) (lf 50033483997203)) (node (lf 1080994218402152620) (lf 963875879145603136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10182981059645083369476) (lf 3490121) (lf 1062958370959122502) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 981891934036115520) (lf 9002812838871671652388) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 6863008545114027376684) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727597867061) (lf 1008919572671791182) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1400995) (lf 3285391) (lf 6567779555349635563528) (lf 1400995)) (node (lf 11806208975238779568160) (lf 1008926176385433690) (lf 1044926379994873894) (lf 11806208975238779568160)) (node (lf 942147) (lf 7896026217641687826484) (lf 942147) (lf 942147)) (node (lf 1153058410315186360) (lf 93464864047124) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 129204227498123) (lf 123158389325840) (lf 945830694444744712) (lf 129204227498123)) (node (lf 110514274869385) (lf 963880277192015888) (lf 891810588660383794) (lf 110514274869385)) (node (lf 66527500754985) (lf 7600923349557583544374) (lf 66527500754985) (lf 66527500754985)) (node (lf 2023663) (lf 1099000915631702052) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 17249018097) (lf 1044940128051331110) (lf 90119)) (node (lf 15906218155) (lf 113262784528424) (lf 1044925280483049492) (lf 15906218155)) (node (lf 99740291179273090748661770) (lf 1117015860944044048) (lf 1098979471933276216) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 864793388137316410) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1663115) (lf 3506479) (lf 12818513980) (lf 1663115)) (node (lf 33538930286629) (lf 1135014320561684532) (lf 111056580591636) (lf 33538930286629)) (node (lf 48933972369429) (lf 1135017065582231592) (lf 8117513256112264724548) (lf 48933972369429)) (node (lf 1974385) (lf 9298276011418640646208) (lf 1974385) (lf 1974385))) (node (node (lf 1507464) (lf 3293523) (lf 1044950575089516626) (lf 1507464)) (node (lf 136902151184565) (lf 113260637044812) (lf 8707745998485074772004) (lf 136902151184565)) (node (lf 9224371956933029609626) (lf 1135001672419475500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1117027414004498612) (lf 9298239994716249522262) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 30239724216359) (lf 3449251) (lf 8707610875103090622472) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 131948911853584) (lf 8560090984400371990570) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 8043645206227906461748) (lf 7315726437) (lf 7315726437)) (node (lf 68727732084845) (lf 6376062996) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335443) (lf 3482023) (lf 945860936517435434) (lf 1335443)) (node (lf 16040452239) (lf 864785697394393132) (lf 882798990016725012) (lf 16040452239)) (node (lf 1495254456089550922) (lf 1135001672419213352) (lf 9002956965054864048184) (lf 1495254456089550922)) (node (lf 16846250155) (lf 1080966172667183162) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3391803) (lf 945863680263340100) (lf 13892706443)) (node (lf 134702591025317) (lf 1080971125167358006) (lf 1098999263142838292) (lf 134702591025317)) (node (lf 64327135043605) (lf 1117010363385823272) (lf 1044943972181147718) (lf 64327135043605)) (node (lf 1974509) (lf 8265105225299742343240) (lf 1974509) (lf 1974509))) (node (node (lf 270363) (lf 3539291) (lf 1044956066809110620) (lf 270363)) (node (lf 1126004372998078634) (lf 138551552344140) (lf 1044925280483475492) (lf 1126004372998078634)) (node (lf 15101305051) (lf 9298239971626505338924) (lf 15101305051) (lf 15101305051)) (node (lf 16577781975) (lf 828737104602660872) (lf 16577781975) (lf 16577781975))) (node (node (lf 22542605918217) (lf 3539327) (lf 9002812823478508863496) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 927840484519739408) (lf 8707746001783609655338) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 1116991671688069172) (lf 15906676901) (lf 15906676901)) (node (lf 139105067245789) (lf 860285396368900132) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1105927) (lf 3227925) (lf 1004418177570586674) (lf 1105927)) (node (lf 63225878454323) (lf 900815593925050414) (lf 101159096746004) (lf 63225878454323)) (node (lf 16174932169) (lf 1080962874132037672) (lf 1062957271447273532) (lf 16174932169)) (node (lf 110016824881924623630630956) (lf 105558754033728) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 909835989198389318) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 900825483422728227) (lf 7231889378995314442276) (lf 101717107957927)) (node (lf 48934106603593) (lf 6862999537914772619308) (lf 1062964968028831826) (lf 48934106603593)) (node (lf 16443662515) (lf 123151745450060) (lf 16443662515) (lf 16443662515))) (node (node (lf 1826967) (lf 3228003) (lf 765686706262409224) (lf 1826967)) (node (lf 11658900734477227950124) (lf 123158389325908) (lf 801731997163995174) (lf 11658900734477227950124)) (node (lf 106390194929471084095537184) (lf 927837186387722286) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 113643749955257345633878072) (lf 1044940126038065160) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 32438747488267) (lf 105557613084688) (lf 8117450172732132589576) (lf 32438747488267)) (node (lf 57730333745223) (lf 1135009369000722448) (lf 882803388063383602) (lf 57730333745223)) (node (lf 15638257863) (lf 8265123228703135580212) (lf 15638257863) (lf 15638257863)) (node (lf 974959) (lf 105014367027236) (lf 974959) (lf 974959)))) (node (node (node (lf 40133315338247) (lf 3375401) (lf 101160975851576) (lf 40133315338247)) (node (lf 6863008549520194945170) (lf 107214463926324) (lf 127550328635412) (lf 6863008549520194945170)) (node (lf 63228026183699) (lf 105558217064488) (lf 1062977062656868412) (lf 63228026183699)) (node (lf 1957999) (lf 1116998268757901376) (lf 1957999) (lf 1957999))) (node (node (lf 3691175943) (lf 3260747) (lf 945866978798223434) (lf 3691175943)) (node (lf 31339772813353) (lf 1080971125838446656) (lf 8117396144929766834212) (lf 31339772813353)) (node (lf 104576584825608357357961290) (lf 8855256905078282829868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 112434676557187077582389332) (lf 9298140911126400680014) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139809902597) (lf 3457393) (lf 7305649318299359805448) (lf 29139809902597)) (node (lf 11806492703664705568800) (lf 1135026965952036954) (lf 882796792335859750) (lf 11806492703664705568800)) (node (lf 1925349) (lf 9297978767246163886132) (lf 1925349) (lf 1925349)) (node (lf 8389615723) (lf 101161445556244) (lf 8389615723) (lf 8389615723))) (node (node (lf 6862972516324592599178) (lf 138551552344080) (lf 1098953083654438920) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 117653516156944) (lf 8560199075189475590194) (lf 15638012101)) (node (lf 62129453998121) (lf 8265006136212335362102) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445859000902036996286) (lf 1004400584578973734) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 1098983323579875366) (lf 1106053)) (node (lf 1433647) (lf 123158389325864) (lf 801731996492808212) (lf 1433647)) (node (lf 120410416439435) (lf 810742494416699432) (lf 882806687940509752) (lf 120410416439435)) (node (lf 1925227) (lf 8043645209526441345082) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3277107) (lf 127558314950716) (lf 13624369291)) (node (lf 64325255864357) (lf 900819991971561526) (lf 1098989367538040852) (lf 64325255864357)) (node (lf 64327135158341) (lf 131948912148520) (lf 990899676335767620) (lf 64327135158341)) (node (lf 1657386792662171752) (lf 1008916274136842312) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6107389979) (lf 3359063) (lf 1062964968028889170) (lf 6107389979)) (node (lf 1531963) (lf 117658683621452) (lf 8707755005684329529380) (lf 1531963)) (node (lf 53332555817037) (lf 981879282807242796) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121147479) (lf 9298276037806919712880) (lf 8121147479) (lf 8121147479))) (node (node (lf 56628540203047) (lf 3187075) (lf 7305676339897124077576) (lf 56628540203047)) (node (lf 109964384813188) (lf 819749693805658128) (lf 7453313361573549899818) (lf 109964384813188)) (node (lf 7852630117) (lf 9298023803242437673012) (lf 7852630117) (lf 7852630117)) (node (lf 70926889558125) (lf 127556167467028) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 1044940128319766570) (lf 1409359877)) (node (lf 16174669997) (lf 927848737165393964) (lf 1062942977795899412) (lf 16174669997)) (node (lf 43435743043599) (lf 1080959575597105192) (lf 1098979471933505592) (lf 43435743043599)) (node (lf 62129722712141) (lf 9298140900131284402234) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 927837190347636870) (lf 3178813) (lf 107758515585092) (lf 927837190347636870)) (node (lf 1098979476296319140) (lf 900822190994817082) (lf 6272640672762163413028) (lf 1098979476296319140)) (node (lf 48934106587207) (lf 1117012562409111592) (lf 8707908146763358076998) (lf 48934106587207)) (node (lf 1990771) (lf 8265123239698251857992) (lf 1990771) (lf 1990771))) (node (node (lf 221207) (lf 3293533) (lf 1098999263142862940) (lf 221207)) (node (lf 35738222026805) (lf 981897981551394894) (lf 8707854084876131860516) (lf 35738222026805)) (node (lf 1826911) (lf 7379508373079091216430) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 882780300131205128) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241161) (lf 10939072528) (lf 891787497708158984) (lf 57727112241161)) (node (lf 127008023060679) (lf 1008905279020367888) (lf 8560199070791429079082) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 8265069185507607035956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445872513900345131228) (lf 105014366797860) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 990889780932476978) (lf 9597689991)) (node (lf 63225878437907) (lf 95668451049518) (lf 945857082320945172) (lf 63225878437907)) (node (lf 16107815112) (lf 900819985864507432) (lf 1062958370958917692) (lf 16107815112)) (node (lf 110016824881924623227781164) (lf 1080969471202000960) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14161240211) (lf 3342661) (lf 1004418178912763974) (lf 14161240211)) (node (lf 135802102669479) (lf 107215269232704) (lf 9002776810074652622884) (lf 135802102669479)) (node (lf 66526426882121) (lf 7600869300864496861228) (lf 1044956066809086040) (lf 66526426882121)) (node (lf 16846315699) (lf 1008923970718318668) (lf 16846315699) (lf 16846315699))) (node (node (lf 6510092321) (lf 3178857) (lf 882780298318872584) (lf 6510092321)) (node (lf 516155) (lf 138551552344148) (lf 8560090982201348735014) (lf 516155)) (node (lf 140752589668572) (lf 1080959575597416494) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956283625) (lf 1098953083654496264) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 90068884478223274941366282) (lf 113260637044752) (lf 7453376393276635529224) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 963875879145439248) (lf 1044932977064640562) (lf 48933166948361)) (node (lf 16577781959) (lf 9150593965840568942644) (lf 16577781959) (lf 16577781959)) (node (lf 2105591) (lf 990882084351082532) (lf 2105591) (lf 2105591)))) (node (node (node (lf 40134926016521) (lf 3522857) (lf 1044940129259290680) (lf 40134926016521)) (node (lf 8929061901273685835922) (lf 963877534721294388) (lf 909834881834975252) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 981890277923356712) (lf 7748524331441874059332) (lf 102158438020455122562727954)) (node (lf 7584210991) (lf 8855401031261475225664) (lf 7584210991) (lf 7584210991))) (node (node (lf 1499287) (lf 3391821) (lf 1044946177043005514) (lf 1499287)) (node (lf 66524279136297) (lf 109964249628744) (lf 882795691481989156) (lf 66524279136297)) (node (lf 121510733439179) (lf 8265006130714777223212) (lf 121510733439179) (lf 121510733439179)) (node (lf 112434676543674628493180980) (lf 1080981565829988436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274378863047984037892) (lf 3424627) (lf 8560027915313891016712) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1135030264486920288) (lf 9002956955159259398182) (lf 565315)) (node (lf 1925351) (lf 7600896326860307644468) (lf 1925351) (lf 1925351)) (node (lf 8255135803) (lf 107764957872148) (lf 8255135803) (lf 8255135803))) (node (node (lf 8633913991695749628042) (lf 107214061027368) (lf 9003074032256896827400) (lf 8633913991695749628042)) (node (lf 1044945627757707400) (lf 963883575726948368) (lf 1044932977064869938) (lf 1044945627757707400)) (node (lf 108807751456828358694338600) (lf 900819986669961270) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 8658067553) (lf 882810541465698342) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 105014769451050) (lf 1597573)) (node (lf 11142328850567594852390) (lf 136350381572136) (lf 909818389160312852) (lf 11142328850567594852390)) (node (lf 1053962173196812426) (lf 94563100622888) (lf 9002893914660080746552) (lf 1053962173196812426)) (node (lf 7181262891) (lf 900822185693216826) (lf 7181262891) (lf 7181262891))) (node (node (lf 11543855236) (lf 3424565) (lf 134155384815676) (lf 11543855236)) (node (lf 64325524299797) (lf 927841589735833654) (lf 1062964968028782612) (lf 64325524299797)) (node (lf 64327672078421) (lf 117653516222504) (lf 8560280149878373056580) (lf 64327672078421)) (node (lf 16175194349) (lf 927851480038883400) (lf 16175194349) (lf 16175194349))) (node (node (lf 1794203) (lf 3211609) (lf 120952655151192) (lf 1794203)) (node (lf 33539064422427) (lf 123156241842252) (lf 8560199067492894195748) (lf 33539064422427)) (node (lf 68725718605901) (lf 1135001672419541036) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986667575) (lf 74773166194696) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005338427527) (lf 3416479) (lf 7231925392399170682888) (lf 127005338427527)) (node (lf 1630279) (lf 1116987273641295888) (lf 891806189405831210) (lf 1630279)) (node (lf 7852564517) (lf 8265042163909842763828) (lf 7852564517) (lf 7852564517)) (node (lf 68726792364093) (lf 129749620613140) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 105015306321970) (lf 4630683653)) (node (lf 16107552940) (lf 1116987276527599660) (lf 882803388063301652) (lf 16107552940)) (node (lf 13893198023) (lf 864790088797028392) (lf 8707908139066776682552) (lf 13893198023)) (node (lf 62129722662989) (lf 900825483691229248) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 149535729000462) (lf 3375425) (lf 1044942872669577284) (lf 149535729000462)) (node (lf 31339772796967) (lf 107214866645050) (lf 7231871364596804927524) (lf 31339772796967)) (node (lf 118211661586583) (lf 1117024657037197352) (lf 8707809069770579001418) (lf 118211661586583)) (node (lf 7852679219) (lf 9298167929425630068808) (lf 7852679219) (lf 7852679219))) (node (node (lf 778255) (lf 3408225) (lf 1062977070374420584) (lf 778255)) (node (lf 68723570860085) (lf 1080977173353726030) (lf 6567806593440074252326) (lf 68723570860085)) (node (lf 778319) (lf 9297969756748374245422) (lf 778319) (lf 778319)) (node (lf 66528306077753) (lf 1004411577682149384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999369) (lf 107214061027344) (lf 990866690986704904) (lf 57728185999369)) (node (lf 7896134315035445444742) (lf 864791188308672528) (lf 8560280135584721895466) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 981883680853753908) (lf 7047274567) (lf 7047274567)) (node (lf 1139548161054703836) (lf 1004410480049553444) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 1098983324385181746) (lf 11208351879)) (node (lf 92487031319406406267060242) (lf 1008913530592428078) (lf 1062950674377408532) (lf 92487031319406406267060242)) (node (lf 1728595) (lf 1080963973643681832) (lf 1062960569982206012) (lf 1728595)) (node (lf 139104396091565) (lf 8265069192104676802624) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243022085866012676) (lf 3260743) (lf 1044943978019749958) (lf 1243022085866012676)) (node (lf 135801968320663) (lf 107215269298240) (lf 7305712384087305895972) (lf 135801968320663)) (node (lf 66526963769417) (lf 8264952087519248678956) (lf 1099008059235991640) (lf 66526963769417)) (node (lf 68727329415253) (lf 1135039055815114828) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 352291) (lf 3178861) (lf 1062924286098046984) (lf 352291)) (node (lf 1564859) (lf 1080981571400237142) (lf 8560118003799113007142) (lf 1564859)) (node (lf 827459) (lf 7084369478396991160372) (lf 827459) (lf 827459)) (node (lf 1153058410315284712) (lf 122606552645652) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 96218878664843) (lf 117660831105040) (lf 9002902895471056437256) (lf 96218878664843)) (node (lf 12101460469257547055112) (lf 1116998268757737488) (lf 8117450195821876772914) (lf 12101460469257547055112)) (node (lf 1908841) (lf 9298276004821570879540) (lf 1908841) (lf 1908841)) (node (lf 2056439) (lf 1062939679261450276) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13490004101) (lf 3260715) (lf 107758515421244) (lf 13490004101)) (node (lf 31339638579221) (lf 1008913530995081268) (lf 1044942872669356052) (lf 31339638579221)) (node (lf 1089990970954113218) (lf 1135012667535654952) (lf 8707755023276515573828) (lf 1089990970954113218)) (node (lf 16175194319) (lf 8855419045659984740416) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 3359055) (lf 1098989372571549770) (lf 12282159239)) (node (lf 66524816023593) (lf 981894683016511560) (lf 1062939679261163556) (lf 66524816023593)) (node (lf 121510733373595) (lf 8265042159511796252716) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664576181) (lf 1117012562409111636) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229502117) (lf 3277173) (lf 6789149491433807593480) (lf 125906229502117)) (node (lf 1614019) (lf 94560953106448) (lf 8707908129171172032550) (lf 1614019)) (node (lf 1990891) (lf 8855274923874838855732) (lf 1990891) (lf 1990891)) (node (lf 16980598971) (lf 122608834625556) (lf 16980598971) (lf 16980598971))) (node (node (lf 59927477723179) (lf 100066497314856) (lf 828752495148040212) (lf 59927477723179)) (node (lf 43435877294091) (lf 123151745450000) (lf 8707854092572713254962) (lf 43435877294091)) (node (lf 132506789404873) (lf 1135007169977614390) (lf 132506789404873) (lf 132506789404873)) (node (lf 8658034753) (lf 1004413778718703654) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 122606687289382) (lf 155653)) (node (lf 1417387) (lf 5100601379) (lf 945846087204503572) (lf 1417387)) (node (lf 58829174300683) (lf 1135024762163740688) (lf 101160975827000) (lf 58829174300683)) (node (lf 136905372803273) (lf 9150593966940080570422) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171595) (lf 3359023) (lf 111057050353724) (lf 1171595)) (node (lf 29140480991253) (lf 1116999922052169780) (lf 1044943972181000212) (lf 29140480991253)) (node (lf 51133264076883) (lf 981894675969933352) (lf 8560199085085080240196) (lf 51133264076883)) (node (lf 16040911023) (lf 9298167925027583557696) (lf 16040911023) (lf 16040911023))) (node (node (lf 1228936) (lf 3162451) (lf 122609640079442) (lf 1228936)) (node (lf 136902151184567) (lf 1117002671837872200) (lf 882795692824231972) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 1008900880974053420) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1135043461982863588) (lf 1135039055815114836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1026919682161262724) (lf 3375481) (lf 747672310840082440) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 5100601360) (lf 7748434245155675324458) (lf 46734412161093)) (node (lf 1597603) (lf 7600923348458071916596) (lf 1597603) (lf 1597603)) (node (lf 16846119099) (lf 115455096930324) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1004410480452206634) (lf 1204363)) (node (lf 16040452267) (lf 819749701120606252) (lf 801734195516096532) (lf 16040452267)) (node (lf 59929625468997) (lf 1008900880973791272) (lf 8560199078488010473528) (lf 59929625468997)) (node (lf 16040943819) (lf 1135009369000869946) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3506487) (lf 909834883244310596) (lf 5301739535)) (node (lf 101716973740197) (lf 1008906383028650038) (lf 134148203937812) (lf 101716973740197)) (node (lf 64327672045637) (lf 138546787287080) (lf 8707773038774536716358) (lf 64327672045637)) (node (lf 16175177961) (lf 1117002666804412488) (lf 16175177961) (lf 16175177961))) (node (node (lf 14698373275) (lf 3391835) (lf 134153237332056) (lf 14698373275)) (node (lf 138001260109979) (lf 136350381572172) (lf 8707809048879858073636) (lf 138001260109979)) (node (lf 105181121531399715726983244) (lf 9150593961442522431532) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16712130743) (lf 1004393985495842824) (lf 16712130743) (lf 16712130743))) (node (node (lf 1035927981061849222) (lf 3441023) (lf 8117369107938839773192) (lf 1035927981061849222)) (node (lf 56630687883271) (lf 864790088797028368) (lf 7453367404769078444074) (lf 56630687883271)) (node (lf 15638241445) (lf 963869282075770932) (lf 15638241445) (lf 15638241445)) (node (lf 114852565098911132447113276) (lf 1004393987374891044) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1351813) (lf 3522835) (lf 891817741525762098) (lf 1351813)) (node (lf 32439284441139) (lf 837765199141748782) (lf 1044932977064558612) (lf 32439284441139)) (node (lf 16040714383) (lf 963869282075574312) (lf 107758045659196) (lf 16040714383)) (node (lf 68726792429613) (lf 8855337980866691924032) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570207763) (lf 3522881) (lf 1098986074036666436) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1080966176089964602) (lf 9002758795676143108132) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 7084333445201925619756) (lf 9003056054142271029322) (lf 1108007568553853078)) (node (lf 16577896691) (lf 1008919572671742028) (lf 16577896691) (lf 16577896691))) (node (node (lf 1826971) (lf 3539297) (lf 1099008059235991647) (lf 1826971)) (node (lf 68723570810925) (lf 119859854393428) (lf 8560054953404329705510) (lf 68723570810925)) (node (lf 1843297) (lf 900815588623450158) (lf 1843297) (lf 1843297)) (node (lf 113643749955258445950812216) (lf 74773166751752) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 32438747504683) (lf 102265520603152) (lf 7453367386077380771848) (lf 32438747504683)) (node (lf 48933166964805) (lf 102260219002896) (lf 828760191998033970) (lf 48933166964805)) (node (lf 6912794663) (lf 8265105214304626065460) (lf 6912794663) (lf 6912794663)) (node (lf 1056863) (lf 909817291058266148) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 1004410481391730744) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 837768497676632116) (lf 115454224334868) (lf 133603213615283)) (node (lf 63227623530515) (lf 1080966172666970152) (lf 134148203937852) (lf 63227623530515)) (node (lf 1135039063399415980) (lf 981890277923520576) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1243039680132456452) (lf 3162443) (lf 1062972120894373958) (lf 1243039680132456452)) (node (lf 9076653868811560468630) (lf 1008911880586788928) (lf 828752495416639524) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 7084369473998944649260) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528305913909) (lf 1117005965339295822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466531) (lf 3375473) (lf 6789140484234552836104) (lf 1466531)) (node (lf 11806492703664705601592) (lf 1080983770423492698) (lf 1062940778772791334) (lf 11806492703664705601592)) (node (lf 942115) (lf 8264961099116549947444) (lf 942115) (lf 942115)) (node (lf 1153058410180968632) (lf 122606955347988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 102816082649227) (lf 131952334995472) (lf 9002956938666584981512) (lf 102816082649227)) (node (lf 15638012103) (lf 1008916274136809488) (lf 8560181060790966075442) (lf 15638012103)) (node (lf 66527500738633) (lf 864791189650931766) (lf 66527500738633) (lf 66527500738633)) (node (lf 2023647) (lf 860280998456541222) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155655) (lf 17249018081) (lf 1062954526560845862) (lf 155655)) (node (lf 1417381) (lf 117660831105064) (lf 1062939679260966932) (lf 1417381)) (node (lf 99740291233316286277107722) (lf 1135030259721961488) (lf 7305793459875714990136) (lf 99740291233316286277107722)) (node (lf 1117020816129425608) (lf 7600923351756606799930) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476787339) (lf 3522863) (lf 6376063036) (lf 11476787339)) (node (lf 33538930286613) (lf 837769597188259894) (lf 990902974870536212) (lf 33538930286613)) (node (lf 51132995625029) (lf 5637767208) (lf 8560235113882099269700) (lf 51132995625029)) (node (lf 62129856946281) (lf 927851479636213832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 3342675) (lf 1044950569250971730) (lf 1269787)) (node (lf 16711622837) (lf 113262784528460) (lf 9002893903664964468772) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 927836086876094508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1135041812513980596) (lf 8855446081551400173658) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 30239321546759) (lf 3473785) (lf 6567806576947399835656) (lf 30239321546759)) (node (lf 97926681115941660810297348) (lf 136347495235600) (lf 9002812842170206535722) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 8265006135112823734324) (lf 7852597349) (lf 7852597349)) (node (lf 68727732084829) (lf 14965997588) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1597587) (lf 3383707) (lf 105014769680426) (lf 1597587)) (node (lf 96218744414351) (lf 900814494413422636) (lf 909820588183601172) (lf 96218744414351)) (node (lf 1495254456089550916) (lf 810743593928343592) (lf 990893079266000952) (lf 1495254456089550916)) (node (lf 15772246187) (lf 1135009369000935482) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3440955) (lf 1004418178778546244) (lf 11745222791)) (node (lf 101167217918116) (lf 1116992774085738550) (lf 1062977062656868372) (lf 101167217918116)) (node (lf 102762974726248130400632900) (lf 1135024762163740712) (lf 1062958370959065158) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 8855401035659521736776) (lf 17248952553) (lf 17248952553))) (node (node (lf 270359) (lf 3178845) (lf 1044957723861254236) (lf 270359)) (node (lf 1126004372998078618) (lf 113260637093966) (lf 1062939679261392932) (lf 1126004372998078618)) (node (lf 16980353243) (lf 9298276000423524368428) (lf 16980353243) (lf 16980353243)) (node (lf 16577781943) (lf 105012487749640) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 109964249595939) (lf 828737104132898824) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 98961684070416) (lf 9002893906963499352106) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1135006070465986612) (lf 16443547845) (lf 16443547845)) (node (lf 141304224719085) (lf 1004400584444756004) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 105015306551346) (lf 2617319431)) (node (lf 32439284424723) (lf 95668450983982) (lf 882806686598234132) (lf 32439284424723)) (node (lf 16175079631) (lf 1116991671687872552) (lf 1098986069003108412) (lf 16175079631)) (node (lf 110016382146554406048989228) (lf 963875879145537600) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 3227973) (lf 909835982755938374) (lf 12013723795)) (node (lf 101717107957911) (lf 900825483422752832) (lf 765702102512386084) (lf 101717107957911)) (node (lf 66526426882133) (lf 7084360466799689891884) (lf 1098993765584666706) (lf 66526426882133)) (node (lf 16577880275) (lf 131948912214092) (lf 16577880275) (lf 16577880275))) (node (node (lf 999903581216882830) (lf 3260771) (lf 801715503818244104) (lf 999903581216882830)) (node (lf 11658900736126696718380) (lf 131954482479188) (lf 7231925408891845099558) (lf 11658900736126696718380)) (node (lf 12987084341976450695200) (lf 963865983540953134) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 136905775554793) (lf 1044909887320743944) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 58827831894059) (lf 107215269134352) (lf 8560172030501967134728) (lf 58827831894059)) (node (lf 48933166964745) (lf 900825483422728208) (lf 909824986230259762) (lf 48933166964745)) (node (lf 15638257831) (lf 9150566944242804670516) (lf 15638257831) (lf 15638257831)) (node (lf 909407) (lf 90166329540644) (lf 909407) (lf 909407)))) (node (node (node (lf 22541129293829) (lf 3424553) (lf 105015709204536) (lf 22541129293829)) (node (lf 8929061901273753084066) (lf 927848737702264884) (lf 129749620326420) (lf 8929061901273753084066)) (node (lf 102158438020456222141603906) (lf 927847081589604392) (lf 1099005860212703292) (lf 102158438020456222141603906)) (node (lf 7584211051) (lf 1135012667535818816) (lf 7584211051) (lf 7584211051))) (node (node (lf 5838921751) (lf 3293515) (lf 111063492919370) (lf 5838921751)) (node (lf 66524279136309) (lf 1116999922857476160) (lf 8560118002699601379364) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 9150404810258172526636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 112434676557187077582389300) (lf 9298239990318203011150) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 55528894308389) (lf 3482023) (lf 7453223270889304653832) (lf 55528894308389)) (node (lf 17248559289) (lf 1080987068958376032) (lf 8560172046994641551398) (lf 17248559289)) (node (lf 1990885) (lf 7084387492795500675124) (lf 1990885) (lf 1990885)) (node (lf 8389615707) (lf 122607894986772) (lf 8389615707) (lf 8389615707))) (node (node (lf 8633913991695816810658) (lf 94568939094056) (lf 8560280116893024223240) (lf 8633913991695816810658)) (node (lf 13490495625) (lf 131948912148496) (lf 9002920932959310135346) (lf 13490495625)) (node (lf 66527500509225) (lf 8855301946572114755638) (lf 66527500509225) (lf 66527500509225)) (node (lf 2105473) (lf 860288695038050342) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 1098969576328912934) (lf 1138821)) (node (lf 25841409253391) (lf 131952334995496) (lf 828753594659684372) (lf 25841409253391)) (node (lf 1053962173398212802) (lf 819749693805658152) (lf 8117450199120411656248) (lf 1053962173398212802)) (node (lf 7449976939) (lf 8265006138411358617658) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3309875) (lf 129755190755388) (lf 13624500363)) (node (lf 64325255864341) (lf 900827140072210486) (lf 115454627168276) (lf 64325255864341)) (node (lf 46734814781461) (lf 136347495530536) (lf 1044942872669519940) (lf 46734814781461)) (node (lf 1657395039200723052) (lf 1080973869248512072) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1269907) (lf 3408215) (lf 1098993770618060882) (lf 1269907)) (node (lf 33539064487979) (lf 117660831105100) (lf 9002902910864219226148) (lf 33539064487979)) (node (lf 68725987057755) (lf 1008900880974118956) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147447) (lf 14965792788) (lf 8121147447) (lf 8121147447))) (node (node (lf 88858040197222780681601030) (lf 3219847) (lf 8560054936911655288840) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 864785690750451728) (lf 828755795830571050) (lf 1026930679425286276)) (node (lf 7315693637) (lf 900818886621462580) (lf 7315693637) (lf 7315693637)) (node (lf 68727329366109) (lf 127550328922132) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 1098983323848310826) (lf 2483101701)) (node (lf 16174817455) (lf 107213927120940) (lf 1098971775351734292) (lf 16174817455)) (node (lf 12322848423038629232654) (lf 1116988373152940072) (lf 8560280143281303289912) (lf 12322848423038629232654)) (node (lf 62129722712109) (lf 9150593969139103825978) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1224996691971784712) (lf 3244349) (lf 122608700555332) (lf 1224996691971784712)) (node (lf 134152566751396) (lf 900827140340645946) (lf 6567788577942053109796) (lf 134152566751396)) (node (lf 65426781003847) (lf 1080987063388209192) (lf 9003056051943247773766) (lf 65426781003847)) (node (lf 7986913395) (lf 9150566955237920948296) (lf 7986913395) (lf 7986913395))) (node (node (lf 221199) (lf 3342685) (lf 1099000919389798492) (lf 221199)) (node (lf 35738222026797) (lf 1008919577168183374) (lf 8707908128071660404772) (lf 35738222026797)) (node (lf 794719) (lf 810743596075876398) (lf 794719) (lf 794719)) (node (lf 70926621122665) (lf 1004410478170505224) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31338833158153) (lf 13086556176) (lf 909801896486076424) (lf 31338833158153)) (node (lf 118210990497927) (lf 1080962874132037648) (lf 1044928579018358826) (lf 118210990497927)) (node (lf 1892455) (lf 9150512901047276126260) (lf 1892455) (lf 1892455)) (node (lf 1153060609606975724) (lf 122606552842276) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 1044940128856637490) (lf 10134560903)) (node (lf 92484965266054652776169490) (lf 107214061338670) (lf 101160975794196) (lf 92484965266054652776169490)) (node (lf 16107962574) (lf 100060658843688) (lf 111056580591676) (lf 16107962574)) (node (lf 139104396091627) (lf 1116998268757835840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 3162439) (lf 108858027212870) (lf 14161436819)) (node (lf 100617327796375) (lf 927847087293972544) (lf 6789203550022498926628) (lf 100617327796375)) (node (lf 53332287332425) (lf 810742496564248620) (lf 1098999263142838360) (lf 53332287332425)) (node (lf 16309182643) (lf 1117010363385823308) (lf 16309182643) (lf 16309182643))) (node (node (lf 1335331) (lf 3211625) (lf 891787497707831304) (lf 1335331)) (node (lf 516151) (lf 981902377450422358) (lf 8707664934791293583398) (lf 516151)) (node (lf 843877) (lf 1116988373153251374) (lf 843877) (lf 843877)) (node (lf 141303956283577) (lf 1099000913752653832) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 90068884532266470469812234) (lf 113262784528400) (lf 891787498916200456) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 981890277923356688) (lf 1062947375842558002) (lf 57729259970569)) (node (lf 16577781927) (lf 9298167918430513791028) (lf 16577781927) (lf 16577781927)) (node (lf 2105583) (lf 1044940127917113380) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740205138888510980100) (lf 3162411) (lf 1098983324787834936) (lf 9740205138888510980100)) (node (lf 1482805) (lf 981883685752750132) (lf 945863679390810132) (lf 1482805)) (node (lf 133605361377491) (lf 1008911876090232872) (lf 891820484265033796) (lf 133605361377491)) (node (lf 7449731119) (lf 9150548936441364922432) (lf 7449731119) (lf 7449731119))) (node (node (lf 1761431) (lf 3457357) (lf 1044946171204460618) (lf 1761431)) (node (lf 35737953542185) (lf 927851487487967304) (lf 891802890870947876) (lf 35737953542185)) (node (lf 138003542139091) (lf 9150449846254446313516) (lf 138003542139091) (lf 138003542139091)) (node (lf 112434676557187076642734132) (lf 1117010363385823316) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88255274414891845003001860) (lf 3178869) (lf 8707601867903835865096) (lf 88255274414891845003001860)) (node (lf 581699) (lf 1117024662070427760) (lf 1044926379995103270) (lf 581699)) (node (lf 1990887) (lf 837768492375031860) (lf 1990887) (lf 1990887)) (node (lf 16980599027) (lf 107758515421204) (lf 16980599027) (lf 16980599027))) (node (node (lf 1417261) (lf 98959536488483) (lf 747687700647411732) (lf 1417261)) (node (lf 1663051) (lf 1135020364117164048) (lf 1062947375842787378) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 9150485880549023481910) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 8658067521) (lf 882796792805621798) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 93464864194602) (lf 1138823)) (node (lf 11142328850567594852366) (lf 136352529055784) (lf 945847186716147732) (lf 11142328850567594852366)) (node (lf 8634058124478159274122) (lf 927836086473162792) (lf 891813887195267128) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 8265042167208377647162) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3359031) (lf 891820491177246788) (lf 1171471)) (node (lf 64324987297813) (lf 927848737836482614) (lf 1098993765584617492) (lf 64324987297813)) (node (lf 51133264076821) (lf 119852807913512) (lf 9003002007648207601732) (lf 51133264076821)) (node (lf 16175194345) (lf 7896134315027861192776) (lf 16175194345) (lf 16175194345))) (node (node (lf 12550627475) (lf 3277145) (lf 127550328922200) (lf 12550627475)) (node (lf 67624059232299) (lf 123158389325900) (lf 8707773020082839044132) (lf 67624059232299)) (node (lf 53332555767885) (lf 8265105209906579554348) (lf 53332555767885) (lf 53332555767885)) (node (lf 113038991888536552793096246) (lf 122604673466376) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127005875298439) (lf 3506557) (lf 7305712368694143107080) (lf 127005875298439)) (node (lf 47834058006599) (lf 810743593928343568) (lf 93464394432554) (lf 47834058006599)) (node (lf 6778560549) (lf 8855337974269622157364) (lf 6778560549) (lf 6778560549)) (node (lf 114852675792889672658419804) (lf 129757338238996) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 122607492366386) (lf 4630814725)) (node (lf 131954281660588) (lf 1135001675037114412) (lf 891810587452260372) (lf 131954281660588)) (node (lf 16040714443) (lf 900818886352863272) (lf 9003056044246666379320) (lf 16040714443)) (node (lf 68727060930637) (lf 900825484228100160) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224996691971784712) (lf 3408193) (lf 1044957722250641476) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 963877535123947578) (lf 747687704002871332) (lf 65424767508519)) (node (lf 135804116066455) (lf 1135039055815114792) (lf 1044946171204403274) (lf 135804116066455)) (node (lf 7986896979) (lf 9298239987019668127816) (lf 7986896979) (lf 7986896979))) (node (node (lf 86441664369572614215221262) (lf 3440993) (lf 1099005865245966440) (lf 86441664369572614215221262)) (node (lf 68723570860077) (lf 1135020366734786638) (lf 6789167522324991524902) (lf 68723570860077)) (node (lf 1843423) (lf 819750795330633774) (lf 1843423) (lf 1843423)) (node (lf 66528305946681) (lf 909832137216704520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10920940896786378440740) (lf 98966985670672) (lf 1044909887320457224) (lf 10920940896786378440740)) (node (lf 8486430125394151096454) (lf 100061195714576) (lf 8707854088174666743850) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1008905279020630068) (lf 7047274535) (lf 7047274535)) (node (lf 1153060609204256988) (lf 891817740586237988) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 1099000916571226162) (lf 13355835527)) (node (lf 102816619602099) (lf 1080959579020197934) (lf 1098979471933243412) (lf 102816619602099)) (node (lf 50033618231379) (lf 1116992771199516712) (lf 115454627168316) (lf 50033618231379)) (node (lf 139104127590573) (lf 8855365002464456196160) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243039678052057092) (lf 3293511) (lf 1044943972181205062) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 963875884313002048) (lf 801730899531415588) (lf 7010591510958326464662)) (node (lf 103972048137830297584173128) (lf 8855247897879028072492) (lf 9003056064037875679324) (lf 103972048137830297584173128)) (node (lf 68727329415221) (lf 1135043453861691468) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 417827) (lf 3244397) (lf 1098953083653881864) (lf 417827)) (node (lf 1564855) (lf 1117010368419266646) (lf 8707691956389057855526) (lf 1564855)) (node (lf 876647) (lf 7379517383576880857140) (lf 876647) (lf 876647)) (node (lf 9445854497302812360888) (lf 105014500835348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 129204361732267) (lf 119857706909712) (lf 909801897425715208) (lf 129204361732267)) (node (lf 12101532535098123534344) (lf 1135012667535654928) (lf 8560172053591711318066) (lf 12101532535098123534344)) (node (lf 66528037642343) (lf 837769591349788726) (lf 66528037642343) (lf 66528037642343)) (node (lf 2056431) (lf 1062972118612672548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 109960357789828) (lf 3309867) (lf 122608700391484) (lf 109960357789828)) (node (lf 64325255864371) (lf 1080962877555081268) (lf 1062957271447273492) (lf 64325255864371)) (node (lf 981902380672499858) (lf 109956263641128) (lf 9002902928456405270596) (lf 981902380672499858)) (node (lf 16175194287) (lf 9150566950839874437184) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642887) (lf 3408207) (lf 1098989367538212938) (lf 14429642887)) (node (lf 106115288719541) (lf 1008916274136809507) (lf 1098968476816998436) (lf 106115288719541)) (node (lf 138003407855819) (lf 9150485875051465343020) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104933028069) (lf 1135026961187029076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125906229436549) (lf 3309941) (lf 747672308961034248) (lf 125906229436549)) (node (lf 1630403) (lf 98959536488464) (lf 9003056034351061729318) (lf 1630403)) (node (lf 1925315) (lf 9150422829054728552500) (lf 1925315) (lf 1925315)) (node (lf 16846315739) (lf 111063492804628) (lf 16846315739) (lf 16846315739))) (node (node (lf 59927477723173) (lf 102265520603176) (lf 90163980304404) (lf 59927477723173)) (node (lf 58829979623499) (lf 131948912214032) (lf 9003001997752602951730) (lf 58829979623499)) (node (lf 136904835915977) (lf 9298086854736732602422) (lf 136904835915977) (lf 136904835915977)) (node (lf 8657969249) (lf 945860936248999974) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 286725) (lf 17249050849) (lf 990883183862710310) (lf 286725)) (node (lf 15906218155) (lf 10939367464) (lf 90165859352596) (lf 15906218155)) (node (lf 99740291233317385855918146) (lf 1008926169741606928) (lf 1044936275599523896) (lf 99740291233317385855918146)) (node (lf 9150666052579048063176) (lf 9298239977124063477814) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1269899) (lf 3440943) (lf 122609103093820) (lf 1269899)) (node (lf 64324987412517) (lf 1135006073083625524) (lf 1098987168514752532) (lf 64324987412517)) (node (lf 48933972369477) (lf 1008916274136809512) (lf 9002920942854914785348) (lf 48933972369477)) (node (lf 16040714415) (lf 9150666030031676768320) (lf 16040714415) (lf 16040714415))) (node (node (lf 1507478) (lf 3195219) (lf 990907373118521426) (lf 1507478)) (node (lf 16711622839) (lf 1135017068199903304) (lf 8117450188125295378468) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 1080958476085723180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298276040563618513076) (lf 8265123247394833252438) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 3408249) (lf 8117315064743311228936) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 5637472272) (lf 801734198066298922) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 864790090139303988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9298289549712696230074) (lf 122609640030228) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335435) (lf 3326211) (lf 891817740988891178) (lf 1335435)) (node (lf 11745419407) (lf 837764099630121004) (lf 828755793682972692) (lf 11745419407)) (node (lf 12249124504285601153092) (lf 1080958476085461032) (lf 8707773031077955321912) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 9298086856935755857978) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3522871) (lf 1004413780731969604) (lf 5301985295)) (node (lf 134702591025331) (lf 1008913531129298998) (lf 1044956066809085972) (lf 134702591025331)) (node (lf 51132995510293) (lf 1008923970718318632) (lf 8117513257211776352326) (lf 51132995510293)) (node (lf 17248952557) (lf 1135017065582329928) (lf 17248952557) (lf 17248952557))) (node (node (lf 1810587) (lf 3473755) (lf 134148203995224) (lf 1810587)) (node (lf 138001260044443) (lf 136352529055820) (lf 9002956954059747770404) (lf 138001260044443)) (node (lf 12839492374438441861204) (lf 9298167914032467279916) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16577880279) (lf 860280996443275272) (lf 16577880279) (lf 16577880279))) (node (node (lf 8486322024707295297670) (lf 3473791) (lf 8560090965708674318344) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 900818886352863248) (lf 882798991359115306) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 981883680853688372) (lf 16443613413) (lf 16443613413)) (node (lf 114852675792886373586534460) (lf 860280998322323492) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1613957) (lf 3178773) (lf 1004411580500721714) (lf 1613957)) (node (lf 63225610018867) (lf 864786796906020910) (lf 1062947375842476052) (lf 63225610018867)) (node (lf 8781650092016033906830) (lf 981883680853491752) (lf 990899676335603772) (lf 8781650092016033906830)) (node (lf 68726792233005) (lf 9150485886046581620800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422740499) (lf 3547567) (lf 1098986069003329604) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 1116994973108994106) (lf 6789167521225479897124) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 783720898799976492) (lf 990907372917162066) (lf 9076798001593970114710)) (node (lf 16846332147) (lf 117653516222540) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237135) (lf 3162467) (lf 1099008066416705644) (lf 1237135)) (node (lf 11658630518499585720364) (lf 123151745450019) (lf 8707628905994274553894) (lf 11658630518499585720364)) (node (lf 12987084341976450695256) (lf 8265042160611307880494) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 113643491687329514818043960) (lf 990896930509520904) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 32438613270539) (lf 107214866432016) (lf 7748515291257270468616) (lf 32438613270539)) (node (lf 57729259987013) (lf 981886979388424208) (lf 828760193877082162) (lf 57729259987013)) (node (lf 16040927463) (lf 8855401024664405458996) (lf 16040927463) (lf 16040927463)) (node (lf 1007735) (lf 945860936114782244) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3309863) (lf 891813887665029176) (lf 1122313)) (node (lf 102816619585683) (lf 864790095440904244) (lf 5906071572) (lf 102816619585683)) (node (lf 63228026216531) (lf 1116994970222805032) (lf 1044956066809086012) (lf 63228026216531)) (node (lf 1135037413930598572) (lf 1008911876090396736) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237015) (lf 3195211) (lf 1098987168514957382) (lf 1237015)) (node (lf 1515577) (lf 1008913531800387648) (lf 7231952429390097743908) (lf 1515577)) (node (lf 1794139) (lf 7379517379178834346028) (lf 1794139) (lf 1794139)) (node (lf 68727329300565) (lf 1135020364117213262) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351717) (lf 3408241) (lf 738665109706276872) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 1117012567442522202) (lf 1098969576328626214) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 8855256909476329340980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056315) (lf 105015306240020) (lf 2056315) (lf 2056315))) (node (node (lf 129205167055019) (lf 136350381572112) (lf 1044909887320686600) (lf 129205167055019)) (node (lf 13490512009) (lf 1117002666804314128) (lf 9002902918560800620594) (lf 13490512009)) (node (lf 66528037642313) (lf 7896071254737473241142) (lf 66528037642313) (lf 66528037642313)) (node (lf 2023615) (lf 860285396503117862) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 17249018049) (lf 1062940778773078054) (lf 155659)) (node (lf 1941677) (lf 119857706909736) (lf 1098968476816801812) (lf 1941677)) (node (lf 99740291233317385788735498) (lf 1135039055815114768) (lf 7453367412465659838520) (lf 99740291233317385788735498)) (node (lf 1117024664621465800) (lf 864793388674187322) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624270987) (lf 3162419) (lf 14965997628) (lf 13624270987)) (node (lf 64325524332597) (lf 864791194952532022) (lf 1044946171204288532) (lf 64325524332597)) (node (lf 64327672045651) (lf 117653516156968) (lf 8707809066472044118084) (lf 64327672045651)) (node (lf 70926084186217) (lf 109956800544840) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3959644179) (lf 3391829) (lf 1044957723190165586) (lf 3959644179)) (node (lf 16711688377) (lf 10939433036) (lf 891802892078989348) (lf 16711688377)) (node (lf 1810525) (lf 8265069181109560524844) (lf 1810525) (lf 1810525)) (node (lf 1135043461982748852) (lf 9298239996915272777818) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 56628540153895) (lf 3506553) (lf 765686707470549000) (lf 56628540153895)) (node (lf 97926681115943859833552900) (lf 138546786926608) (lf 828755793951522858) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 8855301945472603127860) (lf 7047258181) (lf 7047258181)) (node (lf 68727732084797) (lf 120959097602068) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 93464864423978) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 900827139401121836) (lf 990885382684229652) (lf 8781505959233624260750)) (node (lf 1695823) (lf 95663149137960) (lf 1044936275599753272) (lf 1695823)) (node (lf 9224444023324234301610) (lf 8855419042361449857082) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 3506491) (lf 107758045659199) (lf 13892706439)) (node (lf 1098979476296319140) (lf 864793393975787578) (lf 1099005860212703252) (lf 1098979476296319140)) (node (lf 102762974726248130400518164) (lf 1008926169741606952) (lf 1098987168514900038) (lf 102762974726248130400518164)) (node (lf 1974505) (lf 9150548940839411433544) (lf 1974505) (lf 1974505))) (node (node (lf 270351) (lf 3244381) (lf 1062970471157170268) (lf 270351)) (node (lf 1126004372998013082) (lf 113262784577614) (lf 1098968476817227812) (lf 1126004372998013082)) (node (lf 16980386013) (lf 6715425586424339398702) (lf 16980386013) (lf 16980386013)) (node (lf 16577650871) (lf 122604673794056) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338833174537) (lf 10939367491) (lf 8560117987306438590472) (lf 31338833174537)) (node (lf 98531217821735768159698950) (lf 963869282075574288) (lf 8560181056392919564330) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 927840484922605620) (lf 16443547813) (lf 16443547813)) (node (lf 141304224719069) (lf 860288694903832612) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 97862910935090) (lf 4764803079)) (node (lf 63225878470707) (lf 107214061273134) (lf 891813885987192852) (lf 63225878470707)) (node (lf 16175079625) (lf 1135006070465789992) (lf 108857557303356) (lf 16175079625)) (node (lf 110016824881924623630434348) (lf 981890277923455040) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161207443) (lf 3260741) (lf 1004413780866187334) (lf 14161207443)) (node (lf 135802102669491) (lf 900827140743299136) (lf 8117333094534983532580) (lf 135802102669491)) (node (lf 53332287348809) (lf 7379508371979579588652) (lf 8560280157574954451026) (lf 53332287348809)) (node (lf 16577880243) (lf 136347495596108) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362346513) (lf 3309923) (lf 828737101985120264) (lf 4362346513)) (node (lf 1564735) (lf 136352529055828) (lf 7453286337776762372134) (lf 1564735)) (node (lf 12987084341976450662432) (lf 981880382318870574) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 136905775554745) (lf 1062954524547579912) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 90067113590792198824411146) (lf 10939367440) (lf 8707745983091911983112) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 105558217064464) (lf 97862440943666) (lf 57729259986953)) (node (lf 16040911047) (lf 9298140896832749518900) (lf 16040911047) (lf 16040911047)) (node (lf 115457138689183988937637950) (lf 122606553071652) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40133315338245) (lf 3457321) (lf 101161445818424) (lf 40133315338245)) (node (lf 8929043885775664726162) (lf 98966985932852) (lf 134148203708436) (lf 8929043885775664726162)) (node (lf 102157552558725185994768402) (lf 105558753935400) (lf 1099008059235991612) (lf 102157552558725185994768402)) (node (lf 7584211047) (lf 8043744292016778559552) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237139) (lf 3342667) (lf 111057050468426) (lf 1237139)) (node (lf 35737953558569) (lf 1135012670153392192) (lf 8707691955289546227748) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 7379562415175108132908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 112434676557187077582258228) (lf 981902372551442516) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 88253503491431971867082756) (lf 3506545) (lf 738665111585325064) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 1117015865977405536) (lf 9002893904764476096550) (lf 140750441922744)) (node (lf 1876163) (lf 7379535397975390371892) (lf 1876163) (lf 1876163)) (node (lf 8389615675) (lf 12818284564) (lf 8389615675) (lf 8389615675))) (node (node (lf 8633859947400709554314) (lf 107213926793256) (lf 8707908112678497615880) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 136347495530512) (lf 945853784188928050) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 9150449851752004452406) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8658067577) (lf 1004403883113906214) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1099000915765919782) (lf 1204357)) (node (lf 61026049810471) (lf 131954482479144) (lf 91263491948564) (lf 61026049810471)) (node (lf 981897982089117834) (lf 864785690750451752) (lf 8560172056890246201400) (lf 981897982089117834)) (node (lf 7315742795) (lf 8855301948771138011194) (lf 7315742795) (lf 7315742795))) (node (node (lf 1417355) (lf 3326259) (lf 129757338239036) (lf 1417355)) (node (lf 33538661720085) (lf 100066497495094) (lf 990907372917112852) (lf 33538661720085)) (node (lf 64327135158293) (lf 138546787221544) (lf 1062957271447437380) (lf 64327135158293)) (node (lf 1657395039200723048) (lf 1117002666804346952) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1269899) (lf 3424599) (lf 1098993765584724050) (lf 1269899)) (node (lf 33539064487963) (lf 119857706909772) (lf 909817290588504100) (lf 33539064487963)) (node (lf 51133398294605) (lf 1080958476085788716) (lf 51133398294605) (lf 51133398294605)) (node (lf 7986896951) (lf 12818571284) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811084653856798556166) (lf 3375485) (lf 8707628889501600137224) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1008900880973791248) (lf 8707691958588081111082) (lf 1026930679425286276)) (node (lf 7315693605) (lf 900818887158333492) (lf 7315693605) (lf 7315693605)) (node (lf 68727329366077) (lf 127558314950676) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 1098971775352168490) (lf 4630585349)) (node (lf 16174817453) (lf 963877534184423468) (lf 828760191729549332) (lf 16174817453)) (node (lf 12322920488879339945998) (lf 819754091852234792) (lf 8707854095871248138296) (lf 12322920488879339945998)) (node (lf 68726792478797) (lf 9298167921729048674362) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1224996691971784712) (lf 3277117) (lf 990899676537126980) (lf 1224996691971784712)) (node (lf 134152768102564) (lf 102265520750650) (lf 6789149506826970382372) (lf 134152768102564)) (node (lf 103367511432038939215151126) (lf 1117015860944044072) (lf 945866978328461386) (lf 103367511432038939215151126)) (node (lf 8255348851) (lf 8855446071655795523656) (lf 8255348851) (lf 8255348851))) (node (node (lf 188431) (lf 3318163) (lf 1062977068226936936) (lf 188431)) (node (lf 68723839311931) (lf 1008919579315667022) (lf 9003056033251550101540) (lf 68723839311931)) (node (lf 778331) (lf 8264952088618760306734) (lf 778331) (lf 778331)) (node (lf 70926621122649) (lf 891817738707189768) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 57728185999397) (lf 94568939094032) (lf 945830694041911304) (lf 57728185999397)) (node (lf 118211393151111) (lf 1116991671687872528) (lf 1062942977796276266) (lf 118211393151111)) (node (lf 7449944167) (lf 9298086853637220974644) (lf 7449944167) (lf 7449944167)) (node (lf 1153060609606975708) (lf 882810541331480612) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1044957721042681906) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 981880387217866798) (lf 990893079265738772) (lf 92487031301390908245950482)) (node (lf 131956429406408) (lf 100061195714600) (lf 990902974870536252) (lf 131956429406408)) (node (lf 139104127639725) (lf 1135012667535753280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 945853788618670227) (lf 3211591) (lf 122608834773062) (lf 945853788618670227)) (node (lf 135801968418983) (lf 927848738507571264) (lf 801730897652367396) (lf 135801968418983)) (node (lf 66526963769429) (lf 7896017206044386557996) (lf 1062977062656868440) (lf 66526963769429)) (node (lf 2007157) (lf 1135026961187029068) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 3309929) (lf 945830694041583624) (lf 303139)) (node (lf 516143) (lf 981902379597906006) (lf 9002812839971183280166) (lf 516143)) (node (lf 876645) (lf 1135002771931168814) (lf 876645) (lf 876645)) (node (lf 136905641238713) (lf 105014366601236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 90068884532267569981440010) (lf 10939432976) (lf 8560181037701221892104) (lf 90068884532267569981440010)) (node (lf 57730333745161) (lf 1008911876090232848) (lf 1098976173398392882) (lf 57730333745161)) (node (lf 15503777959) (lf 9150666023434607001652) (lf 15503777959) (lf 15503777959)) (node (lf 2105567) (lf 1044925280483532836) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9740205152082650513412) (lf 3195179) (lf 1098979471933562936) (lf 9740205152082650513412)) (node (lf 33538930286643) (lf 981891933230809140) (lf 107758045659156) (lf 33538930286643)) (node (lf 120410953375891) (lf 1080969471201902632) (lf 8117459212916736180292) (lf 120410953375891)) (node (lf 16175194347) (lf 9298122889031309770816) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 3490125) (lf 1044957722653294666) (lf 12282159251)) (node (lf 66524816023605) (lf 109964249694280) (lf 90165859549220) (lf 66524816023605)) (node (lf 121510733439131) (lf 900814489111822380) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104933028083) (lf 1008926169741606996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414894044026257412) (lf 3195253) (lf 9002749773083725561864) (lf 88255274414894044026257412)) (node (lf 614467) (lf 1135039058432458864) (lf 1098969576328855590) (lf 614467)) (node (lf 1892547) (lf 8043618184630142189620) (lf 1892547) (lf 1892547)) (node (lf 16980599019) (lf 122608700391444) (lf 16980599019) (lf 16980599019))) (node (node (lf 33538124898341) (lf 98966985670696) (lf 765702099425329172) (lf 33538124898341)) (node (lf 50033081294923) (lf 117653516222480) (lf 1098976173398622258) (lf 50033081294923)) (node (lf 108807751488355205353373736) (lf 100061195894838) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 8658034801) (lf 1004410480183771174) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 122606955495466) (lf 1204359)) (node (lf 11142328850567594819598) (lf 138549404860456) (lf 91265370996756) (lf 11142328850567594819598)) (node (lf 51132458688581) (lf 94563637493800) (lf 8560181064089500958776) (lf 51132458688581)) (node (lf 16846266603) (lf 9298059835337991585850) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973579) (lf 3408183) (lf 891820484734795844) (lf 1140973579)) (node (lf 93091568025198314593337380) (lf 107214598209590) (lf 120952453791764) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 123151745450024) (lf 8707908145663846449220) (lf 64327403610181)) (node (lf 16175194345) (lf 963880277192114248) (lf 16175194345) (lf 16175194345))) (node (node (lf 14698111123) (lf 3293529) (lf 127558314950744) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 131952334995532) (lf 945846087607533604) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 9150548925446248644652) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130803) (lf 860277697908342792) (lf 16712130803) (lf 16712130803))) (node (node (lf 819750800901554310) (lf 3359103) (lf 7453286321284087955464) (lf 819750800901554310)) (node (lf 56630151028807) (lf 864786790262095888) (lf 1044928579018129450) (lf 56630151028807)) (node (lf 15906709733) (lf 9150485879449511854132) (lf 15906709733) (lf 15906709733)) (node (lf 114852675792889672658419772) (lf 134153237331988) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122437) (lf 3457297) (lf 882810542271004722) (lf 1122437)) (node (lf 16107700398) (lf 810743601377476654) (lf 909824986230177812) (lf 16107700398)) (node (lf 13893197967) (lf 98961147199528) (lf 9003074058645175894072) (lf 13893197967)) (node (lf 68727060930605) (lf 7896107289032050409536) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 149535729000456) (lf 3440961) (lf 1062957277017636932) (lf 149535729000456)) (node (lf 30239992635415) (lf 981886984287633466) (lf 8117315080136474017828) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 1135043453861691432) (lf 1098989367538155594) (lf 1108007568553951430)) (node (lf 8255332435) (lf 9298276015816687157320) (lf 8255332435) (lf 8255332435))) (node (node (lf 1269911) (lf 3473761) (lf 1099005860212703327) (lf 1269911)) (node (lf 35738221977645) (lf 1135020368882270286) (lf 765703200144965670) (lf 35738221977645)) (node (lf 1827035) (lf 837765193840148526) (lf 1827035) (lf 1827035)) (node (lf 66527500640313) (lf 909801897895477256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10920940896786378440712) (lf 107214463729680) (lf 1062924286098374664) (lf 10920940896786378440712)) (node (lf 8486466154191170060422) (lf 1008906378532012048) (lf 8707908131370195288106) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1080962874132299828) (lf 7449927751) (lf 7449927751)) (node (lf 1056891) (lf 891802892548751396) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 122607895019576) (lf 11208417415)) (node (lf 100617462112403) (lf 1116988376039227438) (lf 107756703416340) (lf 100617462112403)) (node (lf 63227757764691) (lf 1135007169977434152) (lf 120952453791804) (lf 63227757764691)) (node (lf 1135039063399416036) (lf 9150512907644345892928) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1243039680132456466) (lf 3342663) (lf 1044957722384859206) (lf 1243039680132456466)) (node (lf 9076653869361651925158) (lf 963877535526600768) (lf 8560090981101837107236) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 9150395803058917769260) (lf 9003074085033454960744) (lf 12691792317210438565960)) (node (lf 64329148440629) (lf 963883575726997582) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351843) (lf 3260781) (lf 6125057697579801018376) (lf 1351843)) (node (lf 1564847) (lf 1135024766928781398) (lf 882796790993616934) (lf 1564847)) (node (lf 942183) (lf 819754093328646196) (lf 942183) (lf 942183)) (node (lf 1153058410315284664) (lf 122606686879764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102815948431499) (lf 119859854393360) (lf 8560199052099731406856) (lf 102815948431499)) (node (lf 12101532535098123517960) (lf 109956263641104) (lf 8707746006181656166450) (lf 12101532535098123517960)) (node (lf 62129454243881) (lf 7379562420672666271798) (lf 62129454243881) (lf 62129454243881)) (node (lf 2056415) (lf 1098983323445657636) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1138699) (lf 3326251) (lf 108864469516348) (lf 1138699)) (node (lf 33538661834789) (lf 1116991671687872547) (lf 1098986069003108372) (lf 33538661834789)) (node (lf 1089988771729391762) (lf 927851479636181032) (lf 7748542345840383574084) (lf 1089988771729391762)) (node (lf 16040943823) (lf 9298140903429819285568) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 3457359) (lf 1099000918181838922) (lf 14429905047)) (node (lf 12416639157) (lf 1008916274136809539) (lf 7305793448880598712356) (lf 12416639157)) (node (lf 120410684874907) (lf 9298059827641410191404) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104933028021) (lf 1080987063388209236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810742502000967812) (lf 3342709) (lf 7231871349203642138632) (lf 810742502000967812)) (node (lf 1663171) (lf 102258474024976) (lf 801734196187250730) (lf 1663171)) (node (lf 1925283) (lf 9297996781644673400884) (lf 1925283) (lf 1925283)) (node (lf 16846315707) (lf 111057050353684) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351139264859291684) (lf 105564055535656) (lf 882795691481792532) (lf 1351139264859291684)) (node (lf 50032947060747) (lf 136347495596048) (lf 8707908135768241799218) (lf 50032947060747)) (node (lf 136905372803301) (lf 1008906378532257846) (lf 136905372803301) (lf 136905372803301)) (node (lf 8657969217) (lf 1004418176765280294) (lf 8657969217) (lf 8657969217)))))))
set_option maxRecDepth 524288 in
private def p35696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23542dd8375073e50cc2c4856f0ada0f1c1d6838d0962124c23f9428ab0b0164a0e85bb00ae4d6442b881910c6012c0ac81ad032e084c2b8856b03de12ec10594308977015c9ac81ad02ce004c1cf85db0b1215bc31885b309760f0c1c95583853254ce3cb86f28977216440d895510ae206446a8059283a16ec1ba804b075617c4217868b07da114a1cfc5890ade15ac2d385af0b5a50c4974941306e600f41cf95332b06215c42c885f0976206440d88250aba185c30c88d512aa2344a109395071618cc20c85f12af206b4ab391ad00ae4d62ac1c5af25d216b4a09803d02ae1624ac1817724aa0a5ca02556baad621d2ac1c5af25d2169cac0d57f286154ce1cf85af25d216b4a09803d06e6055c2d394310b1215bc2b483c3078e0f54a0e91ad00b20ef4217843b2842108430b84bb2a664e54ab3817382e655fe0fe9404aacf15c42b481ad2acd54ce30b808303f2102ca7488e50bd620644ad864c873f16bc97485ad282600f41b985a728621624abe953307160f0c1cf55338b5e4ba42d394312ac201fc00e85ad282600f40ab85890ae215a446488d11032209443a885f29d206b49ac81a30442084ca999394aafb1084ab844bb89764952abdc4192af310bc21d941d0b76013c1d544bb90be20944688857103223942d792e90b5a504c01e83730b4250bc2c4856f0ada15a483690712af25084210838f071612541e183c707aa50a4a0e91ad00b20ef41df84bb085e110c20384e70902034c0a655798b5a504c2b7856b2af655e420d557b8b5e4ba42d69413007a0dcc2d0942f0b1215bc2b4838d07860f1c1ea941d235a10ec02c83bcaaf3125425395289213242425484972a5350b42799428921324244bd95290de61e54a165577904225ec3795575853250121cfc39f2ae3022ca10439faae60dcc2c4856900fe00a400e9571119223344688819103e2094472894712ba217caba942f0b4a167c2d092e9286250cc0ab95610c2e19440bb840b0dba10bc2b383bd073e5072abac01d002a0f5403e91acaae700ec92a557186e616242b4807f00520074aab94330b4e16842d79431285e4ba430b83c72ac250741de842f0816239440c885712b655bea7485eb0c9955b6472956b93262322ab4c7972809559e9ac95658442068aaaec6b92ab9558e13893c6aac307e4aafc089272955762409428aab700a400a8392aab3007400a807caaaf0dcc92a95558b3200ec255838e873316042b68398aaa71b4c3c28270aaa3125caa0c0c501c554f62cd829d02ed54d639780ff098554be4d08938aa53139c279942906f21ae40628472aa2b217446bc96310991d4e3a687530fd5194e1bf88d68c9f1734168805f0349155e32985570c9d235e3168095083121de3c1832a800f001c002955090d302240c1c22103dd0026004886903060dec0188399006a00cc2d4920c90d321a40c1c03102be060c2d8952e830700c401b820d02be00cc0c1927c90cb223c4c989748f7b550443141838b56060a004c0a300de01b40528035006600c443287bd10d20dec00481f5040a54f2004c58b006a00cc018809b0112022c8fb92032a2a48042dd952911aa235c40c881b12a621dc47385f12a6a1904004551586f65452a98c5430d0e111a967c1fb259d54761bd83928f7b219401a8033006254741ca920a8f771eec3e887bcaa3b2194434c037006a00cc8ff486590d254c443240098012000ca8e55518d76095a432c20d02be00dc01980670062026c00e8089011648ac93993a510ca48640bf9545030615a40d2554581e60bfc08148658b16002400185bd2a8a218c43288191036254c43b88e70be254d4320840a90d354c4aa84829905221a2433c86711bb24dc46e5551841a00c401980372a3649eaa88d51110e9553e3e78697133e55364d08964aa97264c4725549aa3e21daaa3c81911a9551600380010b7a065aa90c007000a0a0ca90554386f616c41cc55419326254a47ac96d11e954fe107932caa7b47dca9a88771036235ca949515240154ee4c98874aa7307ec97955378b520e62a9ac007000654ce30c81d2aa6316c40af80312a5f08340c1552d81ea05329d2c6190c2e4e92a95c821121154a600480012a4f16ec1d5552590362552a91c5f30abe1baaa90c3150d760962449c8211125547e40d88d6aa3b185c205551b8b4a5422a8cc37b072d545e1bd8398aa2b0f841c95513881623b443e55119326256a1cac5a306f60fac1ca550f86f616b41cc550d8d5e182aa85c15f02fd23b641288ecaa13057c0c155079326218aa82c89110f3260443c418782be061aa81c0bf2a0324fc41fc96d107d19a607c80fd005d1996334856b0cc953fe07d80f7005d53f607880ef005d53ee3bc811b0a1153e605180bca9ef191c21554f580c60692a79c8a91342265a6f7c35106d120ae3fe8537014605442a6870f927e20ac41f80ba8e131c3c2b6870898bb37bc17b82e905ea31726f7d4f31bde0bac63c54f385da0be46284bf797fe2fec2688bf6a9e303cc08454ef822e046c20d54ed878e0f541e891d4a9d3055c0b954e7a9d2539ca7692fd04f24f5aa74d4e9051e09dc14592e2a9db09f414992d6a9d713a458c54e7a9ce53a6a74828305324b52a74d2f104fe4f22a73d2e5278a0a1ca0554e5808e0e6294bc48709324a5aa71c37309420e22a70c15306cd) (ReplayFast.packedGroup 6 0x60c9ac804d0b7a05f497481b902ae24242b8856b03ea07e4ab0939502e607bc42b82131032218c0cb4183872646b40be92e90372055c48488d528420e7ca1985890ae215b435b85a92862185c0c194e910ae217440c882110ea21343b28205272a501404181d505320c5418993c724aa0adcaa8827101aa50a2416c04f00ed1d961c991ad02fa4ba40dc89090b121adc2d49431030653a442d881f12ba22d442b881910ea2354a10861702ae0e7ca198765272a020c0e982132ad2185c325868b047a0d8492a9405053a0d323b2c5710ad621a20c1c5710ad607d40fc956103064e5235bc393235a05f497481b902ae24241cf94330b12561c1c991ad28260f541cf890911aa50841bb94330b12217c41288d12a520e3235ac15710ae23244a98175071a1b942f942d782b216f40d9804d032e56342f8417d99220e4c8d6890911aa50841bb85ab286216c4a0984210c2e0f542c4838b11922064466881f12ba251c1cf94330c9205f42f485dd140a556cab3417d872646b448488d528420ddc2d594310b62504c210861707aa16241c588c9103223940be807f081610bc20684e7004a007448285db073e1d84a19856f0ada15a474b83f3078255d42c48393235a242446a942106ee16c4a0983d50b5650c430b84210716232440c88e500fe10342738025073e50cc2b7856d2ab905f61c991ad0b62504c1ea890911aa50841bb85890b5650c4210838b119a207c4ae88c91032251c30b85db073e1d84a1985710ade15b42b4906d20e241ac837882d03664d64a9195690c9217a43468b231d2e3b74ab383f30d6a1adc35d959d00c653d49e3802f02fa1d940d182d704e208a4a97c77b0fd51d963f68809100e395476c87cf02a6153ca97899e8ec31d943e98760aa470e4c8d6882d0b62504c1ea890911aa50841bb85890b5650c4210838b119a207c4ae8617073e50cc2ef95690c9120b61c991ad0b62504c1ea890911aa50841bb85890b5650c4210838b119a207c4ae88cb1036255430b839f286641ac837882d1922557c2ee9522aabf0e4c2d891ad12122354a1085ab2862504c21083d5073e50cc1bb85890716232c40d8955140a232440c89472ace17ccaadc6d91919548e2c48393235a242446a942106ee16c4a0983d50b5650c4210838b119e20844bd88cb103625541cf94332a52548a648c5ab28620e7cab49432905b16242f885f70c9216e42db87350f2a1e2c3e7899f105a24e42a38c9318fa113c6484909806e00d4ac4941291ab022c2b7856b11aa0dd4a0e843b083123560458393235a16242b7856b1212504c2d885a925d250c40dc841911aa55fca7448d590ae206446a957908760f3ca0e5557809601da484c39f2866022c1c991ad07aa2424464881911aa15bc2b5957aaa5312ac92a49098b1215bc2b5838d094a124ca94841a8ac706e4a7443938726158c48494128ac70e4c2b195708acb551c4644563873e50ccaad86bb278e15942b0839300fe00942c485710ada02249ca8563084250c42d5957325d2555ca02958b10ae206443a81d506260adc138555783ee50122b1c393073e50ccaad86b92852158c2b0807f004a15bc2b6955711922064472840d09ce1202aadc3932abe556ca1885ab25d2055cab9839300fe00941cf94330b1215c42b6940503ee562c42b881910ea022ca10861b03aa0c4c18a82b72ac5556e1c9839f2866556c97485b1282655f4aab88c9103255c430b83932ab64ba42d894132afa0dcc03f801d0b1223944a3840b085e5614a0e85bb0ace056caaf55858ade15a41f383bcaaeb120425885b128260dcca14849308e2031492a555b8c620e4c1cf85db02ce16cc484c3ed2ab512ee4ad8993128d0e4e1cf94330b1215c42b7856b0976561497481572aea5664a0985a9008650c40179255007256741c993590b7a05cc42b885d103220844a389092acf0ddc30b856687270e7ca1984bb0ae215bcac292e92aea5664a098043005e567492a80390b5250c40ab85890ad615a41c9956703464e54109861903f205dc42b885d1032208443a81d3010624264849420ab3b1ae435d942901aa4f1aab2c79509521bca1c9d58525d2495401c839f286655d40ab858902ea215c40c894710ba20842b795992826010c2d494312aca4e5430c959d28420ddc2b385bb072556762c4856f0ad62426484841aaacb12ec2b885692ac90e4ea0e83e30725566e30b864cab3300fcacc885d10422134ac292e9007a12ec1cf94330ae215bc01780c124aa12ac0705599ab0a4ba401e81570b1205dcacbc1f52b2b00fc04d558b82ae0a640fb8176ab0b15c42b7804129fa041a25dc4bb280955ce2d585a925d200f4a0944bbab0a015c9ac8159073e50cc2c4957325d206b401e8299282616a4a1884bb03fa05c2ab9d5850b6255cca095585ab0a562c974820d0026026aac9c38b0ca25646466958f93022572ac6c2130d1608eaac5c05726b205641cf94330b1206b4ac3d57502e905ce0ac85890b6216a49749431035a05caac2c059283a012c00f958728265614ac4c5b125d1561600f804b00b25074ac394130b5250c442b8819128e21d4431805726b205642dd8375073e50cc2c485710ade15b42b5906d035a066415c9585272a18640fc85670d764f1c139831303aa020ca10841b29de1e14197558790be209446888571032)) (q (ReplayFast.packedGroup 6 0x58c0f741ed82c607b2282c53f0a090e461bd8390883b0dfc20e441786fe105a20ac37f08290b7e1ae82de85c70d7417142e586ba0b9223dc38108f50cc61ad833086570d6c195432986b60ca20d2c161034906860b081a0834f05840d341f182c607c2135c16504d509be0b2826e89070e04241447d870211f20cfc161033d0efe1be83be898f150426344c58a821312261c54109850b761ae82dc85c30d74170427382ca09ca136c16504d909c60b2827083e7058c0f943c186fa0f021dec37d07790ee61be83b887770df41dd441986fe106220dc37f083512061c08480897f150425f44c18a8213022a9c53d0aa5143629f850c8a1314fc28445078a7e141a285c53f0a1553be1bf94eeac430df4b1455fd860e5882afcc5ab2bf957b61c095ecabbf058caef45858b0a57e2ae0c15f2b8154d62a095349037059440d4395808e0e52327c1610c9d590e061958984ae56240715641a86606942e683f28347175c0d1563f80760e32b1ed5b9071958ee2d086090aea1c1a436c98b10d922864c588a0ac73076419456378de258d61c6963391a225f29b7c0c32c014da69b4936eac63088c04681eeac5f213c4be562d8baa17343ae562b8caa19642c3562980c6175c1e05627815a02a4017438d86e60e32b12c01b0ade5422b11c5770046548ab10c35d0e4a03cc170561f8a6a20042a5561d8206025c03c802eac37586c24484a3093e49d2b0dd61b092e124c93b561ba52a12aca4456198ef214b43db447f870211fa9b4d619243a12ac9b45619892e124c90c561781ea0ecab0ac15f008257bc2b49508ac27167c306561182261dcc22e84ecac1f1dec1955209a4124c0c8ff8491260d583626b84cd1ce1153e29a854e994f135c2668ca6872f010c1cb560b8b9a1832b04c6790cee161ab03c35d01e60b72b02c93d1313262c4c456038b9a1822afdc5ab2bf556de2d895b6a92349fca4c848b292158061b9803b01c256e41c6447f8daa11fa9b9c8050cb61ed21d9c5410e560ecc262536fa4464dcc24a936eabff3e8488c8495219111fe06a847eabfb0114afdc2112a1157e62bb8023034957de29e88070aa50cb61ad832c90ff22e443f55f58296040aaf9c1032be304fc09455ef80ae0692af6c53f0a8211eaaf5c5d50ba21faaaf4c1d90655095e0ae8256a6431dec1965209a64248142469208a643129c24a932090432014410436f90120dbaaf3c38108fd255e2dd804f0be601dc4ab8835926e20d2969c1fb01124b4aaf2c0f305c555360b085cd03412216aa68884abc7028c10f432f86b60cbaaf0c35b0ef60cbaaefc62d012a07c2aeec52f08b1576e3f786e30f4157662c785f2abaf1a143408586abab12cc271438986e60e22ae9c3f308820f02ae8d5d1292a0f3ca3a55d187aa0f24a5555cf87aa163c1c655cd8fb61f443b155cb81ea130aa89c3770c36544cae355c9827e0412ae3c15b01060752ae2c595071d234649b88d0ab8704fc08455c18b6201240c255bf818a00e414e84972a7a56f6a8a80e0909f24dc427417f808a05faaddc16501e203340d2857504dd56e6469885191722142adbc0492a1156d62b985750f0d50ce2eb9432ab67167c2e6952883371f843ee819b045d56c626b854aab5f0d6440a836eab5b20243dc55ab82a256a6051870eab4f19cc1ab80a3043956963d186951332266c4b343698fe60d440a9834306d1568e339863f0d2956863fa8366ab3f14d43fe854c85af164c01a82d6ab3b164c3cb8650ab3354ec42b558d8d76128c06180e104ae56264478846ab0f54a440187eaab0b0df42a18541078155fe3a887590fd555f625180e0aaf7020c0e948658d76128c06186f310ca0962447c993111d55e6abc859b0b2e528aabcd30b0b264c32abac0d509050b1e1aa82c690c70d444315573806e0e2a0d1c16100c608a40d15571859650caab4c5a52acf082446a55638116105aab0c11b022e105aaafc9a11109557634b955baa9a23eaa94c7770eea161aa91c161034553d60458418a8670584a7a542d86b20dba838c5a10eae1822836c4ed026a02ea835c7790a5a1ee2648c6730d2d2c8e339818b043d2816045841a92bb14d40a988630a9a2556461894192862502484c5a511cb083446ac0452a1121d61aa82ef10c7054c1b5484d81e60c0c08448318ee6044c18f482586b61e0c410c6770fd5207e29f835b0f0a1faa40dc6d501aa09ba25dc5670976194240cc2890956030c07147658b2205d235bc5c500a20eb21cfc85907272654418417d87e201f20b9c58902e650bc2d292e90b3e50c42d094330b46504c01e817d280a0b5e0ab8183853207f40bb417da80a217c41288d110ba20844bd8173285e168ca0983730b4a4ba401e85a1286616240be9529071d05f60b9942f0b4250cc2d194130b3e50c42d292e90b1215bc2b584212afa1094a10942d2a52106cac184f30d7250a20b9c5890bb60e7ca198393235a242446a942106ee05f497481570372060c9ac85bd02e6504c2d983d50d6a2064431958707aa216440d8955041e0b5a0b9c393235a060c9ac804d0b7a05f497481b902ae242446a9421073e50cc2c485710ada16a4a18861702e653a442b885b280a206440f87970532218c4a388b512ba192c0cb81992ace1a2c10982b90d7656749e38273047e0c4c1b0834882e716a4a188393235a) (q (ReplayFast.packedGroup 6 0xd445418a7f0a1e14ac6e68dc10eda5b2c1fb838511fa240c47f88f3124a210c44688c50f9e109c83689a506d60af42e186bd0c6e190c22e871cada323ec21b56cf8a42144c6ed8dcd100a196c83556cd8e4e1faab65c3f70cea10dab64c77f065a1b3e36787eaad8f19d410e56c58be65b0ea928858ad8353bc22356bf918625042a756bd846e313466f818b038a35a46be872f103d5aee05d95bf108219c44b78db50d2611242f58d9ead73028c33995bead6f028c05d56b58fc608bab59c7f30a995ac649f896b107e24e4aaf80a30ce632444d281b301795abe31181ecaa5b1504a96471d8e3a159ab56c7f52d5737bcb54c7a32d4f258c45e56a591f610dc1fa83f71b9a1de428556a3829e5a2ab50d6751b555a7e0a99646ad3b011ca8e569b90c2234ab4cd5010a9d5a5e3b983f709dd07760ee862ead2b53fc17155bbab7602eab49c7850a195a4638d80ed09715a3e07982e0acdb19c4b36568d81465a2e6f7967701755a26b348694ad0f051c08256858cea36d2b41c0572a455a062e695228a17046c285567f8ce210dab3ec073017959e63b684eeaccf1fc4b3c95c68d331dbca938673038a2594aaf88a92cce0872349c6990f861a4ab3cc93b127e258c4b59678acf71ffc6f756798f461f2434a56779082230ab3ac51d1b8159ce4008deeace301040c256479002591ab37c10b01e60c42b36c0a5086d59ae4b58696ac670e1cb1986f4acd323144b85667826a0c82b32d5e900f9598e3388696acc31534b2fc94112dd597647d8838acb719d410f56598b9a57bab2bc0bd2cab56ec34b5653aa56233ab28c7a32c9f258c49d564dab8e592ea8080bcac9302946da56479bde591646189410a9959064688844ac7321fc42956118b4a0612a81c1512a061532af4c05300aa0532af2c8231089578e2cf8608ab9f13246e055c5aa06571aadfc0bb0d2a56ee4218970ab671664b1b55b18b3e580aad1c3b10989568605280bcab270104a85558d807658daac5c0d50daa09c2836c53720d91ad62cc86b4ab070dccac9482b8a2620aaabec1612c8155ee1ae95e492af0f3c4ab486582ba2192ab9c15d2b195246b0d9490a5a707f49695565806655f2a9ec7f92b61549e3f895a2aa27164cab254e38b36560a4aec35112b953861ad9638935714dcb0849a9806e573a410c7771041269e0419512934b0d5caf149a386be57a24d0c0f32b75267e0b095b293370d44ad0499982ae56fa4cac3732b89264e1b995729317186cabd498386ea549a4c0c0392a7925b62cd958a8ecb055c3b24875900221d240cc03b1031250e01f817c90d3058c434425582ba09520b7c15702dd0dae1a8836a843b0d5c10e41d182b607420eac15b03a9075e0ad81d683a7056c0e9440f86ee103a49bc14f29f1153629a854c874f0dd41d343ad86ea0eb2164c355059106660ac8198832f05640cb419582b2065210fc357043d08661ab821888170ddc20542c586aa0b12161c3550585086e1ab821a82eb055c0ba417182ae05c20e7c15b039d05de0ab817684b7057412d425982ba0962494c35129c10d9e1a8836686cb0d441b2436386a20d8a1c5c3730715231e01d94e2870f0dcc1c3438f86e60e3a238c37908e10ea61ba83a887570dd41d543af86ea0eba236c37908d911be1bc846e89df14dc27744378a7610da275c53709d5032e46380ca918b231c46248b1918e22c2453c8c7114d2236463888c90e7231c4394843918e210a09ec943027923de4a188f69203250c48048e3928624a2420c943108122e64a188e2802322e400848619172218241bc8b9106d225e45c8896904724dc4114933926e24ca48fc937123d242e49b890a92d725b44b548ff92da23fa444c96d111121be4b6886e8d87262c36149119316244244dc98b1135245e4c5891691c3262c470496393362662492c99b1249243e4cd890e91e7266c47948ab933622aa440c99b1101252e4d0894a9247268449149139342244a47dc9a111f522a64d088a8913b268444e471d92c61c724bdc96312f524c64b18930923b258c48e48b792c622da497c981125d23a64c088e8916b260445a491b932a246a42ac99310a9205e4c98816920b264c48247cf934e1f3a4b9c9ab0f9d25464d187ce929f26a43e7494d934a1f3a4a5c99f0f9d1c764c1871c8d8725cc3614567929a159a4a4c94b0acd251e4a4856690ab251c2b3485392a2159a422c94f0acd04f642a813c904f214c09e40cb908a032a008c8270021208e4118010903b20740084817902e00420c1c1570b26060a18fc353063d0c861a9832089e314dc27844ed8a6e13b225bc539096d12e629c84b8886b14ec21a44398a7610e2204c377081110361bb840c880f0ddc203447386f211ca2a5c5350a95151e29a85468a9314d42a4529789424a5ab18c1632c6154de1bd9536ac3f054cb0f560f86b6583a1cbc37b072d0dbe1ac836eabdf0584af754e586f65392ae5c5412b954c861ad9320ac530c24a1655718bae55c20bfc15f02fd571e0a8959e90c72004431419b8c36571a056c0ad033555861bf9560aac70dfcab155758daa55d2502c37f140955561b99554aaa70594aa9483186a620c2a7ac37f29e91ade1ba86b68733011c1cc487786b621daa7dc52d29f508be1af822e830b057c0c2418182be0602223c543088d07ae0b181ea83df) (ReplayFast.packedGroup 6 0xd6c1ae80c1018609ac7f34fedae6a1f643f38fed0ebd5cfe62182ef1b0d5ce62d183969fdb3fb4b968fa32e7206dc805973d86be0d64b9dc6af047d5ce6b95973502921f643f38763021216841f88c3d072e310c7f98385187d5cdea8096f6ae5b5cbcb9a87d90fce1d6c0a485a52e595cd6b95835d06b2087c1888fed05e20bcc61d57338fb21f9c3ad573184fe3fc2b97c1490b5e5cb60c2804102095caeb918fe72e4e3d7414282891f46404cb94c0410b5e0612b91c35b06ba5c8ab93c14902095c96805875720255c8e136826b0ada1b2c00b8f5d030a404c14e8fa2ae430d741af971f80ae067ab8ec34113355c6e1a9876f12955c66b8c8d81066e35bab8cc33b06823822b8bc33701da1c6c12282e9058e266c44e88baae2b1ffcb515713ad3653a2a5cc38115a62b5c56f8ae315b611741fb851729711b3e36986ceae2300e40b7570f8b5a0e42b86c0f50aa61f4c262570b8e26134c3a056a18bb65a841f9570981ea0412b83c067017d5c161e895d8ae0701dc1cf8174ad731fccb5c5701901a154ab7fd67706d55bf63b7831eadf71fcc28a854cadf32004b7b4a8182a22a02b7bc1510a9d5bd638d80ed05915bce45088acade322ac4a856ef90c2214ab76c59d07195baea7f802f04be0b82b74c6710d2950fea1f943b0e7a537aa1fc7390e7e50fab73c5e71969598e2f49662adcb03fc26356e38e261d12067c0d3019e0532b70c3ed1b995b7e1f8860e9c5f1dbc3b68e2eadbb0d6c08c814cadb7046419756a581da5a92b6cc8ab11795b5e04496d4a6cb4d941c556d58c4607bab39c1532ce5184608c93208c1f183c2b48610884f046421348438ffa05444214827904e02eab69c04d03315b3e09983208f471db43d156c9848a20c2b5ec0ff09895aee07a84c4ad73152cb2787a0ad63229c4b9450787020dfc28356ab823204a2b52c71b058d5a8603380bcacbb597405e56678c7e599ab4ac04d0b7a5792b45c0f52b455a16a928946aceb213c43e564990da06fa087c10f063d5876411887ca6cb17cc836d5251195376e02395369baf0d6cb644dd3a8ca499c25594449b9b010ca8e4dc98ba60efa6e0d36503564bea6dac0f3020d36ae2b5857b0e15367e2d781809b23542c0c080150ad607ba6bec917127935a60e1832e9a7316843854cdf92d61a4a626d5a90a992ede492893a950b0c0cad74a81814a02ea481c68b047d23e6b4d838c908719c405295be8e3b1694306442783b2578215ec115022e00ba10fcbb712060af435886a1089e11346d58d9f1b6a0294213814f1b22087c626883900e602e2213c4270aa5087e47d955f046a34e433a96c7043e5b2c21c8dcd073a5af46e44427814a109c66f871d0176210c47c44278a5e376c11b82331b22109c69c42bd92062edc15e814f1b2220542a98903176e0af4626812b025e36ac6eb850f0a5614bc6e68dc11bb61db43f8863d150236d42248d9f00e617ac1c2869312d225bc4b388e111c6258c1ef84ed09121e7215ec903057a1fb46eb87f11bb60b562978552857b36ac6eb8903176e0af466f864105aa02946da84491b3e31342f5807315090b565db8dd71b560af466f864112065aec62642bd9b56375c4818bb7189a0b5415e80a51b6a11246cf85eb00e659d431e8a858d2625bc42080be857b0b5415e8d3904623644626835f1b56375c481853d176e2a1422480b11b3e17ac03980bd107e2104460896f06d61a4c17382ef0c6218f46b48ddb01e6201c3dc814d0fb61dd43bd811504e25a3a542c2d51b56375c5db8db50ce2587216ac2bd1a7208c46c8835f1b56375c481853d0a1e14ac2978dcd1bb618f43b696ab066e35f408c94e103b20cbc3ee877f150a02740a6822f019a0b541374a85920614bc6ed8dab1bae18f462696bb176d2a0633883f72c910af66d58dd712062edc6e98d9120da0af2413c83f104d0af633980a306ae2a145408099012e083cadf80bb0c7a20e441f8ddb2abe2304403906b0f7226941b58dcd0fb61d9c0c482e70a6e252c15e96951ad159d6afb8ddaac931a54aad8436ac3b56fc05d863d10725a946ed55c3924a23f2836cdd7176e36ac481852f1bb618f4b5c4dd39bae19cc5db80a31b56240c40a8c4d1ba6367c2248db50aa619cc295852f1b9a376cb65863d11f6259434a4dd38bd601ccb2b4903976e374c0a889030d621aac8368cdf1b56570cb0e8d39046a364462688010a9a540c49f8073107e367c05d844b2c9158760a880a3017620e441f955f127e15343e187f3043a376c0e181c51afa573e08c95e0ab8714842898ddb20d63732836c903176e374c0a88237046636446268d391002028c6d596cf0a9a257449c893f2abe20fc05e8073035e367c4d2844b2d09240e6e9890308aa116411d80b10d0e36ac66f8dd72cea19045db87fd02a2571c49e893b127e245c479883f12d610ac05d869507ea04dc3e5844707360ec46e495cf09712a0e42180ba9207374c6eb87fd176e240c1af8231189a36446d5845508b2150c0588a832cea1ff40a8895d2b8a0b9c03395f295072a14540850f12ba0b9c1778d6901e6053408a95c300f6587253fc7d30fb61ee2481cd391ba6375c3fe8bb702a23134b5896a12b8d22363fa83432d451c76287852b0a5e37346ed83f729ed190e3bd87b88b871fd419b968a884f1fd433a80a50a76)))) (q (q (ReplayFast.packedGroup 6 0x3d2c1288fbd21c218cc1ea81b92aae5e14865885f084223444c94633aece43846ee97951e7a1864bc8902684a33d2c1288fd90c663d02417c8592a4a5622319c03d078e16ec35d815d06e6013c0dc882f2f26551c42a838d07160eac2528493085e0fe4897911121f213ccbad42519e960f1c2dd86bb02ba0dcc1ad835d06be18ccb908f1f009e00dc0cf81a1003a15cc0f98fa70c3209444228fc311ba3d1c20c46338d760d6c1ae835f0c6606e40cf81a12e425e5400e85730c3207cc79346d9a0fe1b6482a507f8db241fa7a7c8f902e91b661ad835d06be436c0cf4633807a055c1e385bb06e605d435a885f10b22344a92838d071656242f886d90c66215279bc35b06ba0d7c79b8f4f20fe424486dc01f04e615d40d0509186ba0d7c0cf507faece0d741af903f208a3eac819d059033e40cc2b9803d06b60d7c00e805703e63ca480c81b92ef207e4a74503386ba0d7c0d041a786b60d741af826d04d615d400f81a6a0370d6c1ae90c52eaa40fa7a7c35b06ba42e47ea913d226e415401e97630d9609b4139910b04ea03047c99091092a07f4bb64f379e6e42e47a5cfd5226e5c847a5976721b60f24027803d06ba0d7c7a790f303420d6c1af85730b6a09448198fd1811207ca7a7d76721b60f24027803d2f2240cc0fc976721b60d741af81a11e9e237c430817704fe42427a7c5730b6a53d47a3c42f07553cde7e8901b1e6e5c847984f379e6e3d06b908f4e9e6f377479e97911e6e186483f4f379bba3cf4bca86c11e6d3cf6b908f3c9e6f00f4bb3835d06be067c0d097212ade00742b98f371e82551c20d83c7119213cc1c584251e8d5e566ee83732f3205744a3951f2adf5d9c1ae835f033e0684b90804b003a15cc79b8f3d08320f1c21789829bbb00f41b9979902ba0fd421086172f2a5e5c6ee884510a6252446888612b1e55bc1c55799aece0d741af85b50b76069c02b8f36af2b1f841ad87e906ba0d7c0fa97950ae618bc0d3801d03d55e5e210803d2ece05dc42f88d107160f1cb908f369bbb0d6c1ae824b048e3772bcac35b06be07d40fc81ed20ff5c84793501b9fa25c8478f4fd182ba5d9c1ad835d06be406c0dc819f03423edc7de8fd9009600742b985750b6a0dcc01b83d503e63e9c30c82511f86106421789832a8e547c464894713261b047e88fc684a318641b9815d06b60d7421080830716232442a881704a609446ee501baece406c84e8fbd21c200f41ea9557219610841c588d310c21d9413f907eaaaf0f5401e976706be0d64bc8902703f253a442f8859106a5494481835d06be17c42da9557034d406e80d8fb71fb25e5cbca8fc2af2f00dc1e7804f08425e32bcac0370b760f3c027837502ba5e447d386192f2a211435986c11f8e3f44bc6d78d07153f461ae835f084a3f44279808b0902106c00f8573034d5e5601b83cf2f13013cbc45779806e5de2bc9c0350b760f3c1af835911a6232c430952529d217c40fa868b04794256bc689a8a03700d4bc790952ef21d94a74827f03f2406abbcc3cf009e5de284ac035079e013cbbc876504fe4252417c035079e013c4178076af230d6c1af862d012a07cabc7c08906b60d7c10281eaaf1b234c41b8076af175de4a745789906a01dabb9c99906ba0d7cbb997878ad20682bc2c035050e1d92bc1c61910a95e0630d840aaeff15cc20c5773aee62662bbed7752ef758bcab257758b1a0a24bba56c58b225b143b25779873e01dabbbc58d0e72255abbac6bb2ed55dce1ae835f2a2e004c0cf57719046217abb3c35d06be175c03181a6aa9b0d741af954caebf18143ad575b86ba0d7c20a84170ae600740d34f5d8c4228124ccc9991eb9404e1af83590d56402e107823ca0031684a864ff38876194a7d1c5bb074d26664cc8fa32ece404a7f3c4f314093f9602c83be9f47266480084a11fe23fca4cccfe71fca266413a975b1f4600e4ade4fe59fca5d6c7d18039133209d40bb85890b3a16447f9975f20155dbe3528664aedb56f40bb576b8e72128c3784ff18b5a53927f2cfe51fe15d7e0a4975f02093ff636487049fcf03140618ffd2ec63f9abb4c03901c15d9e2519000aecb168c1c8576386b60d74bb0c0d50daa09cabafc3eb072d5d76ac7864a9fcb5d6c7d181f503fa07dc7f256af840e5abab97c5af2a1140361ad835f2e5d3f9680696af1fc95d6ebad9742ad5f0d6c1af96aeaeb72664bacc17b11c95d5e070962f0de15d56365826c842316ac1088180830f080c0c357538f121c32ba8c7b10e115d3e36487b10e195d0639c821eae5b00e4b91c0e12a2a05d2ac4c3c70b7657627f6c6c1019211c24ccc35b06ba56247d1972d1fce09b440d97230d963ff47ae8fed202607d44cc573192f62172b96d5891f465cc4b96573583ea08e2b96d72d1fdb0d741af8fed1a5e0d6c6ac8cc9038a3f94b97c08903d55cb67f68ff106ba0d6c6ac8315040a3f92ac4d72f2e6a3f9cae08ff31fda404c7ae9741007612acb9686bb2b115ce642780e0ae6b0d6c1ae826d04d615b4b99c01703095cb6b9182891fcd5caeb998310ae4b0fbcb9c4fedae6a5cb47d18fed20025c9c7ae974f2e5616442cd9724ae9f12842518ff320265d362d6974b8086545ab95cf5d2e825cb47d180392e56038446b885d2e935d140bb57478d761bc2ba2c1f52e870d7c1ac8238ae83) (ReplayFast.packedGroup 6 0x66c4d3887d085e2344411838b009601441e183bd1f79442e12c889710a542e601d80c32171431601d80c32d5e169c7d38705062a42e635986c904b23f1c44a84952e71425644788b2a0eb12847e550618ff60daa819d7912d5e3f0c7ec84210b2a25e280dc43b011613cc20b42bb9f560b9c7d982ad04ee069c15d835b06ba0d646ac8d5b062a0cd47d3820519913f7e7d38fd11e6f15ac2bd87049e3f1654bc8900d1fa23f0c0fa8613084219423f4c7b1212a1c1235ac0a30b87053c2e1455b86b60d74bb186b50ab6402c7db8fc720c209d43f48fdf0d963d5c1399033092a005c00f8f570076038446b88cf071a0f0c79b807d1e3d3cde1e98fca92f300ec1c7890b9e6e234a3f4c6b50ab6402c83082752ec63f1c7db8f570fd23e9cbc896af1f863ecc7ec90fb084225f446895548fd31ad4bb1900b1f8e1ae42ad906104ea3edc249890b1eae0d6c1ae8273018200ec01681650fd225e47ec8f5d09ce11cc4868f3790a2038a4bcc6b52ec6402c7e3855b20c209d47db890b1eae0d6c1ae8273018225e487d8fb28fd33f1c24986b912f21bc439981c300760dcc0d381590fc21fa47e1861b2036233c2b38f37071a16d42de862f0786584c7ea501b8076235c0704f3786e6069c0ac88cf0ace55542da85bd0842161c7ea859f1fb125e601d84932035242ebb18fc709261ae413a83730af615b47e88fa712163f6479b90750de625d4482847309ce28147e1861b12f142c640b88469e6f3cdc7ab50758f1242524bcc1a702b221542de8fd50d4a083c331490b8af63f447d3856d0aea5d8c7e384930d7209d41b981a702b2186448580051f661e5c0fd86f3216225d44bc88d110aa563c1c7838d0b8a192c21083c31f7a1a2c7e1843b08a5242e2bd8fd11f4e18642b685752ec63f1c24986b904ea3ecc3cb81fb0de642c44bc890b2b1e11cc83a959ca0c35d8c1ad835d04d609b406086cb20c142c61b981a702b225844be88450c961bac2e285bd0d161ccc7de8fd521530f94303507589ce10845028fc2a0c33f7c7e38fb71eae125401d86b31f660a6c83a9061212a3f6283ac78920e71bcc4be884f2aa14186255803b053643ec80dd73912f9402e1af8359041a08e27c9d507032d156e35a855b0b1a166485c89091f6d156e35a976306b60d747c9858f20161b2c139826d055203047e3855b1ead402e7ef89092279156e24a803b0b1e16542ac855b034e05641ad835d0d9609cc136801f04ea0aa47ea8fd92d5e3e9c0708847120a11c423984b109ce3d747e18083102e01340288f1f1f7a172c1f483be9f27090c7db901b0552431235ad7630486069c35a859d0b36165c854901b218a42fc13a82a72d5e418483c8f73204206a401c903303ee5c4442f884f01c2122c85846b5a0161ad401e9763034e05641af83591f265cf48859073053a4454aa05073aec6442c24a80c5007a069c89e911120e641d40d49722aa835cd44c055338c3219328a1c01d013544de2ba856d0c1941d61ad835d04ea0a4413686cb20e944bea71973103053e4eb9e8f92a0670304819511186b60d7436582a704d9402e35a824321723dcc888900aa22b125c06295bca22309d414e901aa017402c85f911120f1402e1af83590d4a402a888c0392ec642a40fe817710be213c89750fb892e1ae4a9950958ada15ec84a4fd186b60d7c7e85095841e199a813c6af08b13c660268076920718f4adf46b592065d8c8138f830d6a121c7c446b5807a0dcc0d381ad0d6a3c6402683d521291ad601e81a7035a0d6c1ae803f0d6a3e7c365827304da007c13a876510be23448a1838c8d6b5d8c7c1803d06e6069c2de81ad02b20d6c1ae835f0d72445413a826b04da00942bd81f31ec243ec1c686b511962154a9286190be244447cc5115807a069c0d6876510be23441c690fb87a23e22813c903007a069c0d6976321f61d9442f884f11a2409c255838d07a255048805027807a069c0d6876510be213cbb19115204e44dc2509100a2870f0c03e51378182038a88ac85f109e031424a80e2a1f7240c01e81a70b7a06b4bb1835b06ba0d7c13a829d04d609b406080250d6615ec36581f3206a445424a90fb29d207e48099142a1f70dcc0d3815910ae241442a84730c32186c27391431eba43ea481c243120609d480d829d1ee5240e0d381ad226e05c40fa900d120544de42f884f2ec642a47b98039225f031406d51118d160d7c1ac900aa1f31a2c86dc35f06b208fa865c3cf105942762d888e4a12316ec2f8507f8d92579a4ccc1752d360e2a0d3c9992a9a069a819c0c5204f0d6c1ae976304e61b2c88a4f37818603147d597631f8d069e4cc8f37034d3d2e46e88449e8f186cb1c819a9e6f083479b4f41806e5e3279ed56b07153cde1ae835f2f0e0d741af819f1e63004ca8441a7aee6069c79885910b1e3eda798d0b90b3a3f52793c20f0cc937762b9865e920740840fb9078834f2664bb99013034d20be2d387b10e091b66255936e8c6700f4417817484fb00e40da970284a315ec38341a79e6e094413a81a70c6609f47ea828720a909f613a81a70dae0d741ac86d91f5609f4b958fae8db309d40d3976706ba0d7c1439033208918ce7db8287207d0946bb3835f06b2094484e90b91f6e16ecb908f31079e06e401a817510b2549448185f084a33cdcbb386d90d76)) (q (ReplayFast.packedGroup 6 0x123c27487951df943160a585410a7e11f4af680170ada54641f68104a127431488f88c7029612cc86f810507c715042a183e29df755dc4674ef7a276150429f8ef7221e0e04aba847d2bda411482b8f97002e030400f85750d6615b48a082892b0a437c77d912d09522fcc87b88c70a86545c85e8599083e58041ce8ec09df70a2429e853f1bb6555c29890bd0f121664379962f10313bde89d853d0a7e3bdc8a086b91df644b46ed8531217a1e24849859909263e5c14d803b1dbe039277dcef722822fcc87b88c709d2123c77d4ef7a2762fcc87b88c70a7a14fc8a4912d09d2447c24284b31dee437c2678ea107c23b2420f90bc87c701641f183baa2931ec48a44efb8a7a14fc77b87d70fca447c3ad84d11df5555e2a0853f0956125c85e910f2a6e005c23e5551842608e2aa6c38f2d360aeaaa0c303285954be29f8543012a18b420e51638d9609c28a4c53d0a7e14c289ec3e12a3144563e1854ca223150429f903e9ddf038476fd62f0de52fae05396c6918f2fac4638edf222242f276fc14b2dc204225f5cbeb0a7e150477785431dbe0fdc7635111a1da3e5a783d5b901b93ba626f8ec39236232a463c53d0a8214fc2a188c71dd23c1c76983f717d72fcc87b48c78a8614f422890f9029615044638ec322220412463cc030a8243e488a8beb014a05442a1853d08a20f0c03383ed07ce447c7cb8c8f217a437c46388c92a8e1adc89e883d016d44f61739648a22b150c29e8451180644461f690bd17e643dc21086ab2275300e0a5810497e714fc2a1956297d7150c2a0853f17d62fcc60183f72ac643da87cc53d0a861152876c4ab092a4504862d045221d42fe3ff8671029e41d683a836aa1731ff4ae390a3acbe1a5a83cc7ff06c941d6b3588c0a0b3054c400876d0a2a0d04b8e9049ad4e1e82822c6c92bd940fe1c09574a0770ae412b5035808257ea819c621082940c602c83ba85ab201c16a502b8f0a049419750218a6a147c370953d203358143a24fdf90161d8a7ecc8052a5d3f561c38fd1a0da17c27e3c3d10b1e1cfc0d885f29f870c4c0f84fbd80a2065a7dbc5cd0f213ece2268418915722ac18f4faf9f5e0a1c14491489f5f453414e91629f1f1a8c32f85730c3e1874abf96129f07172c1de4f7d90a203727b9c7790a093d5e2748ec89e3f0884b6a4f178d56198a6acc621083134c639c85ee978f15cca914a298c5a106a45bc561081d22d6298887b823614323f4c5bb079e013c1d54791859606922adc5bd2da513c62dd83cf0be50d66165826e869f03d426043478e061ed2160c72f2dc90afe2b5856908760ef400e8418857700f40bb4255916a216a0efc1df02420ca20e4c039062a030c0ea887b2a76224c42b82590ab205da0e3c025013506360e481c702b206340c795e481030aec2ad8081207641e47b7803d0b3a0a14061974910be213c0708f6f0942422a10ac7b1039f169c38641938842185c3284191834e05641ad835f0326064442988170c2601fc0f940818576156c04081cf0ab640fc13f81a706b60d741af978f1a6240820e7cf73007240fc13f82b5039e085485f85971e3d08560618039034e05641ad835d06be5abc81081f7062a083c10a8a2919c6330c8518191010658740cd41cf9ee6050c3c481cf217e1ec409441cf807209fc2cb81fd2e92217445b81cf2f1e40820e7c3150695020601e859d06b209d415682b52e92215c42f885b11a2563c0408f67039e09547ab838d071e0afc16090590b4e1fa40a1812885830afc1b986190842412404582c1068e1c143c490f90c950d1e2b585a10832415421d83c720890b060d381590d6615ec42a84190b8a10ec82242bf8eae41341e8905484ab00f42ce82752e92217c46890191ab25e44b57838f2092108482c41cf83ea07dc8069018810300f42ce82752e92217445b8857111e54ec4308faf010207d40fb900d1ec10206040978f1ec1020618a808103a2073c2b08217801e0962040c31506e6404c7cc861901020754007825481030c541a5831501020d1a10ac20f0b4e188433340818fea069c0c982c1057e085410b831503363df478b815906b60d3c30c879b0f2207544298f8f129e020436088e3027a3e0c278814f09e62f1a7d7c03d0b3a09d478fd74910be213c061827501b53566bc784a120590d661ad8d5906b23d9c13f8d75062a3c7a1acc59d007a0d6c1ac82971aea361c19a817710be213c0724d599ab23d9c7abc4a12099356613f8d591e3e125425584a709423d5a7d3c85f109e036a7abcfaf0b3a00f41ad83591f4e44840fe8617084205dc42d958f1eae1944665833719993ebeb579035205640c47d5c5a72e9d3e9e816979121d93d5e102902c9e3f167401e8f612f224034b578fd11efa07d47cc86130ad615ec210817710b6563cace86512ea63e7a6acc27f034e0d6c1ae835f1a61208e46289908577156c7d58fb70576208c7ab90751f660a047db81a706b60d741af8faf1f4e34c618a8d311e3e35627d7cfb30502030c8194f1f831630e2411cf5704ea3ecc7d78fab0286030c01d82b502520c3406d884b1046563c45a87890f623f6478f8fa7062a07ec1a54823a18a208c7ec81f503f640347d348239fbe43147ec85950076030c1b981a702b20c5430c90b90e0a15a42b585a11faa16f488586c11f8e3f9c7e184210106) (q (ReplayFast.packedGroup 6 0x25d47f7829d2ed6424a130d07303b615a402096712a1209847ab85db2216076c2b49671054a3e0406186bb04ea0104a84908321265dd44ba888f04b2082418a902884c309d42ed910b20e61634173873b056244447b283790d72125c378897504120324814961d2bf643920edc7d70fca176c77e8ff902c2015c7928f812222435c7b28f571f3a3f0488580412bde5a0c10982a920e61d7414a873b0d72087c12f8261227a163424b86f1214225d41bd85b12b6e54ec017858703ea01fc0ed861303a640a289ec6b9018a163c01d84952ead3e767928f8121ae3d5c77e8f9d0bb6102c7928f8122223d9486b8f57007206dc2c8817510be213c84980c50916038287bc4970de13c9677e8ff900ae052c3f282431e4a0b840d24fc3911e057442a82590c263f0a792cefd1ff257bc7f78f251f82443c8398289048643da887c2ab2e5143de17f95fd21265ca410f873920e53c967928ff92077015c7f5c03f00f93c967f783c3050a164406183ed2126428478ec4a12c0103262ed85b50b7a16ec064910f1e4a3bf481d910b1e3a3fac89e8f809fd716d42de85bb221e3c9477e903b21ae3fac7ab50d79dfa43da81dc5bd0b76443c79280c904ea16d47fc903b1e3a59c4b94856d20e60a541448f5721ae3e0281dc28505223e0481d8f56a27b09fc841510f80ce300a6cfc20d1b3d435e7fc9047859609bc00f87909fdf176c2054f818a82150c7c04feb819216ec2ed910b1e3a3e761459082819316ec2de80c921253d7e17f81a49e7706e40ba43e385720b2c82380c304ad03262dd85bd0bb63fac064907307c6435c7f78f9d22163c721f1c5bb0b7a03248398f5f1ef616d40a5810505fe0f8c79d50f79ff240ee02b87909f3b1ce42aa855f1f393fbe39c85550abe0f44ac640c98b7616f406490451ec9032681d8fef0b5a3fac06490f71e3a01240c250f78b7a16ec79283d71fd615542ed8035037205d442f884f106a01dc00690f681933dec2dd85bd0abe16d42ed83e31ff257bc02b8791057257048238f1d0192095c44a884f21ef5da4205503b9fde3fac7bd85bb0b7a15542af85b505560a9c78e910f00720314070884711ae223c42e817503723c941f18ff9208e40ecaf74fefa1ae0f447f585db1fde102a85ec8cd2b1e19227f7c555018a58027f5c5bb0b7a3fac83990451fe23d9424390d69fd7176c251840a9f3b00f489e4f81a08e58847f54f7b8296041a7b2c5410a863ffcb1090d2855316bc15496709e7757bc7fc4f258a82150c79d96211e493d7e36b85bb0b7a1f5c3f285db0eb65d048494f578a82150c83496211fdd3d3e01e8f4e9e3b15042a191409b6302240f749478a82150c81846bd891a107c7ab4675809a5c0a205c40b1f3a14ce29e85430d5611521fcc53f0a860ff41fc8db0881714cc247840b1ef63ddc87b8f8c8817442c7ad81570d7a102c7d09649091e443c2c88377128e5494247910b1eb61644887853d0a863e3422a87390d1617ba205c48f08163dec33a85ad1eed102e35e848f22163d6c2c8840b0ad215ac2d68f77007a3c547c0842107162324469953b10c23c747b2966b0b220814a7481ad10d23d7a78ec59102ae07e44c594e90ac6084c0d68f1d2d063d7a78ac53f0a86105235ec6170c323e04a978f648ceb0f0c7bd83911eed102eac2910b1eb6123c20594e51eed102e205853397e63e02205c03d06f216440ab910f1e2a14cc210838b1192234c466953b2a962154430958f0d7e1af43608f692d3242f47b2808303f2066c4c5840b081a05dc32695830676044c18f86750d1e5bc285ec59101125abc85e94e8ad5f07d404d5699807e3c742b1966b83fa3dc285ec1b7035a06e47b68f5f217a3c72885c48f2cd657e47ce8ff11eee163c8228f870b5e443c022853f0a86558c7c08617030a0de42d7827505523dc47b4815d0d82032488583152ace3d92b35d66b2bf23e72b35c631218a56e2b24c5410a7e1ae435d8f87207e3da2b1bc53d0a861142b0fc3cb078e42d2ae2c1512b8958760ad858b2f0556f61378330ab7305140945589808a16bc1069508ab0b41147c346eb8f2a1baaabbc6e51e09447e165819e9ef7447c1e38f7aaadf0f544c955578b7a01340d981968ac716442b14187830e0cbaa9bc59129d1452631181f0a28316f42dd8fa52c423f0289ec3d12c6d44ee0a9880106d62554b0f512d8b62012489e446b902e11ac42a511f8a82150c1e183d50776016478e510f8a82150c2de85bb1ebe58847bd50f787ae0f2c78e83e31ef543b6052815121bf5a6405e50d78a82150c2de85bb1fee588485050bd80ae0b2c110819ea12715042a190052c42435a839c5410a86405cb1090e88577167415d494d9312253282bd547120a11c4237855f07ee0e9a7cbc0510b8a0eaa7bec6b920e53bde02395372189231eb028748891f3e5c24790bd118e44b482b910f091a2fcc87b8ef7084200ec0628f7ca0af231c8968ef717e643dc24790bd0842150429f83812aea415c7cb803b094e030c7becf0713293bf602c9584918f3bdc5f990f7091e42f42108631118e1f7c3eb853d0a7e14c47cb87b5007643b482289951d92443c46984691ef9123e77b86310fbe1f5c29e853f21263bf424750c58fbe1f5c29e853f1dfb1ed4298448fa18a443c84991411dee18c45f990f70fbe1f5c29f912d0f66) (ReplayFast.packedGroup 6 0x5db63fc9722a63b18fc72b4e998c7e190474c5307a60e4c74985841f26655dae0319522ae7b017cb9e4c978c7e190464b47bd8b7a555c3de85f0aecf3ebc8bb575b90461d22ba9c6e32032153aabbc6e32aed5d3e38a9020a9db479ca7691c8a3b7476c8f883c723a15d363f786e30e8947d68fa828925695cfe2108992ae7b0b440d25739ae725cf48b483c522d55cf61e683d325fd5ce68b7930507924c3ab88d71113195cd61e783d528f55cae39d94daae53335468d86e31a315c8e26d88c7918e153a98cc7150e914c1e98c930708464c0298cc421084a4c627c1c3e900b23e0ab90d6050a9d25364a68748ae2325ac34857038112026a858d0b101c534b637486e51a595bee6138c930c8e32f2b78c05907795b9665e834318ed5b5e35d80c304b13f467e8838a84af030c12b56d5803a07bab65c56d0ad20b2c3c8801f04e55af608a80d69efb125c7be41c9850207227a3c3771e8d560e2ca95829fff14447ff46eb8b261baa87dc29b21f540863f790208c67163c319427d852209f234cc33d0d315a360a7968c90cb0a244325573851255caac6c49f2b19511e2ca9446a283171c8a050cf81a2433a849c151212540a62ce90289e77164479d4f6580723d927cec58f1f393f661ad8fd89f8f16f47e341938b2a064ab57c0a72d955a5e0899696ad33053cb5b564782a2591aa9ec5352a792c8e1ab8b22abeb1674afa4563806a158a2adc1b30ab526a61b989a89317056c4c5498182ae2602434c20510d124a64008928acd70104a8d564984165b5aafdc8092c5153ee29f94faabeb00f41c5556f8b1e55ba7fbc4971fed57b61e984a1071956362cc83d30719561639796bcaaeb171c2e487eaaa9b1b2c153870aa043135c810552f8e2a0b1aa2bc1d92055511e21083868a13046c284523d80c20eea8a0c61d0b3e161a89ec5cf077944d602e814ca2134424921827f240d442614b828125b943fe18081a0a1ef43dc1438285250d43de91e829d27cd43968729401053a4912872c287050a4aba86bcc49187a135462150cf828a050c3678270a18b05841be85d72a513fe62688ff8a187430c212842128ad430ea238423288542e68b791a304fe46e2853c245054119fe33f8586a127028c38795c692bb20044ae4439814a19c421c5073902a154a825c09309f6106a814c03d2a99409604481f0a023200c3ad50098a26571a802c67121713e0624584a309423e048644fff899226ac5db85489ff70544b7d4ff98ff25b8a7fbc039053a3df212bc6bb04ad3fbe14e82891f593e761e3963e85530aa446ec5ad02965d2c08245a98416026a154c5db0552102a202c4b31fd90aa620282a887f30a9c13742a998060fe42d4858f03b6587c15490510186580413a82852e523f3a154cc030b520fe40ed961f0b1e444415491051f9e0314b008297211d101646e8c030b520fe40ed961f0b1e00ec1c688d310a22324aa38f9d09663dec8878405208a3f2482580c3050a58027cec3f903b603241d6800d01b9326e64d84d1193d16a60a581050b523e0682290ac8b533fbcac48fbb0b5214f42a184550072164406283f901c2235c42e86ab02ee430c0fe907c9ecb0a440ba42618b5e0982202c2a708093d7e7af8fad052e40f27afc28505023ed2202c7df028a1b2c165826f04da007c2024f57852e0a4482f48dd91ba40126b0d73f1ac13c962598e9e9e2b00041c648dd9e2a3fdc2c781db0bb60f2c064853d0a861154345840b07f200ec1c688d311962144a9285ef11ba411406e80c51ffd3c5678a90091def3fc477b4f15808e2fcc7fd8ddb2022108c3eb87e50bb6545c2b685ad2bda1d6c80b88dd1ffe1224767496d82ae2604acc898a91bb405c39c90048b530a7414b909b052e5d3483e4405833e088419743f992da237401c859102ae16a40ed83750192150429f854307f23fdc864829d092e42b41c0957508fa57b482180c1004a007c2ba86b30af6107485384051e6a57bc15c952304ae224c2b382210c3640921fcc8dd007216440b381570b52076c1ba80c90a8214fc2a184ab078e57fc80b83812aea11f4af6905d0182009400f85750d6615ec142841d21fe0fe412b82b9034910162c8815706ea013c79d88572a8e205c42a84050fd10fe644a889311a2159c1c582b507f123762d488dd12da3c547dd84ab1fc53c562a0853f1e2a3d5c25595ff1e4a405a7abc5410a7e3fdc8568f2588fa57b400b801f0aea15b47af81849e2b052c2a087e50a7e3c947fb8f1521593c960a585410fca14fc25595ff202e3c561c095752bda57d417085752bdd25b646e85a9208a42b482284a1220923762d48495091642d22d4d4e50ada57b42d688dd0b52431246ec8dd226a125c88448dd8952124488c45338fd2237442f4261855606120edcc0307c6420c1f181db0ae609847e08f15219e00fc2c88ff900ae01f41e183ed214214cc01e90e503fa10841c588d310c205dc14b8fee84c309840a5910f020d251e01c829702ed0ace7d3817684c3076c2bb9073056609841f1c3e7128d0ace2a0853f0d721aec7b295751f0109862ed840b04c23f04839858d0fae1f942ed8039053a0f8c7ab875d0e7606dc10f817505662174888897b21ee3d921f1cff900ae41cc1308fc11e4a223c14e83e3033e00e42c682212052424cbb5897f10c225b48414f258b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x6b497b5851925e23324ccc59d007a2662c27c1ad25314c9ec279327241d613e24984ab24096126a369367035a4bf2b1ad35f25e606b4a245219a3fe48640d6927aa57f166401d84ab2c6a1bd22d5c5ab2a113816c2482ef05f638128b8d171257e06e40d59378b09b17a438a87428ba317440d056398c3658e44c556618ffa598434a4c5398d232241788c52a727185c30c9392b09733bc4ae8cfaafe331a44ae8c86a6f7305c61482f11829315664a8c6b05e23152961d1e7230a06b48b7518ba3164dec99a81ab23dd462e9619175035a462a961c1b9258559eec0097f0acd359a4b3d58499d060bcc6f5582f98ea31641788cb6af030f541e494b4acd359a4c17518781065e028b8d18722e206b48f652bfa66206cc95f48f98576167401e88f8a5874b0c0d99334a6b7493492e849324a546be17d82f319c9462606284952c0145ee15d969b2be9459615b82cb05690e7e01a8075073e05da8afd2b722f645cc8af81b122c945ee8bd81b7035246228bdd17b235d4ade95b81bb035e06d496052b7a6b64adc0d992eca6b706e40d5935ab08f16542c79334a6c716442cb859d293d47962e882292a4545ee0d6917aa38f471c25584952855471ea0d84972821455e8e3915322ae124c8ae51c7a38e12ac24a91e4a38f474424b91c6a64f12549935179a32a06b48bc51bd8d721bca8bed363237a459c0d6917ca6c74d8c97c81b325714d8e0d581b926c5611698191ff092e4c32c21c4d309b22d02c20c4cd1d5560fe8d692e903564d621a3c7dd0faa1ed41a386fb2c114d166448c8109ae321a959d345036606e49595345a5a206ac9a253aba6164eac0fb944ab07b53f4084583b83ee518aa68d4d1292e528c244948ea9a360ec243849f29a160eea6d84932995605e36a9816b073165c0ba53918b2a55e2973d39103f24b9ac1bc7dd0faa1ee2c1ac0cf08f960ce3ff836ab0631674bc3582f8ffe1a52bd1d7a32cbf597c3494955ad7e218a2a7c1531002153c4aa9672b05b1bfc3af582b86fa0dec1f9582983b25b6ac07c7e3301d609e44d90a6aea71fe4ba957218a4215327fcc7f909a25c847fc58258c4a10f420a489f913e54ba458c3530e2a0bb41228973114e22c4099d52f02660c7ab5cc6e109ae147cb5c578daf1a5a5ac0ec33b1c15593eb2795da833301440cc48ab8682607244fc8ab113d608e28795c2b01721444ac48a38ff6602a444c88911455c7637187ef029e0bdcb8e96e390465b8ac10d24b278a0a14972581f82a6153ac0ec33b1c2d606e4b1879cb033592c2a648c78ff21c4c26888c6b02f035424058158a521ecabf6c25d2fda0cb2bcdc0512f35604e37186e5180160460a8976ca95f0f24a57580f88825aeac06c3c72121602e3f78e84b0135074a1783c72825077e12e81deb00f00f401c9276b00b1fec1b358038d9609bac00d80107a20f5c8d85801a8920f4c8de57f1a8c251141ea91b88e975f5c3a54e759cea5fc426984cd1c79574eae985cf07e55ffe3898d62affb021c042814caff7004c00a80b2aff301741de57f78c4e07babfac2452d495fce048814c87731f8c1dc96baafe3391c2658e6a9ceb39d471f84d91cc50ee62e783b8a033135c80c57ef848620c2bf6c13f05c15fae07382e4afd3148428a8da6afcf179ca6b50958c7e19046d645c78b8e182a344c5750af61a22689c53b2d2e1dcc4a84d0d9a1a34041fb8d12869742541a54a3787020df41608a3688eb11d4a7d57e5ae3622eabf1c2e105be03eca9157118fee1b8c31e97110e855f860b0816505bd5f7e3ee87d50f6925464928950afbb171c30446838c3a198a33fc6830cfd5f6e132832cafb31fbc3708744a5374a6c243927caf9b5f3467c8cfd099a33da07ec4c3097e03f41de57d787020df425f57d585e24c62be9c29b265d5f463b9811309d95f3ebe78d25099e347abe7c4db09a63472be6d7cd09a6132c68c57cd9a22136468f47c1a6220f24984474b8cd213123a3c74b0f821d1a1dcd6f12e120ee2be4c7f32f915f2e059814ca0331fe4372851d20315f262908546af8f1b943718ca4af571314bd584beaf8b3afc75386e51b413b7676e86e51b59570eb4b95c32d5d5ef6bde8d552f871ba410f57c182d24bc2bdfc6e30dc2310abdec6e30dc234d280cd0190a8d5eee2f683deaf730e14216450b8a5a142abdbc7f90a9d5ed6012801f01655ece07f82e4af6303b425b57678faa1f8c3ad52018ff232ea872d0e524025ebc99b4faf9f5e5d9abd7c289053a4b7abd6c3550e365ac4b7a54838a2e0fdca4157ab81f21202bd4d27725060f1c9505645848654ba494c8012c8a24a2bd3c7fd0a9d5e9628b8e78af471ff42a35201a1ca482a87bd0f7240153b6ae894ecad4f266cb5387a2af430f541e792feaf3f16ecb62579d807a0e3abcdc5c5075d5e662108994af2f049408e8480af2b254ca838fbcaf2703fc1715791807a05d27c9cf9310ad52b6a4b83c7295952ce8f7949f079252cabc3c03d2f0d5d76bae885a9f7b17147de578f913a0b22bc6c92511795e1eb8995f4af0b5e0c8f491d9078a473abc1d78328f60f34a4b578387920f4ca56577987a6512a7d7c1671f5e457414291aaaeeb00e4a7443478fba1f541a3506dabb241b41c3400180020e2a98ac05f03494b6e187860ea4034c54900828925b55dce766863f1da1) (ReplayFast.packedGroup 6 0x5b560d0819f0ae65b52c8bc80f28596456b2f95c681bb0cec06e59138d561992c88c11b0a5a04a2bf9c1eb011a5fcab67d6cf0591643e44482c4b1431de43dc535b85f6218a851c7fd214662328e3d1c726b53b76c5097c31db964365698ad1005d642ec7682aeb21316542c7859929bd50a6a099429092a4952c83c6410c8e3c12c82c5730ad61822c81c5770ade1822c80c5790ae21822c3dc57d0ade197ac39c16330e5602eac2913d29715e3e8058080af0f10ec7c154cb8b7a17c294dd29b2546525c24a94caa5374a6c250848b291d433e079835d0fd655ec17282ff064a433ab91c4db0ff217b4179818b26325c8c4c2812d2f1d5d3630c8650ad87022caca50a78b4a01140c24f93809261ea4cbc53d0a860f0c22848b18d5e41c2456c3e7206122662cf86a50cc111ce06284970d7211ca346c23508a513c62ce83d32f0d04e62c881b90ac65b0c27841339f2653a206ec2ed048a1dbc3f786e30266265c3d0850f01ba22b418f810d02510376371876f0fde09141768133132e1e7c3d0850f0e2a26143a1858b1132429cba6829f0072227c41c827505721ccc45082c52a5e06b42de813701ce04e407488b10d1a0374c8090730622041a06ec49d09b60374c0585f0b203041403380bd1711227e1768245113d04ce44e88a90265609ec1388acb1ff046c2958128b1fb14644d558d78e4612fa48ac92512291a161af86850fd5048e09198d6b1f7023c20c58f7aa8e0e9a092c1252d2611fcc7b58f9824a63de3c2832cb1eb0c3ca1658f38b963f92c78c7232b4563be4118742b1db15c42c18704b1d7168438258e9861e08fac73d11d09463e52c6bc11f005d6356c6a98d6ad530c340854367ad520d9ac43d8870b0d63963bc850cad270494b4947818efa1e042c356538b32594ac71c5c90e4e161ac70c53b0a6a3b8ac6fc2212279102629d853708116376252911ab17b62f4c6058db90c22482c6ccf4509463c6ac6bcf910946446ac6ac49b09523e2ac69c6f1123625dac68c69b0fd5633e29d85370106186c20758cd8ae6198ac58d8b931621492c65c80b31931c8c3ad58c793166316109823ab1870a7479d440991b2551c47488c90812000c1c545258a6e14d4292565389260e34b2998c18a6e14e435c846c8a4b1e5429258bf8a7214d424584df316662f64828918b177247446d58b98a7614dc30b84069f4714ec29c8fa2b16f247426f58b5aca662ce29b8539018a11bac58d54b125913de02783a888fb13dc240847d0e4e5aeac57c7970b26192ab1cc15b2c7124a60a98928b15b010402b807cb1571bdc37e867eb1530d7439287eab14f05a431f92ee9453025451445d780c6175a2ffc5ff0bf2161abd0c7230eb9071e00b81c6a7470064013809aa2d34e8c9d483cf23211f068b497a10f81175e2eb83bca2d345cc8b483c722d51cae39584c4b14b15cc2b5860caf8b1b3c136519d80e64672954d7c52f86365c3718ea4a33b468c8ce83c523354a46954927d083e4a42be1c6e12f851b3636886cd0fd5628e39387eb0da2131ac50ced11b461b8c767589f8b9a0692a79d4f30f41627636386c50fd55b8e0a787fb2dc60daac4dca050f0618b419758998eda14643ce4def829e0d0c6f7567d829e59f2b2dc14f066a37ba053c0a72cb5255640089548c0f167c303495582a62552c4bc7210e3e161ac4ac52b0aa50c2e407830b28595bfe0a796feb12703cc1838106acaf053c05287ff0ce2595ac48c3072af5623e3028fdeadff5bfc05e4c918bfa3242c46c7fd2ded104e20984469923180ca9447b390061eca442c5e90fee028c64888851645622e1f3985e8e831fdcb7b893d127e26244b5874131131f2c34b5887804e106ac42c6f72021620e0b48200b1031c8c262447988f2143276fc59910321aec76f40fd8ad215b407e97ab0902007c1de587f8dca1b846d0587d8ba61faac3bd7c730ed387eb8c8e1ea95f5264a5791eab0f716c4a8c58798bd24392c3bc21f19461ba465f58758bce312ac39c161045d577eaef822eb0e31fc474556b5ad6a0b92c37c5e9280d61b619d83411c1d387e72483331c3d529eb7f80ba9f4f00e47d38174a5034a04a5384a728e561ae364847a99ff61ac6678cef068233fac35d8691b020d0c6d05869867e0d14724586789962d3ac32c6712cd128b65168a2f005d618e8398240a5a34b440fd92f8b0c30504094585f80b201f2badd75b06d5617630f8660913f04b4095889eb0af1bfc3dd58478fb61eac80856bf8ff6054c43184db2d7d0aa6154848ead131ffcb44836481cb167424a80c52e59037e072800501bd4b6e96d8240b083167c2b9861f2afe1822348c3f70ce21fc431e851b0eda1a444b788e3120213bcc15c135086d5e4e25588f8aed717ac34955ed806657b27fbc59b1fed43ee2c990faaba71674c2353918c624e42451c7f91145563601b958c9e7700d479d450b8ef2142aa5cc72f2f2544f62eb976a88d70de42354f8f8b3e3e3a757c37f297137e6c1595d29beb615cc208eb909923aba62acc551bf237d472a4df985de0bec6fc4df585e63782629cc531bea0bcc17d8dde9beb37d41778e468883110489e585bb0b606dc0d892bcb0b74cac0d49374b0b34dac0d49304b083615c26b9840b0af3a8c75284d11d3d6156080814cb0a75244b0d84a1090e4a729b0d46126c2)) (q (ReplayFast.packedGroup 6 0x4016014801b01353dce42080bc95bf0dfc1c08f7291eb0e14a38839d069e2b7a478d0050a9910de47888f511f624fc88a84368a0b1414014801b0466026a802c93f107e2a02500c07314013fee26a8ada8a0b141450047cf8a56141a282d1e515ae273428287cf15d62bc43f88ad30c7a5ba4757c96f1523210405c47cf95d6141457887cf139a479456b837b06fa01cc5678a9107e62b4c2ed99030d222034c4a8ae29523479422a4505a3ca0dfc1c08a9115c61de42828aed8a521152548c7cf15d627348f28ad706f60df45488073159e0b5457383f30bb62bb48024a9189ce2bac8f28ad7014a0df45488ae70a5e5c3475747cf95d627348f28ad7014a008c00d806700fa1f3c5788a9105aa2b9a548ca9115c6054405e883f127e571c576c51115b52a461bf83810ef2141428785292b8a2b9a3e7caeb23ca2b5c338853b06fa0dfc1c087f11ff62b8cb498ab106a61dbc9408a910f9e2bb438887132d762b7a940c7f125013fee57591e515ae1fc4338876d1ff62a44940c96b15a618f434a4ffb95d600b4011802900362bb42f4869132192a463f8806723ca2b5c338853b07024a042618ffb15be0c1c54883550e361f3a8f2c68723c93fee3f8838109862b7c29c806706fe19c47fd8ae70a7a0fc456995d32b9a1d8c31e98a90e225ba4548896512d60d54b8d87cf15621db4b498ae29ff702940a880bd107e24fcae38ffb0a1e4b3e2838ae2a5030dfc1c087d10faa203440191e515ce2bc456b8151014a02f441f893f2b8e3fec287850515c547961be837f0162111a248c2e115761242599c37b07022cca248c50702520504248837d06fe19ec2234b33a98e524c24994d495770df41c0834e953f0e0426a84d909962dbc2618b5894ab2954967933294ab07dc0fe93bc902320442a9449186f60e0452a838509222a7c5998b310a2e1174a454a9f870a0dec1bf839d29062d5a248c37b06fa0e04a3b9473092249c252ac37b06fa0e0458c8b0d162a11741ce92808a0f046c283489f8a46145c5b542e18252046c5a2811915760504086889f16960b8456d89d91002054c3b98a55165e646c5884a5586fa0dfc22386870cf629545a6882b16210b86014801b05c208dc04d42e1969a04a40a089d9113e2d2c08d8b4506fa0dfc588845510560b8244fc12902322aec0a089d9113e2b6cb808b4f0ff62a7c19b95f716a52a7e8f296a2913f04a40a091e502362d1429b811915761dcc1a9810d0b0200b42b7801b2b5e2054ca988272c523e241818a7104e22d3c3858a9f030a652c44f595386fa5c341818b4101da2a7a8f2c37d06fe028c05291e4aa6302c4a9851e5965e0b86a988a5481f70c14392835d05c20b7c0a580fb23ca1faaca8c63d2cc14d169a29951196e136464f595189b61354651594f866e5ae2ca6c5a70cc5652eca582992099652eca5920f050647e2ca5c28105364b8aca4c7eb09fa4492ca3c7010ec1651626d8dbc9ab310ec6ac57fb88865fea7f2c5d30e5e3f92ca1c3032c0d5c8e38a9722994b148428e8ca487b70e141ed59418c3a187c3f557cbaffa5f2ab89c59d2e2564fe63c8c67066e32fac9ecc4909ae310ac9dc8030ec564e638085b284a315ac1285937ae920354a9a5935a60a4c7c24a9206b2671b2424055d38fc61f543b15363a6c6574c985858b261164c637b86fd0b0d5c4e01e971307195caeb9594d69ba7374cc98925f093e49bac98c4a109465132655c4d7099232aac97d4110912506ac96d27f093649e2c95d92b2546127c958592b894212aca6d592983de07ac315832cb24f174c39183c0b24b649cc9282ab285e128492c5927893e12ac9505925a55e1284a6c5923a4160a0496f58b780760e2ac48c6bb04b161de2c785bd1fa160061048db0842f0c5410b81d49e9f16747a744c381ea1c8c26157b78c46082c8124d5b85e6356abd9c1512f6d5d8e0799314ac7b58f406f57498e5e5ecab98c3ed00f95bce2799816acef0cec12296c92de65a92aabc4490a61219e3f488672aad13e631484f90835175e21d85d6aa233e2411f51258d9a1202890d8b711b5023e047843f082d4406357860e857f0afc21d951900260054bbf83bca1f710ec1de508b850e0a6414e9238a09b4134142829727ad4136937827f249140b613a9876a0271c94c48500bacee02e27e5c1fb0ca254440cd4f89901e63d2544c56b0af61c323ecd80129d90646845978f1fe23e24805835b06ba0d7c892829b205a3f2c01c859b0fb25d2442b885d10c225ec80991210f2e43ec6bf8a891ad634ec8809763209a030c35d831503211f66bc787e10fb2376c3da502da0165704bc74191832240b2805d08b324a4494805904d2ec6440413a8149202644843cb8f8932461ae424b9730b247648c7e55925a0164134bc7835b06ba1b2c13980172a1d5cc62cd80390de65cc4ba4500ba016090cbc781671fe20ad2c91c2a5020d1a8e2cf86a30cbd367e13a8d9ea017402c7e559218076242ac8fc57b09014f1612293c4ad9b1504b6658898d9e09ca481c7f112055d5e35c80c52ead2f1e1139522825f08845e38868817302e409780be921f1fdc45f88c1131225acc4487488a9704fc19644af8a9612bc487893ab23b0294b8a591b8a260fdc5dbc54d176e13bac87c7c7063d5f6e3bf97da843719cc0c5990f043564662b485750e19) (q (ReplayFast.packedGroup 6 0x28d20b8c029005a008c00d8a2d06f606bc4f781ad07e252520b7c37b096e4c1413a816f02e2215c218980702ed10c61bd9305035e15bc2bb85970b22525ca4a86a507e2182a0b8c37b260a05c42cb820f292d05c61bd837f2902152c9828157070252241be947506e205c4b11936b30b21714a0988550d721b04a4c82a727b105c6a9d8213131608149d3416f86f60dfca40854b016e055c1c0948906fa51d485790b304ea06bc033837102de47941198a0b142e26d421884330ffe2aec0a79657017a28342dd8591107212d40b8894b10ae1afc42a416f86f609d4b11936b288a08149d3860d10ae601c0b7460d86f60dfca40837d28ea1604016953b2a0e066c0cc8313062a0ae413993d88a97185c30d9497040e4e9a25bc37b046208dcb118f890612640ca0995af30b6284c4f989b5143a11a6ad597b28807185c210864c835f12dc2b7837b0aee0df40d7950d29d90c1612e82df05ba1f6c2a541af88060c1425b856f0aee26ec2c289c72a1a18345019375035e06ac234932a8c1b280c0dc81bb03664d6430692bc938f12dc50189cd230a479c0d681b122de18348d649bb896e280c2b789bb138e27348f381b711ca45ba4e6c4b70ade15dca8649c7860a0bfc8d649bb860a26b417f84b71376280c2b7857725d206e4a86942e9377280c2b78577036a06eca86932a935b15bc472460d8556249457b4469b24a2bda201c305096e008c1bd85772392280c2019413036a06ec0d79305292a4dacb1289d50349100e501856f06f615dc17f830d0b0a18349b581b329290c1625b837b14d226ec18291c9260a100c501837b02d206e451789d52929100e1bd8a690b0200b454a826f27b20a1c122949908d22ad2182c4b7137629a42c0802d135a0c1454a826f25ba091455a92f725ba0a0c234932e860b12dc4dd89ad080629a418289c705ea280a4e3c84d016d0c164dd92e907024c7c1bf931714d2271c5018305066627342749332860b15bc2bb8505016e588c18292bd0c1a06cc99549cd94d20d0489d8b0905aa2c024e3c9bb25ed26b625b89bb0806271c53489ad13b6273413f8a49145e280c0dc89d528c129260b48a0293b712dc4dd89c7080626b45348a0302d206e40da81ab145e2754a1782cb26e927562b785770c161834119962320252736534856f0aee27340b481b9035628bc9f993510c1608ccb1149cd86fa27549f149ad8b0200b41be826f135a4f8c4e689d5905a0dfc9f4859d0ade15f441b839311a62164b9f94e927ea07d478b49cd835616149a849ad94d209fc1439465152a29a41228ab50b0200b413784698b0215bc308870c880712dc5348581005a100c13790b8880745bc4e691ad0b3a271c25b8a69217212dc1be838105822be41bf91dd23c647544d68581005a0dc41658271230a0c4c028933308d211741c688c92a8e205c2018f96939b0e048f184b714d21604016837d04f2468c137827105820c4c57c933308ba2bda4e3c037007a45ba4ddc56f003606124d8c5952e7d268e2ce94e892e319cc338866b949e4794586463b8aca0e3230ac7db0fa21d7a25cc803305912de1be837b07e61abc33584b7016e2054c7a9902896f29243358449277a2aec4dd87ff06a20d841be837b07e6176c357900507862aacc81823f139a12dc4ea89db138619c438d86972a9e25a44b8876711422314b52907904860c644d189c6896f1ffc1b8814f217e60cc58689b116622a7445f88c101da1c6c48b88a112d612e425b82c9058e1a5c3498f97031e1b0430a863b1e952aae50590bf136928061bd837f260a4c5c210953e93770df41bd83f30d5e285c1be837b07e61abc80289bb016e15dcc8189cd0b0a2aac177820d307e41c44928b4c939b03cc18381088cd70df41bd83f30d5e27341be837b07e61abc3358b6d1002607c4a288c510c60b9c50b887529e22aaa335c37d06f60fcc357866b0ffe2dd47c480b68cd719ac4f18a0106c2278c1be837b07e61abc2ed823f23ca2cdc85f8a4985ce042a500c37d06f60fcc2ed8505016e296c33980a314261a5c4b2955f16462134553466b86fa0dec1f986af0ffa19acc0f89cd816e26ee7c499028cd71ff41be837b07e6176c357893f107e25ac34b866b0ce60df41bf845523ca111c4dd809d259d06662e28198924b0dec1c0961b293223f69528495299923d63ed87b48923144cae140b78a0a08fc01680230052006c05b990c886f0dfc1c098e4816f2734014801b01362b6c1bf88f515e2142c571865b0a0a292405184910a5e2b9c0a8843715ae02dc2258ace816f141452480a306fe23d4578850b15c6196c248852f15ce054428b8ffb0a9224fc41f8a01016d10de28b96af07ee23f447d8437124a24e4214854d0a92121c3df84ea8923145c47a8af1100a141452484910f722b3c3bd8ab10896570c56b52cf82a202ea47ad4c711ea2b9c2878515259d531e47a8ae70fe6141452489cd15d7028c569c1510e1f1c3c2a648f58f9e2b8c5698adb15d6113456b83f7089e23d2575cad30f122bacc3d863d15b60dec1c0929a91eb2b4c56b837b06fa0dfc1c088f5159d520e845904ca8ef0b4c0d2547382a259829dec37d070214e429d834f16614cce1bf8381156a5a4c57d5115861256ba282d1150a092dd69998b6f0ffa2dd2999c7f70ff22db2940d18b22e21e6c8be51158462) (ReplayFast.packedGroup 6 0x1ffc0a782ef06d622fc45d88a112965a943b3824310f60cb45b1877315850df600d8abb005a13245a684350a1e624c7c480b702a62574acf82e7128a042c46280672b8a26d443a89c2803710c4287837b06fa006c21b860507e6019c7c48b1d13a219ac05b81531002606221bc431157600b42a5843595762734016401b88622aec016850f00520dec00d837d013608dc05b8435169627640a98801139a1534302893f07e620fcb8344358052006c04d8237016e049c2188abb005a0dec1be84c9099a278c5b7860531260fcc5098aa700ce112c1778b37097202945b196ff086e1fd435144318862113c218844d157600b43e78585086a2bcc57b84b915e910d621a8abb121600b221acabb005a132c218844d0052006c04d87cf046e161459789d9016e0fdc052839d029e13a421a83d32cb910c655d802d0afa1834360857d08622aec01685810ade0dec1c082d50e0a61ecc298b4d16a618f42bb83f708922cba360c57d157600b43e78b67099a2d12306c60d160a133457b460d89a6619a2becabb005a15f421887cf0b0a1b0426584b90c191b0621882d530f62aec016857d024e14f41bd801b06fa2d345a98af70c7a2264bc183c523b24384b32457d88622aec01687cf05aa11242be8b4d16a627645978671014a3e2405b814f120515f6c3d837b07024a6c44f84b916d618f45b244b986fe0e0422e83f709d212849444431957600b429c85810ade0dec1c08431164225c43e782d516222c6459598530eda1fc4c498f890e1a2a6405b96a906aa1c6c4e88067129e053c3358f7288632aec0168b27099a2c42016c431005a02dc5ac8f89138d10c601680b71682401411b857c805b10c45ac89c708622d6425c8a730a1e160401689ad312609bc55086c10666184455e49ad96b229cc2878b5f06821b04c498aa08d830ba4494443189720dec1c082d50862614c5a044b9897226b416a86c0935b2d0425c853d135a0dec00d81270afa0204b54844f2cc912e64d6837b07022d644e38b41061a28344ed84b90dfe1c944ea82ef1541276e1868581005a0dfc1c082ad312609ccb49853093ab64bc24f84872855273626484d1169d271e5a084d716b926ee3fa96fe8a97152c5b7450593762c021a8c35106ae141452d49bf899e132457b49bb953e2d2a492c6710ce62cdc8f28a5a8cd70294051866a9217132c588489f967e18f459d44e986f60df41bf838109d122661bd837d0702523c259947a8c1b2bdc57a82d5089a1834584457d85aa2d7c58a837b07022d6cc3d857c8d832d045af85810ade0dec1c08b5d0e0a610c26b8af916b2113c35fcb5b30f62c5431e94d08d472dcc2648b528c1b61ec1bd8381099615f45814585968a132c57d457d8c7a4a6a2bbc37d06fe0e04a5d84b32949152e2668b4a89d351fc2599470896f1fd41b244b5828a1faa233c6ab048110062ce979085bf1c9416f43a3862a0964a82819a804726b4011438982320ca21b8d44f078e51820b8c01111de103a0b7c1570b2e185cb778176804705bc1e181af0046006c03e416f82de05c41b883a30802119c1c4945e88cf141c23385130a3a2d12233c50708ce278c4ef82d50a3627aa233c4010a0e119c44f84b520e6154c05b87d3101a5f5c5a78b532e3a2d0225acb730a362d8a233c50705aa2d8c28b82e08803141c53b89bf0802146c2898a8b05aa29ea200c401035e019c2c0856f06f6524c25a88f914f62ccc16a870c874705bc0d780670a1e0e8c4df8401096a29ec16a846714e112d60a8964b0a911006052840114da479452043a386e205c40b7858106f60dfc1d18297086649dc9458421042a4a8a1d1c37102e205bc2c0802d0ade0dec1bf944528aa499c210829d05220a14a319465280a4f3c3d883a30e0d119e2c0856f0e1a2492219c299052e4a92218c5810ade1c321b8c17102de0dc41bd94452bea2334ac7838128ba10c4a328493162110c62c0856f0e1a0e04a2e837f28aa0deca2287890326518c3d8945f15be53aa200c0a3137d0e8e183826e86e305c41bd837f07460dc4a4095f511a6218415d829725150e8e1bd8381291257d4469886105760a5c94a437182e205bc53581570b0200b41b8837b06fa0dfc1c0828b052e49dc884925525061674afa827104de2324468969305820b2caa38b19162a487c23385c51f2e10044224389852e4a7a0b8c17114620e2410292cc871305c41bf931702de1604016838910fa066c189827125ba0c5497b438986fe4c5c30d808307024c7c1bd93050afa2344476840d09d24ca41c49935070d0e262cc838882e30e0498f837f262e0dec982816f035e00a42be841f08424ca4996959504164bdc9669207326a00ec0628171033621f442788d101c60e3414d838988624cba0b8c37f262e0dec9828421265a06bc014959504164b3497b8581005a0c4c18a827125b905be0b883a314020e8c0b783890076481a1c4c3a307024c7c0b7827506f6481cc9a80c512160e22218c5950b1e4cb499587b10d450e8e0b8816f04ea23e415d885f11a257d41bd838107461084107929a87470dfc1c094b7092a4a2a0b8c1af005256520b7c37b260a05bc2be837b02e2165c2c8859b292e5254a4c86a511321bfcc81417187020deca44837f29020df4a3a837102e24dac2c29623044228dc10991e5274e28cc1d1963908be)))) (q (q (ReplayFast.packedGroup 6 0x2fcb4f89f395821ad44f049f1848a4d2a4edc9f1046e160c2b88f8913e62834c80870713f6287c50d89f70dc6282c4ed49fb8ae2160c383816502be27ec5008b7930f22dda4fdc9fb1379280605f816502be0584ca598490dc6422c50b8aac93f702fc53e8a03043d27c605f82130476204c4f88a1313d927c60b2816313e227ec7c489f3141a28041c48a1c941b05940b09942940302fc0af816102c6071499f92c90352062c0b48f8913e64e3c1818a6293f705940b089df13fa2804ca189fa940302fc0b28163038a4dfc1228f89141927c64ef8a0113e1287605f815f02c229945468169142f062c95c4a13817e160c0b2815f0ae2058451e8f8913e650b451d870714460c0c3718a2503164d5c9b3827f258926e60108019137128364f989f6941705940b1833b071227f2501c88514c528067c489f382ca057c18495fb321527c64f88a2314ca0cf454349f193e20cec1a28a2693e328f419c8ac893df0bfc0b281612c0d27ae4fb82ef14c51a4607a988086bf1ff43389655150102fe1af80bf13d6115434880be93cb1fd46f749e3814a5bfa4ecd359035a50ba4ebc1532cc1252e0a798328e1b337c4c646a385f617a4351435f817e278c1af869184664e8a2e1c07313990d7e9d1823113d6277c16a835f13ca2ce45748ac516ee02942e1435f82ca057c1af82ad02ca057c4ec82b486bf05940af835f0d2227bcca5469194ce2a1c19b8a6486bf0d7c2c1816502be15c400c95170e1a374ca738a6e86bf27ac4a5835f02ca057c0b0869122fa04044eb87d3101a0b9418849d78a7a160c2b880190aa6545c38681271ba605344eb8ad9013a5c52348c5710af200642ed860920e22034a8b85530a56374c5a18b2d0d222d424a5ca09136627fc4a5814f30c92236052888c93c702fc4f589e3274608cc22949e3817e273c4f58583005615c400c89e30a5614bc58b8b292a2e12043b6844f163e1fc44f893a304622b440a78b0b0ce2029429d802102c215e4261901316260f0454b871b06aa553c4a788412d4127c6297852b0b0600ac24080190ae2545c58798ed11f9278e4f1844f163d27ae058868730e5278e0b2816102c6278c4f580f32d6927ae0b28161028e0b943e9855293c72c2c338853b139e05940b08163152e278c11781410aa60b54b8090730fda1f445948b2515a20cc438a814f05e20dacbf28ab693c71f542a943538e360d4a05fc0bf13c608e24dcc44f00f902fe4f580bf149a26e432d8a610a46294a4dcc571003227ac4f98a59017e113ca8c8a4b0afe009c2268419149a26e4010815f02c21abc7f589f1231601cc2118425238927ce05f850f13d62934290851314c2295c402865b314102fe4ef8a4513d626e44f98a5913c6291c0a788010a9a24fc41f89eb02be05844ae80bf13e20b9c35792b693e7006c52689e3148e160c2b8857f0af20064408852f0a56294ca8b8a6114ae621c19b89f3089e292a4f9c385288611341fb8a5093df160c2b8870c93d708fc4f1c16502c2278cca18a4293c73e244f589f114be278c179837b14ba6404c3749eb93c6277c522816502be0c2451f89f1048a27ac52e8237144205a496b49eb93be291452f824513e2278c0b2868b0bd264049e949e393c6277c522858302ca15c44f589ef147e0ce4510823714ba27c47c4830314be640452185e9048a1c2ca0049ef861227ae0b2815f13d628fc15795fb061663b24f5c9df148a0cec1b78a6093c705940af86d713c6539c1578a3e93c7278c1848a3e93c73e2452986e514bd0b1ec8782c693bf05940b1838893b705940af904d25f927662b8858331da2756186870c93a30c3c1848708939b1fecb7f47a781ea0c3c08347a58f4e1efc3d249c78fa650b2283c5072df1270e3fc9318937f06cc0dc92bc936b157485e49ad994e326a4b8cfe52af517ce2de8591035a17ca485c03b1215252e5038a150c7a287a492c7210bb1245601d80c512173c1c1c649039d42386c7538e9f2cee37ca47ed61b2922614c47e487b815e112c43d489f9b0238fc6ef8e411c9259dc7044899808601f243dcfeb2d0d1f3e3fa904906c91ec640096fe8bff006c3bf87830bfd1b064fe89c500e62aca35fca1f13d201cc58346a38ffe41d2335c5990719199e974943103f24e52306c30f06dd161618782408b0314744ae457d90165d7a011c71b004515de3d886668adf1f743db454b87aa4eba283d501126d141637282f72dc513a63fc854689731c541788744890b1f6c3db44378ede054cca7435380462454c7e41af86a61fdc0d74435a186516ca25841f28d106be3388d1280471174bd8401b8046006c0d744318bda0bccc084029828e111a011c01b0052565c01143818b1e3e742dd964086ff24144ba91bc86fb0974156437b902650b2170c90111c60fdcc159678816f606c49d401b9576006c1bd83810a0e02dcb8082e116ae2d045ac851106a34a5c93c848b29150b8600d97010a0e0dec1c082e109924a5c5b1845d24ea1274a4542e180360b8205bc01b016e0b844e6801b0b0215bc1bd8381099a614c5b795f70e0902de5ae801b0b0215bc1bd8381138e2d04c218b5915f257dc2278b5f0e0a1afa016c48524e9006e55d801b005a26fc2188505003710c455d802d00360df45b6854b1426278c49283510a720dfc1c0812731263e2455380b70e36) (ReplayFast.packedGroup 6 0xc2450689bd138208f60c589f0839b02fc10982c305be08f40e682df82ca058c35a960f05be27f440282c3144e00acb148a0d14390b7e51882c382ca058c35a960f138a00ac1618237155e27f40a789db05be20fc56388c105f66012161c16302ca1ad4b0780bf138a028c0158ac52e2a0734557402b817e05940af82c30e2e00ac18d814f066627dcb4c883f11820ab4173830d06d61fec50d431b80560c744ff40eb81d62b9456e8fff15b103ae35a80bf004e15fc2268ad108322b542858ae12b86145c56c402b8e2e0c7435a80eb100a02fc109802b06362a3c0c582390cb641ac5688ae109060b545724483817e028c0a885130176282c41c87c32abe269218dc31b00560c7416180eb0d6a160c0b2857102c20bfc079901314ce0b9419c87db14561c2c9b9431b863a00ac18d80bf058605940b084830316581c547448382ca05840b1933d062a4d2218dc16502be05841739607151e0bac1568a6680570b0c0b28161066600ac173960705ce05940af82ad13d5039e17386b5100a02fc0b2802102be058400c915f0d5626e403e906b0896581c5518aa5152e124454d402b8e2e02fc01589fb10c500ae1618333066a1c5c05f80eb0056039c0c58317ad320b760a78839107e557c46089a50f860daa073c0bf01461ad45128aa514c6196c297844f30ae2a4c2e18aac805703ac161833506661c5c18e86b50b0605940158571004e15fc0b0816300325d2416e852f089a113c20c95190a16120c073831b062e4e249c293810d7a4e0a16ec6b5100a28e432d906b01ce044c5b040e782ca0584ba486c1017e084c11c814f017e028c35a83570cb620ac53c882702ca058407382ff05b920ae05f80a30d6a0d5c0b281610a5e29fcbf588268e2f006c18e82c30d6a03ac40280bf0b0615c42bf857913920cd419989b7137a196c835988713ba26cc38b818b13de270238bc9cf02ca15c40b0801910560c549aa934f08420fdc9a6871713a520ae4e7857102c2058c00c9343268e0fdc21089d326821c5e225951885870c740b281630d6a583c1618ac7138a03ac05f8213155e08e416fc0bf0d6a20140b281632c1e196c4ed906b156e20e441f8abf11f623044fe82df10c62b0422696af15710b7e0b2816105ce0bbc16f8a8c858705940b186b52c1e271418e8aaf029e0b0c4fe82fb13be0daa18ec0eb046e4e8a161c6b502ca058cb0787f905aa2b02075ca2d01d6073210dc6412b7d073605f816502c61ad4b0789c5158a27f45068a8d110a3e2456340eb8d6a28b44049629145a28840758a15039a283455441cd817e05940af8161048a062c95a8297242503ae51686b506de288405f816502be05842bc80eb136628344e0824503164ad414c935720e2279c9a940eb817e1ad45169911144203ac506816d95462a5c41582d5154903ae00d80bf0146160c2bc85710afe621c35a836f05ce091410d82c301d6283c503882b02d70b5450840eb848a02fc1ab816502be05540b0816303162c8c7f4933b256a4d3c443888b039a072c18d816d02d60ddc450813d058a03ac07487190e2e5792161c0bf01461ad41b782e7025a0c740c58b2311120b0a18ecf891435086e05f867306ae1fdc38a821b063a288c4b9812d114e54ba18ec0bf0a6e2214507421b817e1dcc18e821b141d288e38a87f7017e028c3398357150625ca510c0bf137a29f451689f7141a298c4428a1f9f12087a509c885043d280e13f921293cf17a47c489e693f7230c4209698903b563c40e49f38ef256b24f4c1f52745277e461884113b75a6405f46bf86661afa360c5390a6e2d5235fc2e927891ad64ef89db017e1afc35a89fe8d7f277c35f89fb13b627cc3608aef15c2146c1fb8ad5017e084c11f844d14262b92360c9df017e084c4ed823f13e61afc4fd8a030d822da41fb8b3d089a27a2360c0bf02ca057c3fa8341066e299455f89c50a36028c15682e72dfe2574360844f1581280e05f821313b608fc0af8161147e27a24f9c9db017e2ca45688a33139e1fd4b4646bf93be02fc51086bf0d6b287c4fe86b513651afe51786af0d5628844fd815f0ae2058400c89e9089e26e4a8c8a2323162ca435f84210a56108c8e549e993be27cc5b88a03146e27a24f9c0bf0fea27cc4f48a370a425a344e749e993d25a7a510c9db13fe2bbc5178a211447057c0b089b90d5629024fdc9df13b602fc109815f02c227ec51d8a2313fe2bbc557823f1372083c51e8a418a561abc9404a3d95a202fc570851b089a570c56a4a23947a276c05f8213004e15fc11f8fb31372288c22786af14821b0419b86be9483057c0b0916d230206b48ef4a3d947a276c05f821302be058450f823f147f26e4357917c947b276c05f8213047e1fd44dc80bf02be0584357968d22fa26ca51dc9db1463554405f4a1781e60b924fdc9df13f6285c5188b71066e2b02518ca17146228de2878a330a2614845b48a35823604a2519cb29066e2ada518ca1713d320040a980bf13d20cdc62689c493d302fc62689e8945f276c516c0bf042608fa511ca1f066e27f250bc9db142d288657287f31442282a4fdc9db13f6285e5778ae5142e28862908ad0942f276c5778a138fe6282e05f8aeb139127ee4fd8b711407200405f968d13d127ee4ef89fb13e6148428f8b0e93e727cc05f4a0182be05846e049fb93be)) (q (ReplayFast.packedGroup 6 0x6041c080c9208a444482e40c9870206040648d9f20b9032613a90a704ea0324106959281931f7c0a2853f065e0e0413a95c1091e03247bd82750bee446481c8f55219257fc1bc8045042226a441591471192405ca83961d03665b4c35982b904d917de13a85af0bed0e060c3910b053614fc80f815b070114fe13a820902fd0e0629f8541145640fc0c3910b0536422406286b906f2123c2c680c9145a214c1c08f2f00662834008808317e6421a1c0c53f0a8228ac81f818722160a6c84484970d720de424782752b8259c483e856907023bf48414a2d8a7e150c30c861b212e40cc8434a2b830240f414d8f68830f09d48534181830209d45218283050209fc7d08f6d029628ac20585a10eae3f3c0c38a2d1f49061e12187e50296062417287572b725d447ee85a10e1615ec2ba87df028a0cb41889071030e08d411b81ed1f5207ec18a8cc30316338a521c2430302052c7b8828920be3d7c84d8a2ba21e04120c3c53d0a8228ac4d68185995632da0c0c18104f609dc7b8418184ea290c0c385a5030a005c52287df028a0604101832f22c640f41468f68948b291414a828f1ee129167d0828d2135061e521910b052a0a340c382a92135061e521910b051a0a5484d8a43221609ec146827503120b9c81e85af0fca052c17187df028a1b2c137826d002e061a521c2e714851b6614486d89487290c7ab8f6d05163dc2521cfb11eb60a347da4a418b9a182a51fc0c91a6128f61108205047528ee35295e29473587c2a08543216a42841eb90311e6928de01d963c941f12cc35b42878a7e1504143903f141e3e1a519c6f30ac25672518c2891dbd28bec909554945b1abcb014a2b8a7a15044d68ca2944f14f42a08df509b628962698ef0944724fc41f92ce9443143cadc4a1d807e450c03e4a159c9e145472b4a1193ba36b2507d119053a3f22143ca0f1f423d6c1438f68941f3fbc82e82851fc5198e2bd856d0cc52836026804f03b5282e29e84509413004c8a14a078d721aec85691112085280602389ff840a5c0a4fec3070e4a404c3b185cd2d0653c24f8c2e305ca0bfc13849ef8a4225724f6c0a52d8d27ae289959e93d31c6cbd849c785fa271cbf687d128591aa635498d08e030244c2a46f98e021be423c49e78d76164c3cb86190de625d4a9d888f042d26562cc84a5084a1e5477d899493c340ac13944bf897e03e426049df90365a4a4eed7e91b52146c6e549db8a425a7a4e9c0670215273e20d8446939312d408249c59b32366c2648d969383018489a49bd8c0617f423c49b9a8b2108ca334095812a18b40f749b7814a053cb5183f701761f0cb68883893673d7420d86290f7126bec1396c893474bf414492d6933f02bc017499d85fe36d24b9c1512d7122be3fa864706865a9a453c1512c9916a604485a8897f12fcac2872704dd222e023809a910f3d2c1d545798af217342e58065005d20c63f187d50eb920ae15296cb0309209e29099508bef5ccc8b145f58bee15542fa481d806601da2e7c5cf30f9006e00d99308f03006c3c0479d8036638a091c01b02450af600d82bc8e2f006c64846c18036625a35ec01b31551ad600d983c868f006c1a3467f803619fa334c01b2281196e00d96ea8b87006caeb4587803658aa2c1c01b2c1115fe00d899e8ae3006cac34557803654a225bc01b29fd12d600d94fc8907006c334402f803600ba23cc01b0b0d0b8628d86710c7a1fc43b682e1133a1e72218c52b20e50b1e45f88bb114222a416343b9a4b206b48fd431da56645e48b0431b8c0a1c8c7ef42df828612d2161c14f06d50afe1a184b6847b1c5421840fb901e03ea021c0432e61081e052967c839b00f44d141cb9002607a0e4c0412a1105b61038f1e823f047c23c416b8e3e62120aac3e1057d04f600d8213017e589a075c1513031039ec0783b8818f14e4bd6406d83ee0722015c15b1e8d009e3fd97d480431654324401993d201b44f6816b004e00ac010815f02c20064357844b00fa45f2036c1cd02d601b4013844d13c208dc572814f017e028c508802b01765a3441c883f0f86557c46089a506c6062c35780e680db1ad40b588050cb641ac11b802b058601b428980c72d3e2722063c51302d608dc0e6802b017e05940b081512d3e03ac4ff97490906062c547406d839a00ac35a816b100a196c835823705861dcc08985350d161e2405f835702aa273c56889af140e028c0a89673118622ec420813d115202d4418832100da01a450080c7039620742ab402782d600ac35a80bf004e15fc20c850b274608dc0b682c305be273c11e8ad085bf073401580bf0922144cb4f8ad4858702fc57089dd047b2004b46416d82be4e8c0b586b50cb615fc01384190a1600ac0b0823d058605b45078a3f16c10b0e0b5802b02be05845048a3f166908f60af816b0056058458d8a3f140d05b60e680bf07ee608c015945b0ae20064a8b90c282d705ac35a8a2d06de073401580bf02ca058450a830914fa05b411e8aa882db2834516416b945a283435a80bf058664440b686b5145a202416182df2c5202fc35a816b13ee2214306821e82d7073401586b5017e05940b082452d924d2c457818b1282281c804816a85bf1ad4516991106de073401580bf02ca05845078309031627c453a42c3839a1ad4516836f005602fc0b281611366) (q (ReplayFast.packedGroup 6 0x22c2234ae986b6076c1088ae8960b1f6c5824b098d821d6a583d4ad29ad2c1631787289607033453a4b01901e292a57dc6cd2bcd2be606483be935b209438585690e6106164d6818495ef297c0cf4af58e52076a579c53d034912fe40d84be95e3399472585131ccd2bbe06b802e95d31dfc23c4ae78e2a0bb4ba94ae595ca4bfc1e5930895cb0f441e2931095c705444b987c720412b866f889e91ced2b7e022970281bb30045d68bff177a03745e24add8896588256dd43f2e552b6656c84a70952506a56cd415095650e2252c4a524ad2b5e25584a929252b5625084a3093a52721dec5cf07791cb6396927b22b20f24942472d8e5a0f541e391548e5b454c1e792708e531cb4394847895a312d40a646859006084c05f874f0d0a006a567c62903b52b26a878760958f64aca4b4ac58af61cc2561c56b20492b063a7875503b52afe9959305078e4c3a311c62308f12af652380d69577604c5d64ab3b00215ac46a44bd80c212f239ec08d01651cee559873b28da1cf4a30473b8e761cfca324ab9957251241e5944095730f141e89450956f52ccb9a91cf078e47622a5d169156e152c8c94ab7878e0f248ca4ab590161be4360875c9567502ca03873928092ac65e1833d17b92abe04499288cc31754a3b440b88161982556c6ff1557200c3da44b7834a0af425b814c95531f6c3e8875c954f049c0a6481f8eca207c2984aa5894257b448588d3001a20dc40e4aa38942242a550c0472e0515de2d38576953f502c14e924a953b09a423c440b8d82102a54dc82508f12a662c78fd0952f04044154a9582020532549c29525f92a3e415809a951b022c04d4a8b857a053222bd70108ad2a1e00c8a83896a041a53ecb9517260bc45cd459b8b2e166c95844838906130253dd8bb09b929e648e84dc8297052c10f4a77853a519253ac6cf04dd171e34f85c694e7140416f4a6994d22e42538c6191f9517fe1ad85ff03b5052e0a584db09a637123afc30f101e1d7a537c28505224f1a536d7cf19fa33e42688cfa94d7047401744bd897a3722534ccdb199208f466742dd85de062c16e454f866a153a533c35d01e605324fec3070e4a200cc9d875f0bfa180c00d840b0d0227f2532d02b302d268ea4189a323f91e763ce874a8a53201c294855294c71674bce4a61827a08ba52fc05f00b6053252ec0d50daa0d6252dc3d503723d3a52cc04f03760f3c40e4a5787e21abc96d4a53a97211fa528c0412e5d293e2cc963e84af0a2412b409181220532526c29d2f251b1e74c8e950c8e3af22bfc59f0afe61720e7c5a7039e2a2436286c70d521982525c7230ec529261f384c49383317461b821f05e230ea064c0c91381173e06485ce8e03032438046a981921aa2523c0c92f89291606497ca947f0324ca04a2781926522510c0c92249282e06497f2940f0324c44468581921a124cbc0c9219d25de064983491bb0324c51482b81925ff2366c0c90d992096064989c90430324b3247eb819261023f2c0c931511f5e06495748ecb03247ec475381923e3a367c0c90d9d19d606496dc819f032406745718192375a2a1c0c92bd1150606488208a7b0324af5448f819255fa205c0c90ae10f8e06487528423032441241db81921faa0a6c0c9029906160c28ca2828b2034c6440c9932e076c0a28c03019258dc1f8848f0b1e084488291891f1908460ed8f8d028a411488891290be641420edc53d03b605141e2848f081605141c18f810076163c064963c83b70514601853d091e0f442c781db07c608442a08fc121f2442c345803b071a232ca928fc7147e41a488790e887c70f8c6014541828a03240d68f4e8a7b150c60183f1141508460a283831056121c52241458422051485a42a98aea15b4305414b9b3613446cc4145829620ac8648a071806019c0648a210fae14f42a087e50a860aa4247875b0b1a1ce40a286f11e023b944bb952517ee28fc05288a68553052c4158c03019215042a18f8321420fc415487650cea23741868db891bb14f42a184cf073a3b8a33ac53d0a82289c33a4765829620ac86487d70a7a15043f290650ebe1cf433acf01080b133c77a42a98fae14f42a087e50cea1d7c6fa414b8296041c82288dd215a300c064910f1f7642d47bb80c51f0200e4bb488d710ba0aa446e8c03216a3ddc7c0910f1f76032482290ad018a5da442389050a863e0c2d0875721421014aa690428553123c15481ad0ec9291682290d294872164a9290909473135c2668dc4945b36f42688db8945706e4b624a0d8ada1822456c1b92eed16160fa858490573e047d08f81093e3dda3efc0352d891b66268821e8ceb032429e85411b2e0c346fa45f7806a06ac33a45f38b321b62143c20d02fd06062ba870a828b0f0c1e88a38819317dc0c080c9052e102a064c2870bee0aa42478181035a164406481450a7a15048448f71211e00e424588dd20fa0f441c688cb2a4a26b42f9418181920a1c60181811f5a1b2c13a85f70816051415495b9042a23747e48fcf091615042a188ad1f923f047ee8fbb078a283c2ca803b0c7517de14385a11ef61d5c06481812a9a3d7c7b4453f890e0de61e99712850f0a1c0648fe321360a5c7d04287850e0de21c0c035009a06ac03b437981923ed414e8f70850f032414c829b1eb5084677b95b8828b116c82282868193) (ReplayFast.packedGroup 6 0x30ac31e8c1a9f67113c16a86649907322464184cd1901315e62b8c6f05d2310a7d8c3d7238506160c28b2a897b12f4223472b81ea561439581a49f5b3e241204fa98fb61c7c58a4fa5876a01927d0c5cb15f13e3e5ac8e4705f236025b0cb5916c233320f4c1e9045d28b6516821e9f1b30944aa8c169eef1a1ca9880b12bbd3d6e3eb847896a7168cb0141ed8d0e07b2591cb53164606dc7bb4b2b9eb62cac0fe81f927393d6e7ad932c96f345bc1e7930e83db02c411741eb84423e0c11c89c703da2de40f54add95ba0fca7c3c22f04713e0e11096d49f0316bc46a49bd83f607f4963462b893e128492e4627937a189c31583e296532ca49774f7ba63a394a53cc0cd04e51bd6467873914f11bbe37a85590ddd3dde0da91e69ee30dbc1204f6d81123da611297f69ebf597cc464f5ba59a07ec97b480f901e3d527abc0d1065d3d564058240953f2a7c9724f4b819a09c27a3d58125d13cd68158a049e63645c1204c97992e5bea797c44f04813c7ec0e8e569e0f35e419b8dd494d70ccc1a08e2483bf077c5358328955b030c06293ee86a31bfc6768aac805b4a5c1a8849d00593a663aa88251d31123693b9295091a4a7a780c0b108a92c365868ad49dfb4dac98281ad2929391672385e91c893bdeb738cb69baf375c1df4ef59c92390c28a8e409d0b385419d8e849c3f5c6470f8da09de306b4910828526a93b7e99398449d7b4c7c9038497265d3a663c38ac08cbb0c5461c46578cae19724d1d94b13453a2e250848724c937be65592f89bbb47f425092f29baf56d42e74b75852e0aea582c7e3160903360668b748cf319e42ec4abf95ca2afa68ec7250eb534663bd87d699c7338c68c4b679a3a2d9a6e4cc3b12aa3122539ca7316dd3706c0186cb166b03440668b3504d9367610f8d9f187a17a46ce4d9f8bda61d26cccacf083518a63ff89e28c4b1894314848f3209356e02096112ce216bc3b04acf8c4a2b3a3f2c7e515e534c631586271581347e2b48ddc9a3b3474a0b83c5283d34761e583d12819338e2f68ce31d0d34666718c769a2b1f24b564d1388765dfcb784af586ba2bd25b1d8f91451197632e8b629a23579c47e4cfd8ae615ac3054ced8fb61f443ad4a0d8aea28325b1c80316c5339ea699493078e52a2671c5eb0bce31e266fcecf191a17a47664cc38ad263325f7c5e917dd32ae655829704fe4912655d3d3050a49aa653d2d923fe0a049794b03a0ae211a552c3d3154917fe40585fe93fb0d744fe47df83721f7a4f8c3cd1059279e07989f0915f0a0c4f34505899a141228dc51b115d245624a891495af128c56b414982922c0a25cc7fb0971326e36589e0946312ac51842658efe099256fc20915bd2ace1048ab287f31b2c1fc4c91807a5bb23bec3e931e5047e3be811e8cb3196432a801908f114f60c4853c82e30ddc0b84c5d892e5d5a4ebc67113ad1fae3fb966288fb034c23e461d8c3a1faa3dec1b30f79196ebf0865a868f00641a34c4d9caa395c3708e4a98030a5c14c925c953b047454e4b0d89322c3256acc0115aa64b2601c09715053006a499499095249da438c84110e12fde5fb924d0916504258ac01916291c060468700961b127c5864bf7890e12849294bf391461fcc7454b798ae60074a914b778842508a54ec019153a0cba5bac0d102990996132832a944b28947804121804a0484ade4b7390161d72131c26306510d9e3fa836696e3442493392f7050a4f3a54ec1e1153a0cb258ac58316292db62908b6c880b135426d84049207240c6cb4b6f819e28825b6c7f32ca25f2205bc7f3016e15325b5ccfd19de0bc467341098d2203d47c1810896d30d0461545878cb220142c385572d992d9ea17941d02e660241e7974b235923760d088dd033d1f663e0872d052e1f625b2ccfb12aa33ba5b1c6c116121ea40ed4b6185f22d6467a4b5f8126105a300c60108f12d760c58cc896b7209469c4b45968a2d6c67d84d91a492d6e26a84d719f92d6617a82fb043d2d5e3bd8b1e969b255469249bfa58626fc9ba81ab26552d2e8a89217035647f2264cb4b099234942668d1c89932d342648d1e969734645a58d1496ab46bc67a82ef19d92d4e974942f037246b25a8c5692a2d20c6bae81768cef19dc33c86f910612d3e0c481a10a7b069c29e46d999b61b6466b4b4d89ae2d2e2688d10968b33dc68c84db1a2908462b9857b0e6208420b7c37702dd2d0e405869f0ea217fa5a0c76f0f9d2cfe15a8b3d88fe23f259dc32f023a29d41954b39a86a06e49754b379d223a5c2688e92966b0d6c0a649c198ba2702599d2d103fa4b440fc939e965b2cb48ba406180c203d41e04b2d965a465a598d38f25ca07e4a044b2f807a16f40d68a988e0b1c148b081fb22cd1c160fc81fd231d10762b485750e09048e049812308392cb60fb91be965760ec9db4b29a72e07dca044b278c56076a411c8631046270a592cc6912aa321a46ec5691e611406079835d0e5e0b0446e81db01a61402591d32b037645ba280c13f098e140424049c19382087c17d8d5a96430c9c16f4b1f900a1ed258ec8250d9e0ad258dc21f328a365a58ccecb12ba392a394c7292d1d2c5e0a38106950f2a1c01f810a945f12ac5174b158c5e11e23c1c7830efe26f2589c5a511a92c463fb8748961f16642ce939126712c3656a92aa9617)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33542658cd688fb5c3423e834e8b9f173c1df4ef782d640226e3c0191391106eb028b1085bf5f1c3708c4e8127024c20d82de9ac3358417a82eb1bc9338e67182931ded34b630c8dc699c35f0c6968ce0a17336c4557857b16690c9e16f8327164d0bc671e8df305e23a92587cb0f2af1018e0b08063005d140ec84858b0b26528220dc50308352dae17a82eb19c906062b4818096cb2dac5b240d18d960342850d909214252842c9949ea143162c2c694a29bdf10845384dc78b261944ac895549957371c10f4b5f9956648c6f744fb89f62d7a647cc7d191e53b277dc5991df53ade39f89569c8b391499a8593266d39162c8858d0b164ce261dcd8f12ba3742149c29312aa30ea487c5e7121d30ee6718e4485273adc61d82929d6f17b42f48eb69def255477b46d38da640225bccb7907ae0f2c8b54f1fa9be07e49e046d98db24282647cc9509a6323a61dc5eb1d71035e0a380d7133d308e61d969f18910996132821e94d729ac78f45159846309428a8c2a9f1f07e49cc431da3160c740fd917c96db1ed45b68f8ea16b4ce497085f3241942be8d48425234942b62128421251912feac284bea02f163c1c34a15942a148480b436786860d9a853c3432d59420e00c8aee94eb420c53a50a1999a44ec66d509b8612090284bc9e10a61175635585d4a12364f410f4f119e22087a845c079139140e624392049c471dbc3b68e2295df0af45775017942a144c73f4f57a1163632788cbb309a22eba39ec73d1b7a37542918da88e7b1cf46d1851f1b591cf628e85211b8508b6116873c9a27454493581b923f9292e61c8c4f066e30ea4eec9dd1e2126b61f38d12915f07ec45741e9901a292a054c0a903d1188e0b18622896f058425b48878fa626b21bac375110d26ce04589b29c0b3814c174af1a02e2bc256dc2e715b53c468108dbc9e0309bc7ab826c8bab175410786651dbf57ec1204cc3838e573c1394843908636ba331cedf2072455a068c26f04da0344af045d5841e2824661866505aa198c30882412f6e0dbc181823b034a1752331c66505aa071c331826f04e203ccae786751e025922600c5730e612a7e24991bc9527025c04c8a8285273c444aa8e86851f2a7c149828f152647f2147c28f051a483a54fca9f18024bc414d91faa11f01ec03c802ea11705445d24ab981be58bc37745d18d0e1152149c29105160a4c937426b84de2a7413640cd819a09aa219c5d108665f4c9034a7785c236122e8d26714ee4bda132cda909a236920efd4332a6217420cec26503be067423c437195720dc4a2240d381a600ba844ce7f08ba39da836c58f20d9421e92f829d2899420e1ad826aa0eb41d41eb83d3290941f638a97fea0eb474c8ef83c72389277e4ef826c8da709ac369832e9b8f13446e3406580ca00ba834c7c92cc1417e82f9465254a0a049fb50659446151a82fd05f05360a249e7505fa4860a0c93346958fee1a5282ec7f90e89415e04b8099005d414604b80991391413669a83331a7d0c9616682cf064a0b7c0a6470d8fee17a43868742835f1c540d75049a5ee1ce497e45d1a27a067c2e8805b088d253e339894e933f02ac4cf456f8faa15ba822c0cd140d12163e98484942f285c1884f0989b2132c7844b8fa0962e3a821c11f04d540fe1a087ce8d6f4bfc98092bb25961adcaa4898aa07b0cdc3e74af5856a299447e41a3a866068c57a50398bee4da2099c5bd0265405e80b851d0a22393a192c14d064a3d2a620c21f189e312c6208c3f188e5efc170503384d6291c13680cd088a1a22818cfe9047d1426aa98508a043370c28a8dba9c5b61b473683331c593a16288851f1b9d38de117823e86570cac7428341066638da80fc3c30c153c1e261953506211b466c3895d1b790cae7838d8c865340acc0b832b06521b44bcb5017af4a3942806c5e90d2517560f68454898f44f40d08af70ba2175409f814114e6131a804c26f01de0412508d009302d277650889dd0a3a3752512ca251be94026815958aa00b45dc99b81b325893fee805894a966b2cd41374fef87861162512c40514493fa60f694332a61299653297609fcb2cf44d14b619a922fa46fb8ecf1d9a221464642f796c20bda52fc189034e049c52f8fe3824e29124fdc9fb0c993f760da81bb266135f66be80229fb3476cbc0947d079e528274dcc7d191730643238c8a93830dec4e0488d99ee38f45f08ea7111a3a6a7e8c2130f793f3e11c86a1045d143683f850c9db33b642698ed29f97191c37942f7982e30a417b8c129f9333cc69282f119d13ea601d803722a13e3e2ab87b480cb12d40324ab7ad2231c235ac099012e1ad2048c08d0121152e55b854b03f21f025c7c43f02992da654c8c1316d2305a5bfcb8f17020cdc5bf4b77b1f214c2596c7211f511c163828b2c96172b3c5024ad9810a2c2a252cad9249a129492e4b27a01a2c9c81249fbab220e2a161c9fb05852a6654c8c7b067e313a558cab106862f7419a8bca96632cc47c7842516ed2db63ed85d896635064a1b841f284d2a661a28343187526d61c589b515312ba600c8ae90fb65b6a594c6470ede2db24decb29137a2cc27e0c23322793e3ea0a8423281d3226366847a8c5f10fc05941e38116078c3174a399f1e31a461e82f7191128b610f8a3914593eee10682b696ab2d549bd4fb5984e) (ReplayFast.packedGroup 6 0x18443324155807e16a2069d18525c617bc069940102aa08cc10794030b2e0abc8d583ef0afe45b49f092490e5357b49fb457f87860554069940103ea46bc2bf43ef82aa083ca0182af2356461497180350b2e07d446988610e510abe2f780d328020554119965907e257f4307415581a650040aa82af14ae46aa157c5ef04424e348c292e320b6058411480d3280217340aa82af280607e41f7878116a6183c9f083c3235d1e0606986af28010fbe06994010d5e416c0b085ef0452034ca0085cd02aa0abca018221271a461497181f904260fbc3128cfd27da0f0c4c5887d11a228ea1f7c5ef044e034ca0081550c9e416c0b082290b9a0abca01878127ee1d643a8918525c608849c681f904260fbc2d193e107a6024c9f6898b2ad626c23c0d05b02990fbe0aa80d32802416c2f78229091e1d643a881610b9a0abca018221271a461497181f904261e0430583ef10fa262c58593ec87df0f0c069940111a20fbc9f68a3b936215fe1ca93e087df416c58542af8d4a167c8948a3a82ab17bc110938d055e46ac8c292e3279206d40aa42af81a650042f78221271a46149718057055e00fc8d2940300fa07e41e183ef27c2436c8bd42af81a65004b2c85cd0d4a28ec120857f01f505568c292e327ae0abca7381f71825034e2f78221271a46149718fa7230a4b8c06991ab02aa47149f34155a30a4b8c06991ab037217bc110938d0426158c42b953b13164fb40aa859115a2500c30c81d300164462568c08b1ab105561ea83cf27c205549f340d38bde089c82d8ad100ae058401f8101152e420c069814c95a3461456891a5a30a539a568c2af0bde08849c68ad1230a4b8c9e481b718263e9e0fb93d695a317bc02b822702c2416c01f8097057a2b42521c5910372158c1e78a428bdf3e9c0fa918525c64694a008591249200e42f78729934605da2f7d13d27ce4694a00918525c63e9c0fa91c523560584b4185692e3e15cc39493f707960c0c11f868b249200e42dd859110ae217c42c9547109e2344a9285ef239200344d180daa39344f49f383cb00ae16ec1d684cd1f3a010c9f051c58b2206e41e791c3809e44627d3d1a52802461492489a31f4e46acb8f8239228e08ea7d3d18525c600e42c881b91e763e9c42f800d106a01dc1e183d52d3a4f828d2d18525c64694a0185cd034257f43578b530c1e64149f083c310d24e340fc91afa30a4b8c92489a3211223e28d2c5cd0342083c3528a3b0afe03ec11c440b82c2083c11d8229081546168c28286a347010403e51958b9654328c2c2b1230a0a1a514c4f31451464e25083d3146d461610695b727c223942c48569121250048c291ab07aa0c2417f824104721a2c10987bd26ae28240d2518982022a9a8c2c04120b608348c0ca970135436e210959501164fb2844c4a127ed3d6e9f383cb078a5004b9293e09c6f12845ba8c61aa2a037a459c8b307a60f54a6c48b3a9420f5ca4c42c186220b04ac597488eef10ec1f941dd8eee07723f0d53b11651d36630895518c51c5e04b809900325b844e44579841e1abc3f090db05aa15e400c874d1006116422a87170d7a076a2bcc6af01321f8486d85a1012e0064c82860f2fba18247ad95f107e215e40944aab840a38da3f0c6af01321eec0938019012e12d43f096df020923d63e988f48fc32aac6b087e1104204126b0c0192111315e6b08c56a2f336346b68f571b163ffc6c447d78f5e1eac37f87d70c113d6e3d787ab104a3d6a8bbc04d035644622bcc141022a15e28bac079096a29128b6c5a3148142b694890ad24f2108c939516ba47e108491d516994c208ea644c03f10412af66448abc871f61441c747b78a5a1de440487b6a2cf2e446678073182512f60a384bca2c70c0c59a516185b241128afc15129f10c961928b34a08f15b42b49046a073457c2509038a2bf4c0c24591fe93ab0104c2f41e9ae1e0e540a240fd828a1c8c26181e901fa1b244ea51578d1609028aac38509b20f7a487c90f1295454e1fb966ca28f204caa04eef8d76030c77751438d42114c33d868704754506310994ca26b44d43fe9200a26b32d43fb8cb6a25318742054b5d99822d7460950898e2e2aaa570c61903a922468448ae08c93164c4488893111e563c2b389750c9244962ee86eca1f711742618c449e13540405c4df58b960f9487d42cf83b60b3c5234db99b2e28962698db8880b28946fa84051e11446601a978a8ca31e6c3284d1988f234648124a5394a629926c8c2892dad07ae11081eb1b21444600b801f00f9442e02980b2a1930f4c86451098cca0b5422c51058d56441206bc14101ad4416107909aa1f3572406483bb889a5c241dd50c9878a475a116c22d02992ade55b8c509ef73dec32390c8a17b07ac4df4fb598ee44ec65a4b7996f242f48b94c97992e3ed2874d1c1289a0f54a364b05920a11ba172cb0505c94386bbc91be8eff033459a81190efe42e41975087a10e4bca869c7951d4d433ec839772a193190474450c385962cd25a6cb4d19e942f61e6931099c736fc6e1863d1b452dde5258b76984736a439e969f1b052dde39e8c22964b18445bb4aad955a3e9a149c29319c62c92698c0ef020d1be63e387428153084c05f892501521be25fbcbf728512a6e40387b48eab16b43aa8d31153540167d790e5037206cc8fa900499af)) (q (ReplayFast.packedGroup 6 0x794780902b0ece13e41918a450466089c28782a107760f6c3e78341176a2ea45d882e117550f6e5ec8bcf17aa0b845e843bb817220f445089bb06625a947398e4d1cb20b8473743319bc2378c6f482e11bd90a8619880b9107a22841dd82a11bb23fec6c943bb98be5a946564331981e2f045ee8c0517ea1ffc1aa871b0a725a9433896b0854302e441e883f122e226c45088c105420cc41dd88911296381cb528f0a877740e414b9219090e613c90e43319e0a3fec73642a1a6c258d41508e8b12150c8e225903083cb0d6c19181d915821114885408d86b6006440186110ef6573c0b5808d04de00fc2d481c70f6a109c56086bd2215073e1869893039e3bdc30841cf88ba041407780f12d0e0c3c1869893023212bc1fc81cf06621f74c8c81a51f0d073e25684af3126041407783f907be079422e80f12e120c3c186835b003264640d289bf0472073c112918b0eaa0f6c8be844f077633fcb9c87d903fa335a257c45d061e0904bb38ced020a03bc18698930232202c53a832c87bf1174186817e83cb1174186817f08ba5a1c187830d06b60794bb383df1eaa0b7a1efc3df03cb117408280ef061e0c34173989302320d6c36b83f90c222da425681e5182e2dec615814f0fea266c45d88bd2abe258c25783311582070c33e867b182227b460e44af98561d9c3c287a10a1e5c0428a41e5861a624c08280ef07f218440f299192e7912b6187847b8482117600c905087bf0464676832c83cb16144058611061a0c3c54c81f5020a5c24b438019047219f411781e503ce12d401883db089e11342a9852b247a01bc1ef970f2cf631fc6348b83190a26dc63e43df80321ccc58485891f5e43944ab90f687b70464592812880df01bc61e438582320d6c644432fb23258b2192cdc116e10b7e367832483d30534197916103b5039e47e8ea480df039c61f83c300de31246218385187e0b546278c430a4607a42958c4705be5c3c38483db29121b241ec43db88b643ea16fc2df188e064462189f70dce5f0c40683db0986311422e94892b820e446e68ebd31264a542b6900915590f6e1ec857b0ada1b342e38b0887b3120423d91112e110b7eb4e949883d30b54b8087092f865352037cc4300de087c0f4845b0986311422e8c4729f60b7a0f4c06f043e30fc621838516fa039c0a881e90a9224f448889170a8a12b436b83d907b6311439180f5020e1d7c1738dc887b712c44f4847f2bfa30da1eccc3f18860e145be80e702a207a42a4893d122212b436b806f043e245c47085450786130c62289e9186e03cc18387250206019c1ef85db16e6116216fcc4300de087c22d84c3188a11746238c3f16fa039c0a881e90a9224ec4798545189e30fc62183852f7210a431e864707ea312c6099693046e2dda037c54500de0f641e181118e664402037cc43187e2df4073815103d2152449d88f31272248c6cf806f0dae0b7c402811107b630e4be89619188d0f6e3bd8b1f0c625ee2088c06f0bb630fc621838501ce07a41e1969d07b6524a037c733187e310c1c28b7d01ce05440f48549127a24441e184ad08b65a740378c4729f61c24a4c406f987e2df4073815103d2152449e891118860e1425687f9095e03144fc89f508c2540c2f285e102a2152449c8923127a2624033806b00de042c06d82e7108e417442a88170f8e0ff408884ee87b730fc62180e716fa07a40a88549127a15141ec87f911c20b7c2968c4708ba311407a85f907b6019c08245f9879e540a1eccc3f18860e145be8c4901ce05440f48549127a23841e1915507b20e6cb4e95d083d3147462140e781ce3d9410f40e79f4e039c81440fd85ce27ba073c80b0786310c86b84cb089a625462280fd03d2130c34880e70bf25e3cbfc8b6ea0530f0c62190d709962034c4a8c4503d2130c34880e72f1e114c2218b6e9f4f0f0c16a90d69ecb13646214f5b96fa3124625909318593d3e1fb966d2ab61faa6acc7fb05f65d6a67ec7f909b601cc86f47e5ab9a574c3f24b538442081404a4a4f828e2a3c01f968683cb009400a81e514c1292e10682a502fd28ee2558a4e81cb06d414880e48f031734a9180130b4a584487f96028e530f4c7a74651893a037a1f7c3e930bd082e0d48f6481a7034c9ab918525c6082c0d481ab035a4f248d5940114ae07d49fb972524924f8425083ef1eb617be4d188f887df461497180d326ae082c0d69401035646acb9293e103524f249fb924909421754a018a5703ea5e1c9f68421134640a2105c20b10be23441f793e1230a4b8c2ea94030b2e17bc924803f0e5246aa2f7c3ef27c2461497185d52806165c105885b2b1e217c46888572a9627fc9c681f90bde4fb421084032bea461c34583c3085e114a2f7c5d5280627fc9c68619230a4b8c0fc83ef27c200f42cb820b10b6563c42f88d10116026c1c493d70ca24ff42f79249078642241c64651884a19422f7d3d70116461427c89a3056a17bc9b98237149517be1f793e10416215caa380d326ae114c217843b27ee4f9c1e28f9687df0fbc9f3857f87c25a721f7c395280215fc8c292e32dc247148d5420b87de50048c292e3072a4f8410581cc87df0fbc105d3d7230a4b8c0fe81f728064e34355820a8aff07d48c292e315424e340fc8ddb28050fbe8c292e30b225dd492442af841e4422105c20b2f6e) (q (ReplayFast.packedGroup 6 0x4ac430e840a83a317342d5915d0c62074489e968103421e04943801d0596483c07d848f0ad6168c0f9927f246a0f240fc859b0c1e43fc4d18d6e8b37483c2d5915d0d02268c15d448f8b9a0684183860881f71e042e681a10596123c3ee859b0c1203ec11f459b8b460c1c93f8631241e166c2d5915d006a1892247c6310f02483c2cd85ab22ba00d42e681a105963e7c24785a324fe0c1c312c60f0c4a234c430926f03fa652c15d41d18c6216ac8ae8f9f0426088411486ad246a1864484920f006a166c0fc81d12a76215c0bb8275091e411c4d1448f8b9a0584304860b0f06123a356c221246a08a41098f9f0d1216ac8ae8909241e00d493782b5290607dc665820f2562166c30c81772b320742344c2cb1f6e5b2c00f8a070eb21ab4b01422d862a49ba091cf9f0c261864091822d24691a061e192b10b3618cc957803510be23441f58625a54a0f0c7cf927f13620e34357929311fa2c343128fe68c6716a40dc91c28c3706d488c45858c36161431981a90b52483a319c1a9241e16ac9578681036e49741f386328d030f0c0d4920f30621084b6192928c670f0c0d4920f0b564abc7cf807900f6180c952983122f606b4911872b0cc218cc227857d099118ce13a823b0482089c114836d05be520a0d4c20d0351186e1f6927e835356dc28185c70352488a301c421151a4a4a2ffc9fb03f649ba2fed5590b3f0834aca440b8d4a167c2e6840b2b6116ae2d5972524fd16ae35796df07e20aa488892a50b5617e61f885e5807e617a2d5c383250e1a441e295e7253a614c79241a9a4fe0dcc952815924ba00fc54692930b56483c2ce81a92b2a5c0c5048a1d010a021c91a894307ce186c53392af250e16f47e3873f12a618cc42a827504f21acc59a80d28b5749fc952925d02fe546c2d588d5328e4abc95881b10e7e108464a45c791ca15a4bb181068a0701141068a8d2526242495795f92562140c93f8f9f24de1794345918122ba0f54210861712124abc10680370b8e27ec10981fb156648d22f2c20d213605fa2e3c421136223242e3953b244607ac91a81fb1315171e4649507006e16f402681b330ee1a2cc6281968663488c2e383310bca15fc93f45e58b220f548bb45c78baa4ac42d4c1fd24dd16162ea92b0834f206c4ef96932085017e0c481a700b6017c553452fa67207dc9e14515ab5e1162277c6190f36560a0eec68103b9067643b819d060912be9ea879527a112b620a942d06f61f548b444159f9e09021efc49d0a4d0f6e107823a821f1dc4129810e8667387c6d08d811b36276c6ca41cf839e042a198d1c5250d0b867688ec91c4237dcb3b8ec681033eb4107989306460c3418782e70032025c1dd83db05c23fc404c8261096a02045538455061e04f2170c50f02425d5436b852b0a5e1124544841505c20ccc19883df0f9e1f24717863d2d110f7e71187ce86630ccc1988edb1c4a37ec76b84ad20f10cc61988eeb18126474787433186620f7c7768bf51bfa252c256d6d92d910f7eb4b83f712564f34462824520f2381a198ce391796389c1989078866729ac1a083331c722f2c7138e3312960cc61fb88c3120259b2170c33114d60f7c455833b05c10f7e5ee8e191d1239fc730969707ee249c47f966c86630cc470c8df11cae39fc2568e6086630cc41ef8e171cba39ec72984ad848a0fdc9e643df8fe20f7c7058e231c9e53ccb6443df8c7a4f5412282e19c1a0b8470943db8776143c191874f0dae0c3c18682e7024213bc1ef83db0a5611242568d8f095e364a256c4ad1bb235fc6d68dcf1b6e5e3483c44ad8f9e1dbc25643db82420c8c173830d061e1d3c1dd86d70a1e13bc1ef83db2d3e37545a08d7887b736341ed8d9289df143c16a852d0da230ec2778d6d1b1a3d5c6c18d8b22f21ff408987732d16646c6c244ef92ba36a45d98dcb1af2252c46188e32d2e26ac6d9968b1b890f7e1dd850f06460c3c18682e702420f7c6c98dd9177235fc4a588c31282238cae3832b0a5611246d68dcf2d2e36da1efc3bb06461b5c187830d02420f7c2958449095a0cdc6c784af9b0629dc6c544ad9ae635c46bd82e11aed0f7e19182e7061a0c3c1dd850f02420cac4ae83db8a1e1b5c6b68d8f1eae1dbc05b863d1b050eee00c81292b92021c08a908e864709bc79842a1a07264d2137c0191525079610281ec827b02c411f412180320d6c08c989305420eec0f281050cea041c2a1830f0ea209bc1c286030f0617f403d848f064604f4017899f0e021a240904323953a0902137c0190c0a17fc33d867d2ab202ca0f2c2a1003209bc0858b4304de042c18781e5048109be19181010c2a09ba1ddc32305425aa418682b7020e0794b354323854204641ad80190eae041c08581e5007e5c0cb6d878310410a86046810702165734137d6db03ca073a134d039052209e491d84872481079600c8097013212d20e7c03f2e0502360e7808d020219d41ad8a4e811b0794c49830d039e040433a808d02320d6c04b94e1013204a4c7c910b2aae20820f2c1cf02320d6c2a1830f003207942bd856d04d21b2c584880b20ae09020f2c1cf020219d418781e519da5b6c102822304710796c49830d04de071c08c8ff1039e443cc49830d04de4444187881b1e0e17549b186d702520f0c01280c10486040433a808d013a0d6c2a1806705ce) (ReplayFast.packedGroup 6 0x4de4a5895710b4505d603f8423018e165c14e91ed00720d2477793f901aa1b54210949b008e059c31881750b463f748b881ab059655c413994b113fe26e418983cd14aa4eec0cd839f062e25b20bac597053a00e46308174869301fc211879728cd031e03f8421018e4c24130927a8337066c3f0834884c301fc210826115be0114bc7820d151e071c0a385c709590a56296981684c30114130944915be4ea40fd94a1052a292c9ee42958536030c35d83a2818f031c84e96e122e5031e03f80c7213a482a063d4e50b62031c2bf9310818f3fc4a7285b1266e019c2c482952646031c35d84e325bd031e033932b266e128c08582e7079a013c1cd80330c2e0ddc259873709c65ebc96f815d018655ccab28847109e551c42a881712fa17142df83fb0de60ea43c580c689c75c2423f44b3a656128c259847f096212fc271827531a512ce25197af25be1bc4061977a852b4cac1e693370946031435c861d04ea439414a92ed0736019c9958b79096611c4483951f141e411c960461d818a00cc2598b0301c1074e24491bc80ff43cc317948506e6165421294c1251e00ec00c94bd094219740228adf2766186430e86ad0d66477cae495ed119254ec35e84b501e601fc0e982130d9a2bdc9b846cd82b6013440b80c314964faa35ec04521e61a22359d0f3221e5314a2c8127053632241e18a368d5b4a3ca5e84a10b2a042ca12810701e251641468a370786468a344c20d151d1976a42928f297a197498d4681878a3c9232ed45903fa0a5c71b46338d421162317c047213a545cb70931b0b5a477ca62928f297a128c14e80df28b2235c42e82d68c4b0a742c986b9092e11cc486890510c225d47e589808c3b07eca2c4143828629ca2ffc7e30bfd100e2ca84028c13163cc06459b8612458a25ec8070b35104e07796bc80b7016c5e342638fc612f2055c0ab0825047608e826287d30fa44ea41a38b1626d20b0c1610345180e2ca89fa86b70d6c59d45ff8fce221a2d5ce85204116a619e8b28891b00b424645a39fba2ce2180c3013015166e3bc98148b0b019c35a4429890e10a20f7c09103dd140e6098c2118521c4c6148c251836406460f43eb840a58c21bcc3790ff21fec72143799d722004723433186621ffc3fa8eda8663394c3f88e5686535cdc96741d1843e0bcc6b241a991fa048e7f384f30af6023c067848081f706a490792a50baa4ac4198927f024616ac8ae83d301f60fac09181a9241e16ac8ae80fb066249fc95283d30b0a17549588421252649bc19481fd002607346fa885f2f124a1a091c1a9241e4a942ea92b1066249fc09192af03a249743b081b70e7e32ec1bc8421084a190431e9293255630a465f808b09f23eec54d828f21210de695281d124ba06a490781b7066249fc1e885d507d64ac20e8c33124fe4a941e881a9241e175495881231f3e07448ae803f152e0ca40d6922300ae28f403e8661246a18640d4920f035a488c08080570baa4ac493781fd066249fc95283d10b0a16541f38a49250e0de41c5917b13f6233c13a8fe5134617a448e95d514ba4a721bcc5d525620cc493f8f9f0842109494992ab154e089c31743298baa4ac40d4920f24de07f4952833124fe60c4b89842111fa2c344ff929306525bcc91a80d313460ad432e41d18352483c95285d525620cc493f81b903a216a4943853f09e20de494e8421161a406c94941a983520cc4281810a8b0b0cc493f803d006e483c0d4915c81f706ac0da922301f64972205c045041a2a32101c04d0b2a0f540d98f4083d7080c0f543eb8b5260c2198c33107d65d94198c16d2dc245720f9c1bb1d6d07462c583cf0c6505b6957909d0e2e483c0238123151a2a846ed9293246a4ac40fc856310ae54ecc63412382da483c106816d241e1aac958840b246a18640f9927f0b2a048c8ae80370d16242402292af0c060f542ff416d8d564ac4205923503e649fc2ca816d0246457434581f9039a21643579525255e60340e8833088171aac958812322ba1a2c35792af0816483c19898df250e16a4521440b83e649fc091915d0d5e4abc1ea86ab25621654345820303d6488c3de8213156507ce0f98a01246907ce35592b10246457434586af255e4274907833103f2290c0e8d2871f8207cc89e416d83a2048c8ae81b90376483c106925d2b6e140a091c16d0816016494383ed0245102e205928702460fb420592871132048a247c03f3115102e1f3816d9b9a048c2f29286824706a4907927f007a16ac95785910d16048cc06895910c254dc0fa816c824716ac95781a9241e06b491180571fd606a4907927f0b564abc1e3840b2bea2334ac781ad2446015c345803d0b2200642c2820f03ea08cc95889fb2b36067c94980f300f6112c091440b8352483c2d592af035a488c02b8feb0352483c2d592af035a488c93f8585041e08cc9589683084215cc949844b29e908b60458019007e12d455341f38d1628240b6915d044248d40b3926f03ee07cc95781b914864a1ca1991651826268c165828e83e703eca78989e83a31abc957416d8b0a287207dc0fb0d5e102a07dc5cd2d02068400e82cb01a603ec95886a502da0744116923481f717340d082cb01a65a0400e926f0d5e074424780fb062a15ac0f99234881707441898f9f044208a491a8689045a034a0e8cf9f03a2)))) (q (q (ReplayFast.packedGroup 6 0x212c424884f07864f94aa3892f2b1e0e4c4be804f105a544c37780750ac2157cadb806d075a07d426883ab0c963d3c1ef44bb8f3212a439c86ef2c5e1942259c4ab146d0d2e1a58d90892f07ec18a808315c1124e061977c84af030c0ae88970022095c02782b92866510223fc209062640942b5956688e3053c38a8d58881b164c2cc944a87f718a477243bd95aa2b5c58684a729a90eae3cb859314650e96bac835c8747045427f991f29dd0e7e5f68bef17090dd6ba18a8e86bb5d0c020918086b30d742518359292d0d769d681fb29450d660fd93a6863347048d885f323310b5e77d866a842f188478b4003841a0114a848569220a000c7cc8a8f15be051cb9e83090829074e4848003055603ec1528275206a4a8c923926d255a49f485086bb0e720f44c9597472b6625d4002888f04b2548418992330057559c1048ac2800f06cc78c4003a13a242420582ab01f60b5c0e982a5000601348b58adf0d761e5c2c98275000e49cc91593a5062a085c015895b12ea4494c574007884248b4457849f2515000e1ac850f08160aac07d82d70f2e074c2c982a504ea001c1ae80032e9a0dd44ad89611ece48eca9d954b11a255bc8a6923f1316461c54b8213085e442c8c440039ec6489491680032455001e15282092ace049c685856b26424092001c3730d7605743cb85930c2e064c32484bb12b6257c2db85b92a9625ec37986ed09261cd42f185dd0bc2068c0018005000e1034c48835506322544be843758f2e164c30c974d12b6085ea9d888f042d0d76922928f24620c5453842178d76085a1acc2ab08160b5c0e9909d0c621eec07d8797215a083468542d785ae0d262059262862f082417ec62d16c6409216bc20d05ae454402282fd2b6e546c92f83d524d50bf616b82ab01f60a9491c86bb02ba074c30b837722a201142c995b72a36497c9358fa9084226c4301958311921a2c3c488550bbe325a16bcf6f152e167a14ad09d24bd074e56f81d284fb185c1ba41d383ea0aac07d8593054a09d4adb8b1311aa074c2b4827d02b607ec30c925f24723dbc1b986bb05ae45447d4899524d2374c4d488c910aa16f414a921685af3dbc166427d83ea3d8413e914b059b2a5caca427d855603ec15292250d760574914879703ea56dc91588d50ad22c4c0e9859304ea00dc13e8995042648bc16683730b26190431a956f1192233c42a897b22490b361ea8f610f7a484414ad73d00b62a9a13ec1f52b6e48ac01b8b1303a60f541b982ab01f60a9491286bb02ba164c13e81b30b7a08ec3459877299618e4b42427da42208e417e88dc83a749ac0fd9230832b46c40fd919082eb456c8d491f30be6473a0b7c2d115ed05b60b681fd1f1d05b6a9c92ca81ff1c5467540c786ba1cbc2a040c58f7e1be203fc4790aae28fc3dc406d8756134c1d7404d80da00c4063807f084205b493d80ff02de0134a5094950b2e0d240bb404d82da031c03f842102de01fc21080c702ea05b4036803f002e00c4009804d24f6473407f859702ee217c427861701b6217c41a88572a965e3c007800d018a030ca4693dd32660a9c27384f5282e103c0da827d085e0f0c22894950aa227c41de9478809b05b4063807f084201340b7c1fd2891013603f8421018e05b4036803124f603fc2cb817710be213c02693dd0186036a026c06d002e00fc365980329e205b403f842100da00c4063859702ea005c93d80ff02ee215c15c9507007e4734bc78359059a4db40d5804d03320654a3c82132ff62a9a036c07f084205b4063806d24f603fe14b944880db01fc21080c702da074c0b794a12f1e05d42cb861701fe00644ff93a901065124093927b0a8600e4036817727ba215c42f86cb2a76213c57080db06260304139802f010a299a0e9c1f913fe4ea207fc0c70b2e01fc210816d239a00d40bb885f109e05bca50861724f6512406f89ff2752020c03693dd292a5e3c24580db291a030423f8a1114ca0a9c07f958514a620ac031416f80fe10840b68175018e49ec14e816f239a074ca248c6105ad05be93d816f03a7128ca4a416fa4f605bc35c86bb291a4f7406a80192f1e049c14a8543289200bc0fe8797012e346a0b7c039225e51220b6c1751fe2031c2cb807f0c2e18c40b796e123e20c5cb4e83c307c252d4027861b223250f4a72856903a605b218bc1f515423c7a0e9cff123e2011c0d589ff26fa4f0402f879128da020c03680d282df031c0b781d3062e0a744c083498946318218bc0c703ea07e40fe8aa1273d074e2bf81d32dc245620e9c0c7250a011c03f804f03a6030401a815706ee27fc918926b01065dc416b41d38732031c0b7859700ce49ac16b82990f2e21744bd81d325325c24af3416fa542031c18b8ff129b2011c2cb815700fe0ddc01c829d1302215caa3816f2992545cb4e96e1073215ac1e183e123ce52ac0278349102e020c1fd93b51f2e21a49ba4349a3ce030406195e7090217dc9f9958526ea21a44f0416f818e01fc312849707fe05ba18bc1fd28c105be35c80c5053a00e40ab8377130205bc42b85b5120a205c238804b09620e94a5583e1077d05d603f842329a601fc21084232936011c06392a72d3a5b84a8b83c307c247b42d694b129ba0a74251861d299e01fc21180c700720d242cb829d1dde4fe40b391ed02ea0034026804f2e5a) (ReplayFast.packedGroup 6 0xc065ff8f0307f639aa16bc357129d0aae001817e84c306a425a855308922a9c885810484b319f42e84257810211620d4c25703525474bc74257808e5e3a0f5c5970bed06a6bc783ed2e4d065637281938e2a41720c8c58f26c905d630c860282db562c180976081c30ee490a407580ea07f40fb923280eb48340fd91f680db07d41f6839507c22cac38280191412011c15e9745013602141e1814d1fe201d403680e1166607ec96991f70e72128c14d8797157103867228705241a4ce499a931300661ce414d81f32eee317424989bd063a4c9497082d114c901d67f883ed0e0a2cac1f0839500ea00d4070946b28a622b4a3740e1806a2ccc0fc81b927365ddc9d04075803207d45048047057a3fc41f6839507c22cac3829745013602140a68e4523fa4be497a8033209207cc4ab89bd063a2d44b9e406d806a07f40fb852f27624efc39c82990b7628aa024c16d275500ae1eb881c8007242400140078f2e07ec0c94003a13a09d4001806d000e012435d807502ea1e5c01580e1092600cc88282ab03222b7c9d38359032506463cb85931ddd00ae03a800702ea1e5c02480031462000c0248075000e05d484e87970b2600ac43294948057427403a804906260c5401593a882eb42740038049000606440ba8049000e01d4036910500060c4c18a802b277e0f542f94191a20a0124003806d000609d4a4f8493292d03861ea82608187112c1204007800601b4070800700ea00cc02480c3055609d484e804508160834a439703275a125cb3a80da81c3001c88282ab213a528a003c075000601b401980490186441415582750706001ca6d992b07a6580407085592142211c4478259062a55a49e14007870601b41d282ab000e0f0c1e988b3295e05762d29194800f16540018049018609d478e81910556000c02485950706030c13a9601077a001c0d494be800f000c02482e7055601b403a800713622324a9d84972ad24ee2003c383006609d40ae84a1324a0ef4bc78195297e26c446488d32a7620dc24b93b903d6001c9bb4195870606a20aec59526dd01d6001804901860e9488282ab04ea01d4a37909d289a165448490e91ba6580203ad09d220a01d4a258049074a000c2f990e128c501d6484909d0b2601d430c819500921aec001806d0066030c0ae978f28920114205944306ee020c16b935f04ae214c2da973d0d110c5e045843b08a263fc20b42d786ee020cb4a42a5887653d20cac59300921aec001806d02ba09d41b984ab232620642f98847109e0f0c1ea885512fa16d4ba387330e3a518203ac59300921aec001806d0066030c13a82e7032a12ac2f9964312f20f241aa842100ea40748428ff321010656001806d006601240618275032a038c423888f1b220c4c84e802b2731065600184a3213a511203ac5930d7600cc061815d06e612ac8c98a31103217ccb2189790f261e2c42388d7109e0f5431b888f0ace25f46c887192e8e25343a485c1130a227445496ce80db000c02480c3074a441415282ab04ea01d47c982d700da470420691b10956065418b91b5084225e20cac3a500ea3e4c03691b10556470400182750092030c51782d700da0e948c7861900ea3e4c8d882ab2382000c01d827500921aec4ca91bb220a10341528421236a06548db91c1236212ac1b986bb1e5a057409383191032211c48288551fda16d425883a115f246ca0cac3a500da01d47c991b105ae0aac8e08003007609d402486bb132a46ec796812280db0b5c03a8f93000601241d282ab04ea2b7c0ca91d100da102c8f0406d8b2a030c210806c869716546f741959f2609d42c98797032a00ec2558eee832b1e5c0ca406d80da25e216bc0751f2601241d2910500060aac8f991cf05ae465c40c8847111e11fc6c842d7855644141d291f3000601d47c991cf009246fc18a81759b222254427881880eb44141d2807507860a94155909d02e901d684e82ab074a01d48e080490786000c2f991b084c300ec25582d680eb01d43cb83c300920e9400182750be6427456f8195a32206540c9c315069501d60018049074a0aac84e91d10b2a0f0c06182752c0201b625091ea8093242415282ab01a60e94882800304ea01249ff91a90b1a42749ef919327e9012684e82a5055601b402483a5000609d403a91a700664f7482a80d30f2e164c56f938b03f634b413081231efa4fc203ac2a5055601b402483a5000609d403a919b00763ca406987970b262b7c8c681fb1a5a10848cf81231efa468203ac2a50556034c03a81930e724f620c9c275054a000c15580d300da1e5c03a93d909462ae203ac06d054a0aac0698003095600cc13a83d50b261e5c95f873900ea0f541c688d3106e001c9a8407587aa0a9415580d3000612ac0198593071a09d40368797119a563c95f873903d64e1c0fd819308164fa2036c2a50556034c1d29105000609d49ea9199213a4f2c9e785932325012615282ab01a6441400187bb00924f5425793d1095242749e584251da1012613a82a5000644141d282ab01a60124036909d00ea0eac9ed84bb27b10eae2c683d5096501d6857919a80db441415587bb054a034c001806d27f61e5c84e8ed109564f6a036c2a50556034c88287bb000612a43cc8ed080934fe49ff91a727e600cc2c987990952464c9ee8651009216c4a8c83e1108e)) (q (ReplayFast.packedGroup 6 0xec41a7872701ea35446a980bf020a019c03d80cf01561202067cba1019e0274453850f30c1134e6aa8d53185e17a45d0815109a634d417c88c71a9a17de07a810689a7354cafd8d5709a614846a444d39aaa30bc2f48ba1322a18f46a4447d974211f46a580a51a8a35542698d511742054467e8c2e86af053c1ab44d389a6355423e8d45174230bc03985ed08a608dc88086ab1a92331c16a8d570c8e28748f744d388fa35546a187fb1742352c0528d450bea5bfc0398c2e88fb35546a285f709b6354422684d31a9a11f46a48d551a8a354c2f38ba1185e183c039804d1d5e5daa23ec0f5087610fc23e814c8bef17dc6a88ba11aaa1fe4b7b893f107e30bc5d08d450c1301cc05c45f78bee11346a945f78bee350c88a8d450d16183c6aa85e705aa355c38497bd29b117de5d08d451aaa243c2fac2fb185d0cfe2fa833f0686370a2facd1b06823352170c2e11b4517ce6df95771e0517be7358d870e1239b437180fa81f31c8c34395a3076254c407c83bd31ad178640283fa8bbf1abc3ab860e8bb30e94156407f94fe176403f45dd98f2255465b45d1a41a245499241a983522a5a0b7c1a902dd01fe0d4807e824706a409145cf83522a522e6c1a914f107a60d481e8845b06a411645c183523f8a048c1a9012116fe0d48a4e8b7b06a455e45b9835245d22dbc1a9191116c60d487d68b4706a43f2459f835243e2167c1a9059d16460d485ce85bf06a416f458783521dfa066c1a90199131e0d484c68ac306a48224557835240ca2a1c1a9171d15060d486568a7f06a4585452f83522a9a27ac1a91bad13c60d48e9889cf06a457d44e383523d2a25dc1a91f4112de0d48d98896706a456744af83522dba254c1a90b0d125e0d48b1c892706a457c447f83522bca22fc1a9158103260d480c8882f06a4354440d8352291a1f1c1a9147d0ef60d48a26877306a451043ad8352282a1d2c1a9140d0e860d4897686e706a4412435d835220821a4c1a92a590bb60d48752819f06a406742cb8352150a15ac1a90a810ac60d483e283b706a40ed414d83520532154c1a909861c8c0a1952c82c343140b0419da26e63aa0b1c1a902c6189a0bdcf890e4a0c1c120988f202640ec0854179835220aa0afc20902f205ec001815f04ba0672141c281050603ea14accd119ba33646098b911e9e334a099c5910265091e37d870308f108a60d48a8a815702ac01742238032300a046c267011a0c42101c1a91d321c220f5c2b500060ac20e9c0032ce106660cc83cd078a46c20ccd44107a646ca04ac09524be06641ca926a833306648fe81d322a200d42ed8d13012a497c2ea926d008e27fc91481f92a6e5a7442f8835033247f40e99151006a176c689809524be0f841d041d3812a5b8492f4199852a025604a915102b206641c185c7041a074c0bf4199812a45440ac80570baa49b48fe819903f204bc9144199812a45440ac8057025e066493591fd03d649841e382030ae6088c2ea926d0b2a00f41c588c922f609d42ba85690b7602548a8815906e648a430c95830c061e24345961d0dba03ec383805701023faa111c1a9012a45442ea926d00321094210926924c600fc04594f5096a2e3a101c1a9033249ac0f59261078e02548a88159007a015c2ea926d2d06016c10982212452068c931803f011612da0d1c59508423cf44c54199812a45440ac819180ae250a0acc159121202548a88159008249ac0c883c3078e0e920c8d21724d616f40c8809522a205641c1820d14a20d7439d8dd3249606c4836419182b217549368421069105660d49217012a45441b985d524da47f40d181eb24c201442e2820324d606b401f80ed084a10844ff926924c648a40fc81cd2e26215caa3961d02460eb422f926481db06b42e28051007a05642ca83732bea2cbc0c898311332232431a81f92a8e541c42a8983075a3ef40cc8beb05da091c07688892a5d080e90b81eb24c2068c8fe809522a2080c46495470b8a01441d684b107e21abc88882a924ce579c5079264840706a401e85d524da16541c58c91084a1084934926324ce048c74541eb812a123c8a841a383d6068c93041eb878a499a0d1c09522a20f0c2f24095812a47f410680670556042a04ac1eb24d60254ab788cb2a4a0f540b380671a26266413a85d524da088c0fc922903ea00dc1019217044221a411d868b034617d43c487330dc6094407d40958baa49b411181f9245207d40f5926b07aa1654210864124c62d4c04a8fd1242d088e0f5816700ce344c1de926683d706a40b380670706175493682cb24ce0f4c35789d303d608ec120922906da07e41de8b4b0b9a016c11490711ba60ee447c86cf04ea430a0f5c6af24ce0f4c165816700ce1754936823b0482088c110822506da485c5a5840d04ea07aa206c1a902ce0e0c00c82df081a374c4d18728881b06a42d087572c762094c828d1887f706a45ad43df8eca2c9a165c1f502ce019c93383d3077a06d45a582cb24950ef60d485d524da13c429f842508424994934812324c50b2e2e688b10b9a07d41c18dd3077223e41658fb704ea068400f9047046608a453a87592c050ee60b383831ba617ba1d5d7950c110b360d482cc874b617c93043a1a19649821accfad2dbd07be0d481ee84ef0a2c13b828d23f10d5e2f68d588633392c736863d1cd1) (q (ReplayFast.packedGroup 6 0x20340909893028a16f2046c2070046113c16a8f270b664d8cc7f801900da026404b84b5077614bc05895630406089c11889c900f200bc060806704460b9c1e18311326e0b940468b3d060209142f98abb1ff617bc6c3890b1c5a421a122c0fb1216528c986944d052e338a103c01900da026404b8023139201e40214203840a01b20b5c10500f60dd20a4c30d0645039e01183ed2e1101b6073817f040e56bc5428f8900462054224843120e6080c073844f05aa049c2df82cd069204140b5806d1346166c506814880db3c9c10f8c41052a01b447e8dbb175a36fc6d18f4f1b5d01b6550806c840f3cbc011414981e240240a483991bf1080e0738023089e0b540f2c0810e11039e011844f222a0902011c02301ce067601f812706b9066693883cb24f505b65fb82a104d209e4537924281cf008c07381410b6d039e01185530faa20448398feb143a015c55540cf8032110c02c82288047008c22e80ce81bb05b4a7640cf9022618a011d70901ba039c01181212d3a033c880816d82da0f44864416d82da0f341e591cc82db3ec4a3c402381ce037429582d502165a74067816d08a6008c0cc819d0e123cdc882845d000640942a597cc833b042cb548a890d42080a0ccc7570339008e0b684530d5e14ac0b580dd01ce5a7447e816d019e042c01182d508ba558c0cc991320ea0cfcbc28d0d000607f4572416d889a008c1b0847a81cf0374295816b05aa039c0b6880d0242042c18681052d0e03c427a81e5089a081cc298a8909e21a1cc744207aa3a0e44b879765002a15acbb389ce83cb05b4090810b061a0b54073852b02d6114c0f2969d11f9079654486a109e105b607380dd004614ac16a810b08ba0b9cbe681e5099a3ad474b8be702da3afa0f2ceb117c63aa4748816d829e146a073c02306c214ac28782d51d4e3a7c750876d01ce0794178845d02d9079675383612a8a28e4954903f1b2d039e0118be1029e0b5475381213126386c6f997172d52365a06ec52b02d6008c1b082d501ba042c08282e701e6039c18681211c3e240c933945d2d3a1254a2240e7820a042c17395c901ba14ac0b580230a1e0b54073800308ba05b4b4e88fd083a3cdc0ce84932e7a15dc4df929b1916323a0b6c3611d4e2f84750888d19ee053c3b6844d0d8e0d9a073c7092d3a23f40738ea71d3e2f84b8e8d9681bb008c1b0810b020a5a7406794ed0c9e1abc229823f03ca0902067c02306c2167c23d4023ad3a0b5429580cf01ba5c2408582e7020a03cc01180f102d615440b6830d024213d4a76875711fa081c6c3416dab92042c0b688fd1cd609142cf849309760c647348d1f2fcd0916a7682ed2f0a1abc18c416d883a067424994ec804738f471f8e491c82377c01183530e36244c704898502425f6472340dd85aa56bc4e8830f0a565c240b5881501ba58a422e969d02fe440447e843329da365a06ed5c9109a2054b149433092612ec2b488e5086626fc03740cf85aa033c40a9629109a5c24ad7830f13a2037408295c901e203bc24984410ad215d40a4839111ca34444d18db9043d0376295884d102a58a40b69009048a5a1c16a89d1061e0b9cb84816b22025a7447e80dc848b5a1cae4845d07120cb4c4d8aaf0fba111c346416dad0e572416a89d1061e0b9c295970902d6213440a96290ada44dc1c888fd01ba11748a1857081bb033406e89031fb21cb40b68a25043d05b68168289233905aeb4383a0819f5c240b582e702da14ac16a8e750242624c08281470742033444f80cf040e132c73b8bd31cde379c6388e110dd201cc19d8245135e122c8d042079cda398c7328e0f2cee37920f0c05901e204120b6c16b061a39d4b84852b0bca03d426084c50e4e0f620b5c10b0287041c0788fea81fb15840f540cf9b12132c6c340ab815604840678d45174202ac07e8c2f00e60c3c6a1814f061a34d41838d3d05ce34fc826824506c622fc46188a110825a941038d4d1a96130c391816d233263a443d880b0cf6050c2e740fd81563e2411c973b1a8605ac6ab87f51742053c61780cf1a8a02ac0f087251a7a0bbc1b5823f118621041038d4b089a354407e8d4883c302ac7ef823e82d7350c05580bf100608e41a895d3327605acae687610e4a1c8437e86ff003634d469e826b0d7e34fc0f0835a86a315e411c40cf815654445d0844f1aa205440678d570fe6112c6a48d4b0a4223c207ecba102a21fcc290854d128a2314055880b046e350c07e87630e4a30bc43a8d3c819f113c6a880ab101618145d080bf089635246a580a5019e350c400835f198e083c1a889fd18ae2574289906b1a9d0d7e0558ba12d460cd40908d3e819f1834055cba108fa02ac067815106bd033e0678d43015611f46aa8ba1089e35443fc844b0d5635246a58a81107e24fc2a6850f0a2614846a789f31aad11d6a7283f2819f02ac23e80cf06bf113c6a840cf819e02ac23e8d551a9227bc4ae89551aae144c26888051a9e353423a96170cb241aa067c2e70156033c1bd8d42815702ac11f40cf8bea3552055cd531aaa11f40558d490892352cad7867117420b9c18183091a7a34d461787150bd23d3cb888d4f0a52355a055cd5308fa35545d08d5102a230bc2f484d305ce231c6a680cf1a965a2c3f180aa819f17a41af40ab8606585c0d080f5015602bc03c8fa48157) (ReplayFast.packedGroup 6 0x41ec3cb90b31eea128c1d081fb0772408a1d0c3a105aa346a1dcc04b032e0184860907b0f2e3dd40448adf1ed23ee40fe8ff7074242ac2a88206874314dc29a8d210a5a349a1b3cf1b1f363dfc14a84210811018602583a100c23d1401b8f8b07720d9cb298a3b2206232427995472ac60a5421d90d486cf0f241ea90d506ce447220ec03700763c6a1b3c43b1bea13ec06440618096127c1d0819706ce3d44030842106be0b9401e83ef9e9a242479040618096166424f82b307420d9c79c8f3f08760a942b9806102090d9e24f8366856714ec29c8535078a137c48c891d2a8e233c15943a1809600fc1d083c3045a0ee424f83d1078a107487a83ef219910760cb841d1f363e547bc835f07d200f47ac441d807e065c01d835f2272101e1f790e28773065c02591231f1643bc01d84ab06bd08b61168023087e11421d0c04b07420ee42558f8a8773065c1d0912300963e2c01d965306be440c1d9c12321dd0e861d0804b093e065c7cd83b31efe0a24ab694468767012c24f8019007e022c4d681231ef23e1424183510d020fc47ca43a18096127c29c85351dd228ea1cfc4ab06cf14e429a958d07a63ba21afc2892ada5e621aec53331850d4e29d85392f350d4629c853507961ce453d8fa2867f14ec29c8535079a013c89083a88677012c24f85390a6a0f14774866a85e314ec29c833b11b60cfc17890dc867f14e429a87391f461374c5e90d0867714e429a952b123a630426e873922190cc629c853509bd0cb61f083e521750c6629a830108923b2a180c53b1d8109ae24f826a85e30ea40278f4c85db408cc6790a485cb14e429a873907a2137476190168583127cc6e42b39e2a0ea2135c5390a6a09aa157c3c70cd609e62b28fa284d70f4437a866a832f083c355819704d318c433281b18f9a14dc098813b0f8a14d416a850b1e1a56fc60341978d563d7433287b7048105f61e38fa282bb1aac157404b809617548a2404b809643f4134840b1fc1012e0ae804b218e1654210828911d22334c5b80fa8097012c134912d1fc1057602582691fc20f0c0ae913f078609a47f081971ea60f540be41978786012c13489d51fc1012e1348fe121ce012c1e18197227e0f1c0be419784d224247f0417d9f26431a025c26b1ea6012cb928278809709ac7a982691fc20acc80a8041227e012c0d8907700060834a85404b84d23f841358f5302fa551c4a982b3202a171489f858b0096237c41481970be2084c345820d04750ace1358f5300ae0aca025c26b1ea6012c159c04304f309e4863417d808214ec29c83a91f46012c0be913e84f309ac7a9853b0a7203ec13c88c92a8e0ea47d1804b128644fa13cc03b0b2a0e2c1c68421084a125487e91330246445a135c2691fc214ec29c804f07522364474826b0512102c87e426b84d23f840229543218d09a613c90c704d609a41e9912684d309e4863826910ae552c14490fd10be2344afa8c91084a44cc09188fc852b14ec29c804f07920ea2144c421317109a613c90c704d242645ba80fa84f309ac01a8597072a44fc0dc827910ae09a4a744279872a44fc29d95470fd215fc873426b9ea609acb7090c684d709a413590fd04f210948998123213203ec88b8b75092a215c48298b284f309ac87e808b135a439c01f8a8d04d2081484c903704f2186401e85970a7614e41c5917b2b06232419d953b2a8e2b8400583a884f30f14893426b807e14ec29b85390c2e108420388e72a96547c46495f50786622c7f590e70096015c1d785c5202909a60fe909884c308f46794245824e0b2c2e04207838e62541dc41af835e0b9c1bd826f0471079603d8a82835f08ec09ec01905ce2a4a08ec67509c5039e5028573140a2b1429f408f841a1a842ec408d9c5a361c6ba83371b8501b652483e70cc21c8c160404dacde041200ec013003a422a011c023041a01b2011c06d0046023422e9115077663fc03d822305ce039c1f8806d012e008c22e807b003212d4297809d00ce113c0a4899d05aa01347fd89bb139a3c4a026c023089e0b542878067009a394c08e8e871d1239ec6f68e690dc21fbc3b683f70e2a02e441e88391076262449188f30e8a10a4275404d889e02e441e88391082262447d896f0892023c0d78693009a0cc409e41af835e0794347813d22a618f473f41e58ce25ba434a9870835f31b42f48e5e827b31ac6f08e55189a613208ec13d1cb9039e036820500da0234011845d00f6088c1738097003201e401784b5077614bc287806731fe44542278149133a047411f80b101ce0c045f48bf917fa2ef45e281af17e1039e04698ff004601b404b801908ba01ec25a83bb0a5e445422782d51e4e08fc05895630456089c1098079005e047406082230292267413a81f50786079425883b301ce2bd48389363040e2dfc13083e7048909869b18203243245ec15d88572a76098490d81ad251d0986210898b2465091635b8245241a482c9018421073d0916250803b262e4cb40d192cc840f02541018ddd25ed080e01c82b283cb01e4021855103ca2cfc24b8f370f0d07960218551167e076c24b841d0e6105160a794a6811b00640368099012e008c227808d04c2205411f408d85aa008c22781e500da025c04c801913920fc400c806d0132025c25a8023077614bc11589c900f200bc09398ff011a))))) (q (q (q (ReplayFast.packedGroup 6 0x44747ca8f4d041244aa027c035010e013c7ca4087809e00347c2804f000e021cac48f58810f001c364800f02fa551c4a988c911be21842dd858f010e0f14027803d192212640aa80d5035256540fa817704ea3e44064821500023e6a0aac73f036e5c1206ac04f1ed5021e7c5804f801e00d4006804b220644741e3817d01aa236425388e9040e0004c67912302aa40ba025c00f0a7614e429a83c50942137c0cb82b2801f00d40c8800d215642ec85983cb1f46237c46c886111d2003c02581231eea4294c679023009e3cccaca815515be07d483d8fb926c6251a027c191216600d485d83cb1f463dd446f8837000e013c01581b92b123ee2025c191216e06447ba8191216600d485d83cb1f46236c48e85390a6a127426f4035800e058c3648087006a1a9400c8669009615cc2e48d1f04f21ea40ed404b8cd21684303804b08f100d604380352246064486083c50a7214d41348f512076403c1a988db123a3e6c25084de84d3064401a90c104d2448a043c03503220fc404391231ea24304134cf9b0363128419f4087806a1a94043820f03625dba0b1c035001a444c3528269010f09f400340358bb606440068035010e42ac88183c507e2000417290eb084a08b48834087806a001c1f88087222241fa043c163010a021c1a44163803200fc00385a1073656543a5879d0af21c8c79b40c99efe048c7c840358582001c2d08191001a00d414a90ab1e661b2406488d911d20bc485b8123214a633c81181631ffa1c2c35785b085e3064485982091ee90a5601a82c1001a000414a8f45066212642128318852b0b0400085950c62003414a95471192264c21282f0806b0b0431885db001a0b9401a8421084a165419882952a8e232417843319e863d240918f3e85e30bc488195ed1f090bc614a95471192081caf68f9105db0b040918366840f0ecc88d40358582001c2d081910a7214d48598f330192236c48e803509ca1cccb05403583220b0479986af003206447fa80c911be2184003800d21561b242d0845908a619fc4848fb90b2e00d40fa86c7100e081a01ac035035653a2172c7cd0a7604c409d87c50a6a3a4c746844d1d2a2f7cadd86968583064416090b3079a3cca160c3c9078a3d12000c53b0a72165421082890812552c1d488c9000109a688986ab03623c9a10bc0070b4e083c355821704d10abe0fe8b7483233fc4003400d800e3fc40068191216500360c8800d09160aba006c1910a7214d400689072a3e246c1a982e51fea0b0426f42e5801a241ca8f80070b5a0e541c8974b0786074a160c3c3079a40ec799400d832214ec29b8539316611bc236800d0abe0ebc46d891d06620f2c7ba83951f290abe0038ff11ee9064629d85370a72064424383c5058211bc2368005055d0b0629d8539120e54aca8f88cf074e0ea42aa8f148323064424a8f8a83230644c598f8a8323241ca8f829506a605f47a2900303224472157c00d0ab218ec1d4429d87a23a3a14dc4a109323e4213ec20f228109e62d387ad0d4e197a135c6af000e168480f4209893a0cfa0e9cfa301923d320cbc55531ee24620c1c5cb07ca400400340e38b1e0f44774838c81ab0f1c13c8f9c8097187c1584007800e065c025853b008e0e5407196e12a3a4274a8b83c307c21624c6a98d931ce060c06a873909463e6c7c28f591ef2048c0ab803503725e7c2dd804f1efe1b7c13e40e3800e0e54023804b2dc2547484e83e10306074c0718f4d06a23ce20e9cf9506a23de2071c33f21ba3efc07198db3185060e29d8f8b223a3d147e6835d21a9038e29c85350e72138206ac45b09120f5c17840c98a7614e427b40078096001c06480d5030642da06ac0c9000e0b0402540c9800e074c06a8037009603241cf81970096038c88d40c9832e012c7c880c91f35074e0038197009614dc29a90c1216e1e540e9892d0a4d074e02581972182001c85b87950a6e14d4293893312fa012caa381972182001c85b8209214a1e5406a853b0a6e14d47ba81d3213e10ec7718ee1097a3b9a0e9c53b0a72013c3f483a9075e42ec1e185b50abe544c375829d0e661c747dc40d5800e065c02585370a6a035486090b71e661e540e98209214a022cb6189ad03ea427c2938f75125a24d4aa3886106a626047fa8fb9077662b2104c4233161074e06a8007216e012c0c1c49b21650356003804b0582001c06a8f491f22065c0039131009614dc01d835f21e2022cb6189ad03ea4364157912b07e240ec803835311be236c42888612a5620644c0847320a63f4c88385a515be074c52940d5832e012c06a803b01923d4401f81832272448c19d84068307012c01d80c9032e09ac89140d581aa3e2a071c0c9224503560cb8f9b0096166421280d501920b944968931007a552c4678289070e0f147ca8f1b01c63f14bc38fbe81c70fa47bc40c98b32032206ac4250a490326212838f0a4901868528617081d003e045808905d9001e03090b30096065c86085930a6e3dd483d84a30f2e0a6c00390ab06fe11ca003c061009641ec7ba819721820a6c85984a30742003c81180072082026404b8019024e048c06a90a5005e633c02f80c911ce3fd484f951f06a5003e14d87970a7614dc1048fb90072060c7fb885710be2174855954b109e25ec51480e329c6429400788b68743012c0cb80612182) (ReplayFast.packedGroup 6 0x15047b8401b801a1bdc37e83db042602fc2e1400d801a006c02b8feb01021814007401b8036042a006c01b001a042a025c0190d690036006801b05aa012c2bc800f04ad012e01f9595038e0214256400d80360032024cb2b0e0a0124552807502b1006e3ab874f100641ac00c80c90132025c0078205096a12dcc7481dd0d0a006c3d580ad009503263ab800f1f59021e53f95f130c25aacaf981790b9a00fc32d805705c501fe3218b268003000416b40778002553a027c2b107f5012ec30822880770bdc01d817b16d6305c1748c148077304c66682f705de05ec6644035a9e203cc01f8374806703cc114402b937e2dc45958c12801f1bf400c86f70b06003c3a78765101600ac593845f0ef214fcc23830f060e5c0411c8fe907761142015c6fd00321bdc2c1800f08be611c355880b04660c1c22e803f31165c7c03f400fab9a1bf437b880b0032160c0ed87210d56003458a826f2d86042a006c205039d002e08d850c800f025c015845c800b0b7c4d14001806a060c002800121aa003401d800f000a002c003906f1f9a440c0728f8a800f003c0028fcd000e1b2401d800b006e0034033800f000a2c8c019911d22360f5410380872246169c7d5882f04ea1ccc20096c510ae16d4aa58623319e40ba019c00d000a41bc005803b000a44741ea804b00662662025c005083e10948778ad122450036005803b001e001488e8fcd0096440c0068f8a809700147c583d5000a001c02584a72236081c0439123220a3eaa025c0051352296c4648275050a541c827881b14ba0ae42ad9002807700147a2848f006b001400090d480670a2c846400b800a001c85985ad0015003eac48006801b1254c5a89a88017001400090d5001e42ca002c00d00ee001400584a1007614e429a803507a6137c48e88cf071a165401991392bf23f5a019c00b000a00ec250803507a614e429a84df123a233c1c68595001a00cc4848fdb07ca057201ac00d00ee00d41f7400d80ee00d401980050016128400385390a6a16740068f4d07ca16840278f2b0d5e29040258f230e66082cc6d84e0809f013c006c005001612841e9800c809f01dc01a8033000e3d341f285de806b013c01a800700ee56247eb4077800a002c250803b0a7214d4071402b80320f9c01f802a809f00cc0278061811626b2027c0350066001400584a100760f9c00683d121ea0d7c0ae9138806b17e4019c001006a013c0198f3900160f4486e894301e2041a01ac04f0786000400583d1006a4372027c001000a002c250804f1f7e324446988610baa420415790e2809f00040198f39000a002c25080070a7214d4887908120ce0a3426f892110a2037a019c001000a002c25085390a6a0f4c00684df1f7e247446789a912124372005c001000e002c7f8909e805712d401180cf08a1002e027800b091e3cca005c061009e00140038033005642ec2e580771f7203243ab9063052206d40ae90c1307209ac00540c9800e1abc0254077809e00ac48490ba80570184027800707ae01dc7dc85af019200ac18b90a480ef013c00283d7037204c4005c007009e0014c5f90ab0d9200cc030853b0a6e14e429a885710be552c41a891f070201dc26f84e51fea002c24e87330bae42dc852882f081e185c8604061809e0014003853b0a6e0f0c1f3832d1e6600cc088856b0b4e16bc8608fb9037204c442b885f2a9620d403b82a500160182098cf3b052e41ea088c04f078600141f38f33317e42ac19680c90056429421d956309e642dc24e98ff31c103560fc85628193001c00298bf21561b2429c853511de23ac430891d01a900ae0158217218100aec6790230192001c00298bf21561b2429d85370a7214d430b840f001600ac4198393123a216406ac4e50e661cfc385906304ea000c79d8fb8819306e4ab38fb8809f013c00340058002001c0028f751ef2013e2d6800f87c20e42002c005001e3c6c1e9804f01aa04447cd81310a1e021c0644131809e03540888f9b08920a6c7c88425060104461078fb281ab013c06a85d51f350356002853b0a6a0354c7084990192108476240d580023de429c853508760ec47bf84211da5013e0078f1b07a65c240274087936255b4144404f80023de43e6853b026204ec3e285390a6a3aac74e8be3087611347bf8ead1d22086c2108cf9041e3e6a01ac5df000d003e000848f1ef1001629b85390a6a3e14243800f009e3e541e8803509be00145828918809f00047bc83e70b960fa4bc3877d1eb23dfc261803d06be584c7cd400f9f0a121c0008f790a7214d420e8f1b009e0f4c7ca800f07ca044426e404f883a3e141e88034809716842e590a8801b14e429a800c806b14e429a848709be003e29b85391232247448288cf08da15641c6400d9dd23242000c00d0002440c0258f848003001c3648035009e06441cd80dd001e021c28780d5042a055402582070002448a0aac00701aa1b240438215006a013c0078f950b1e0bb206ac04f001e00d406a81550b1e3e540d88f4c82ab0354043804f001e107401a8191073603740e9954711920e342508f1b1f2a0bb40f991051ed5035613a8035009e06441cd80dd03a6237c43088371e8a44747c58a591e7641bc0018fcc810f013c007841d006a06441cd80dd03a6551c46480870b1e0e3414d8f8b094e446a043c04f006a)) (q (ReplayFast.packedGroup 6 0xfc1f8816d151a494411d8a3d0426489c0fc81a281c3048c2ea810b1212171c0b640d5878607d4212820d040a47ec9259227007a13ba010c177249a495c2ea925b084a048c1e1868b004207d4106820523f6489c01e8174804305dc92685d524b6048c357925908960084928840b2d86194c8fd914f01aa489a010c5d524b6185c0ae8123141200ac9278177249a495c2ea925b084a1abc92c85bb0d1616541e1817d1faa00848fd80e103f204bc913415d82ee493492b849924a9048e0ae818281cb496401f988b2076493c1e38122804305dc9269257084a16540bf8f8104ea03ec252879501ca00842f585e92c6503964b0895f11a225ec07283868307060c92c890923f649540bb924d03220f4c1e2914f0bca493a0c8c6af0c1e495c92692550932496c2128a631192551c0c885a101f618543d990d283231abc3078a410c1648542e5924f1f2e10bc22b4183a4ae05dc926925b084a495424c829c82fb16541c388cd2b1e176c32684032a66157492892271faa102c5a980e082ef5a741f6810a827304e492a416d87ce493c1f6924d0786496c01f816d0247496c90a925923f60384076812313fe26f4b89416da4b20fb4926858f24aa0f0c20588e5050e49442d78275084203ec3158739070e233c4bd86ef0f2e492a06ac3d5006e05b4b4d80d482db16541c58123071904e636b828f056e05b2091c1230dae04e40bb909d23f607f4925412382fa4934210842524a2495c0918bf682fb3fc407d41398dae05dc84e91fb072a5b842bf925524b2453c9278739027105de92691c7094a1084091925082db1b5c92c87612e81059600687ba82c71a6c1a3401b94fe006c24241598f561ebc0ed41099cfa153c71840f1900a1de4b0c906b0036076a06ec0a303165bd47b988a480b7016c1a187c92cd1016e31f90a6805303d418798f102122c0200fc7c104061cb2007cf092f65002e07886ab1016006400f800b0d5e1a84102820d046e00a4173800f00b6044468e875b19da632c1ad840d0e3e023c226887b088e5a742d98b09082203744d1833281bb03741b891110656652c68885ab12ba361a088c00f0d561abc049c8f52021016e225800b0d5e08cc0788019012e026402d84192ac215ac2dc847480b7002c02d83ed08b9016e007800b041a081435586af101616cc596875a801f00a400586af046603c400c805b0896025c04c8ff1001e0fca02dc02900161a84078880b011e016c7f5845c80b72b6422f874f015e111c25984f9012604a2016c44f089a023a014c26f0015003e8858079020208a2005c6af0222008c00f817f038e282407886ab1016002c7f5845102162b6404d804701ba00b4007837332321d3c22f815900b6635cc4097ab09fa00a20accfeb02165cf4082405b838e41fc5048feb021605fc0ac929b1d36016cc4983f880b726fc02d8b5f138905667478cf719023a9c323918a805b202c68e875b19da632c53a847f0e3e344464090051b2d002e4058a0901e2002c08583f308ea02a40238aa10ad2347404d81a5010a0c3c20a400b8d56202c0888023003e05fc0e38a09008600fc16696c326c65c0c3b095cd0b460c6c0bd8121001e298483f800b14ea22d40ac8bf7005a1234904816d30b62ab20acc1af16620b82088c02301e21a74bb395d30c660b34054c3f30b5a11d200fc6af061a007c1858a0901e2202c11c87610b46006433b810b0152565200fc30d0d5e007c0238ac8803f0c3408586af0d560834c9c801f0d420c34047988f0e4257343558019156a078c0f2408f8046114200fc20d040a1a84357830d01e21aac405844b2d3a007cc9c810b124a44445749013011d016e08889be803f1abc3588233003e1d745548725169d007e01186a10d6203c43578233001e114402d801f02ab1c940aa401f840a1ac40d0819f03be15cc00f8f35011d05563578fde80b70cbc544805b0342548c22387252fc6007c02f8a05077a142209dc7f9065100ae01583e708b900ae09d82ab0d621a841f0844f08960f941f3802b2e12282456e83c10ae6174c0248105028e08bc40f9024809357c4082402b87c204ec1f2844f08960f9c078913d1412175411c9709078215cc6d88049078215d4426830920121324015413b87ce042a098c3a503d503de133905680934d8c02440f18d5e03c41f3844b03c203dcc93857d001e6464b8483c080930c740244111a07206e40d69183090e45fa078c1e101ee202c078875b001e64641df85e52e1103de357880b03c203dc078830d1fbd03de1f396a881e31f6c391859081cb17b437740e380a6111a06fcd4705862f92067cb371db2133c26d8ed48193228c3a440bf887e442a056c5e10e11021e7bb823a81031b2c0408703010e09b413880f7022a007c0128a6702521ebc3d59541020e0b3c115823f0cf602ca043c1192b9e0204381856b07d6299c6e04081810e1b2c0b280810b06201400687ab2a9a1c2c0ed80ad05b2097c29781790216014c01f802e815b049c402810b007e06744ff8cc303d208cc04b844b2215020600680812a9a09ba043c00d0d961c2c36582a7010d0206006954d1ee101d63d487ad0036076c20b820f0b4e1a0a027c3b7076a114200dc01b041e1aac76f401b8d8a169c385800d8dfa00343d480190036195436084168037200c37f800d0f52006c027801908be) (q (ReplayFast.packedGroup 6 0x1fec9a28bfb168e2d246ff8e290bda273403583352cb604d409b809f117e0b1c4368095049a070401c90b0817f0f0c01197090809020e1e18023168900be7c685ed169900061378309050e08c40d2809704de117408083bb048a0c0cb8f8099003201e401780c1024e053403383090786083c11b8f8903ea008c1f683f107ce02fc222936301ca020c08f80ed101206bc10284bf16be2dc407d8007226a0004b8940fb9de206b407d84a11406025207dc90b19be108490d40eda6c60304076890b012a0a644e880fa81db0c24076411f810603940d2845d07ce0fc41f6809704de04041dd824506065c7c093814d013a026400c8079005e019c184820f046e3e24011836d040a047c003913502ce0004076c0ed13a212fc4d14001829a111411b81a32b9e06bc2ab95a316e21c4426b8cb518622e246578c6301721dcc420800082cf44d42878b8701d6327a08fd219052e58d2076c9d11fc9020e072845d034a0fb410783f126c609bc08083bb012e049c0a68245088a02fc1f3842f06065c7c04c801900f200bc0608309078607d41b682050106047c40d80ed0542242c901411f93462dc44e88789154606c2076c81b081a0a842e88313121610844d391f681074b2c97f8ca726164e9498092bb081a020c7cb83132a920752072c45d034a0fb410783f126c6025c13781010776049c0a680bf06065c7c04c801900f200bc060850f06120f0c11b8f8906c207d40118f5b06da081407287892b9e155c08f816725964bcc96c80ed2601059e10281b12c0212849b0953f259a4c5c0b392dc836348348fb809523f2480c0b3c3150695047e101809524320d3412a82ba81cb143c01183091eb6087c181971f03624d8c06083030612008c4e88531023e277c0728a2d1dfa4d840db879702ce4cb20dbc0fb04064cba0d8cd6b177234ec4428dd8835f20240d182052b9e16f20d2c2370321068e404906a834308cc22c419b9b1e0cdc6bd419782a605445ed419180461162042d43f15b6010a022c045013602144ff828700060dec2e38414830720045f9417d900a0f7a0b7c15119f904be1f8812e82db04fc0b74081802a05b2020c003008101d603a808082eb000c143411380322db2078caab048100de31e85231a2a59a2003c007004632da003c1131976064401b8c79000e30a40788cbf068605f2089c037000e455a01bc113197e32540038c29030632ec3208a19171a64440a8819719665984acf95c5322a1f24337866d127224ec49f892311e620fc216842b259e0f54aec858f006e0ffc09a80a112a611ac2764113800e30a40898345043e0c2464a85210fe62e344e995028227325429081831976001c61496671719001e0038cbf022632ec0ba8231171a30d40a88673104e32520bac007197e31e40ba821f068205f6b4f851f194505d6089823f18f232ec0038cbf192a148431e89db13ae64fc64c811903b2515c0ba989b1fd1044e5c68151000e32fc64a817f127e20fc11b8c790322286c1198c350b0a24da003c17d000e64446594007884e319c08987730a8a08cc1188c7902a644d464a819732362edc64c83f5000e54c20bec54502fa30d40cd823f0d5664440b98c951966319c2488c9908964d120cdcc35171a054411b8cbb3222325465995ab13d505f65c6819b186a028c511988d039605f465d419b8a8a08c409e85dc81e30dbc5c680f1196631e4400810b00ce540c2888ca281e30dbc11c82410cfa03c20cbc51d194506461738c95030631e42c08ca283072e3464a8151046e08d46148c3501465adc41c883f2abe24fc0bf8cbf322232cc289854d0f8608740e181c52b9e319a0bfc7f32e4105f611b8c7882eb046412e94e080d701ac05096fe82e72d5c040861082db00940448a6080ff28740854061848201fc4048075090a15bcaf8986100c208ba03fc241101229fcc1b986100fe08ba0b3ca4d25450106020810a82bb17ec3004133958e64ac93e84a3294504be011902682473384b9440e3812a6084148827b25ad016602c80e281db0c540cd406187c658c40489149044a2c840a64051841e0902021c9d3235a014402b80430baa50c4030941302e6274c8d6826f00a20724974803d00ae08ec1098221272a199c01f8feb151a0f0c0d1942080c31aac4e991ad007e01444e991ad00ae09bc0b981c90d5e50c4345941325d200f4c458b67025e2a34333939328421084301405184de274c8d6935902ba4ba42ea94310b2e059ca1789d901da048ca098051039a1a2c42d88592b1e549420194cb284201845b340ed82ba17547a3405182ba4ba44e991ad04de059c4ec942f0baa50c49ac823b042605b41e183ed07ce504ca0e803d075601440768641026505b64e981432359059e357835882bb05cc472413980560fca091c17329c9039623b8412800b09d4002828e81c3329465c8523193d035689e917080bf022420a40218042493402f909d23f5017e02f8021249a059c7f8813901f5017e01083952499008601085d524b500860858021007e017c92c83f1045a40ec35789ff2202114c7c490132061017e01f805f0842494411196c280bf006401f802113fe492c91381fb01aa017c2e38feb23f60f0c8bd827504fe48dc4d0817903c903562ed863102da17f40724021a4ae05dc92681230786175492d802101aa03848fd803d0216) (ReplayFast.packedGroup 6 0xb9c62586e920b103b60758c7701ca32c45c58023196a05446508241047e15e42138c6501da001c401800d192616047ff82e72f4232a2076c0eb0482025c6508023196a0394658851109ae3ed41738a8681d732840118cb501ca32c42888b8b02a23e24003953d09ae24f44c480eb197a0dbcafd82e70606312c0ca8c5a81d732840118cb501ca32c42888b8b02a23e24003953d1276258c00091350f121b8464b989881cb2e2c0118cb502a2328408d9911197a147c3f98c9302fe24ec47980e518ee3e240008007006a135c83294f70b5202741fa8c6506920492072cb8b004632d40a89911197a046c649817f128a231449f883f0fe6328428f80192d3227946198c2728ae025c04c8c65096a0cdc0a6892900820b9c033810281c3323417d8ece81b7135c75340c38ede40f201ac2411a0e2e640118d231a2e030c01a40c988b6572a061d5fb0c1a0dbc66e8d2905ce0c0c07f9018806b34ac01a8f891a5100d60a880c319ba0c2401a8ceb2e9e0bcc61340c389ae2b9c6758303006902fe0dd81b3059102d68678d1b0c7a3402059c44b01650256ac9810a80ff0bec2f486a306d61f2cc77407180e20b54287807f193e144c51a8c9c80ff01c416a850f0a3a145c51a8cae80e3008c070406d85fe057c1be406b804631d4036807100fe008c5eb806d00e2390c03980b9107a21b40358e830bda33cc173800f038205a46c6407180da030c03682410baa01c4036824100560114357802300d63a0c73385bf0692299cb068e0500860b3418883f3217a009a038ca09004639440228e5b19e6006408d8127057a558473c8047260e10d41fb81fd15e2530a036c0190132025c25a806d046601c422581050107006425a8079221608a2038c0231ca201ac7418bd71c8617b403980b9107a23848aa8e6680db008c00c8097013212d411f8fef1c861154058801b045101ae011806b00161162035c00b0046624c6f5806b1b1a31d4175801b024238545eb80190646090404b809908ba12d403380b9107a228403697f51ce101ae005814880c357c41dd8a091fd60412020c09d01d500f6455819a805f07b411d402780460bfc01383991fe207ac0e38cc3212d009e02383bb2a39007600e8027077634c44ce8023039e0adc1568c9b0a61009e00a899d2bf608e4120816b0b7e5c0c33e88050202573c2b082ac803b00544ce8003021658546988b17039e12b200ac3bb00f6042c184970908ba0104b5495c92d0e005400d899d0046011c2ea957d003a14c400c82390482105401397db03ce04940ae877729e9009e0f880bf1e6e07aa00ec2390482105433e8173100a07c40be84971801006e00c801c801f0bfc186830905ce008c035800f1f1a00bc00d8027172e2e6c4118b92804f2554692847119d1006e5ca8ce504c233d2007c06b05fe0c3418482e70046006cb55850f004e003c5c08bd717762f6c2f689c3131e2504274400f804e006cb55850f023201ac17f830d06120b9c011803d001e37ac38a8c7500e617b417380b9107a262458880c91d02119c0b9400f8ff25ecc09d800f127a0274039891713120d246289319079e2ada01ec0071d0601cc0cb8f090a91009e01182e7061a0bfc035801b02325aac287913b004e00f4003807307860e14001830922de46e40fe846723d100f60a796ab0a1e44ec08c802320c2230c420803d18b201cc1ab80b50e2602741a48e02807b053c83088bf131222843fd84b90dae07ac121952f026e0512013cc0b17122efc3fd85ed004e26144c8889d118a0afc1b58c0d025a5914990401b80d60bfc17380230106006c3fd803d00c222fc4c4895517122efc2f6802680c3218c1b28335179100f600d808300d60bfc18482e7029e418445d88a9117e26244aa8023007a1c5425c83570dae1d3419a8c9f2fb232e4c8881eb2fde32ba01ec14f20c2230c42089550c12316200dc08300d60bfc186800306120b9c01e801b18a201cc5dd401b80461c5406d8b8117ae2f0c4e585ed2e4601c43fc976d26322e7c096812b131e26144c38941113a22a44408547012a0b24a97850f031206ac127801b15622f743b78321031a1914100401b80c220140b1812900366184193841481b71c541e1802300e631d43fc96f73022054449e829313121d1436b8c6f2e9e31ecc88880502c6125c0f58c730b9a144404e9064817f17342bd9024812302e443881c0807b008c184803d18ea0bfc6f580830bda01ac38a8bd700060b9c0488b1126321d1c0648e810fda1b5c0b1849703d6071c13940919522263a01ec08300d60bfc18482e70ff2003c5c08bc31776272c2f687152e464c64bb68b9f131e26144c8812d128222e444e88732a5e0b2427497bb07ba02540e0824f0312063c287859d007a0e6c7bb8bd1073a2f4c07a809130c21052048c38300d60f0c1868275012207c47e198a5108e036cbd4408380d60c341848023000e020c5ed8073017e02e45ed40bf80463a0c5ed8197107e24fcb7b85490306644408485111cd5020e00382e7010601cc4aa8c0a81070b9c4aa80e5181501ae17f830d06120b9c04180bf00d6135426d8309061a39ac1868bff05ce03a643188c31082019c05c406b80ce0f0c1c2802300d6302c74180e59c6a053c19a900b06c501ae01184d900d6399a04ac24d01d254ba035c4d900ce0f0c1c282750046)))) (q (q (ReplayFast.packedGroup 6 0x380417992ee812328247f582cd003901ce0fa8a09219e3c14023807300463bfa039c30b1e061fbc0038bfd0a42540c0da81ab03720c24aa2935d313e50ea036c36117fa090409e80e908b9014603681110c1a0142036c1112bba0592023cc8d00523a3c0488be900e6011c17380951c9656bc765806d046a02ac8af883f127e20e4aaf8151014633f476787a702f63b1c6fb84cf03165bdc3e189a4812300a422c804705ce0254ad78e4a808f0254725806d1a0200a47478c8d17d201cc023801306120c3c6d18cdf02d20242023c029012a392c28a8c8d00523a3c5f48073012a392c03682352b5e02ac76580a302a233f476787a702f6011a04ac09500523a3c0568ecf2d7e008c76540ad812a01b41b08239048219f464680291d1e2fa4039880f00463b2c4aa87b1099e02741548ec6812b01b464680e105de05ec6fb406d8002392c0148be900463b2c0d08c8d00523a3c03980ab0a0e028c49b84cf0f620b7476382e7301637da023cec701ba37da014c06d1c96011c76780290616368a014c0471d9e01b4725800102f637dc64682eb04ea0254768806d1c96011c76780291d8e0c3c5f480231d9605446468d0102f6042c6fb80671ab6037405582351d9a3c9cc53409580da392c023860d1d9d011e39980231d9601b47258be9015a011c11a82311d9a337c05a80a73229011e056873300da392c64680d1102608dc0238d012c52368c76e8709012a0be4be040d1800208ea056c73300da392c056823706de08c41818b60815b01b472580ad0476011c1b740ad991a01b472595fb1b460be4404873317d2008c7658151046a096466f8455118e02c4763834907620d3ca9884ff095d01b65f4806d01c202b42278ecd19be42fc2248ec0815b01b407083611632029e28783ba80db01b41838725311e0c8a036cc8d01a20d845f48df700da200c0118ecb10c622fc46188a1128202b4053844b1d9a090411f95c7041e07b407c850f30ae07647638da32fea3882053cc8d01a2008c7658863118621040758be880db37dc64680d117d2053c76887f506d622fc46188a1120201b422784491d9a3b0485f843913c606cc1cd80a680db2fa40a78c8d01a23b443fa836b1186210476580e500ce01b422580eb95023b02072cbe9029e32340688ed10fea0dac461884101ca112c7fd8ecc81cb2fa4ad08ec0815b37dc0c480ac81a30b9c17a82ef1b4637dc392988f029102b6a1980a7adea1a44763406d97d2053c09081492e12624c7108da31d8e5c5c6fb401782825b02009c309008e005c03682370026542c11a86ab014e2cac1ba85db061e03d4080816d0e0a0c741eb8c82814f0c0c184804700de029c11b8235061e02b409f8aae815b36ac0f740a787f237048889686802f01bc0238303002e0fe407791110209005e00b8309046e004ca858047061e44045af4017808e0c24181830f05ce087c00b8c3d16fa30dc38a98110046312200bc30f0612087c036806f0dae011c11a830305ce005c5d38d5d1a661c54051818b014e1d0c4c289871322557c44e896310e6269410c82c5037a1f240e181f7038a07e41218d6f0f3e583c6d040a78612011c00b830f043e1fe40118d9a802f0c3c184821f00de1b5c0098047046a0c0c17380d1002e1d1c26c8bac802f0c0c1848ba3046a2e740c5830f043e1c54036806f046e004ca85881305ce26144c8955f113a21cc05396f5059206fc5d58baf026e019c33d8219015a070c26380170639034610f86d700e6034407281bf10de26343a1871501d5039610f80ed1a5e08f407240ed8146062c011816f1ac903aeb8587431ac61c44b84985f2d75034610f86d70ff20344072818b00463592072c0231a6d03463e18073037e21ac437955f131a26943a384d9015501b603786d7008e08d411b830906060c3c173806d043e304c6678b9119822d7466491670bda06fc38a886b10de557c4c689a50f861d0a036c06f00da034418482370026542c0238813061e2dc4350837313a25f3429480f52e120f64c2f84c081a308d4184830307f2370422697b480db01bc184830f0e120c3c1818309046e011c036806f0026542c0728a6d01a2051c19240d1861e08dc02380e514da0c0c184806d00de004ca858235102603ac0688b7081cb0c3c1818309046e011c036806f0026542cb84911107f22d145b8406f80460c2411b80132a16011c11a8303061e287450485bf13fe5c240cf8587134601b40a5806f16561a944df4013807e004a036c21f14d2304a00bc69b06120c3c00c89d1030212a2009d709004608dc02282350606004c0cf8017008e0c2418782e7080a5724b4390b90da62dc410f80e5137e01b43528b2a81cb31245be8469185901b653689bf16e2176c10f907d1722336cc088cce808f113c1e18235046e204c1848303061e0b9c03680450baa28240e39709033e011c072869f07f629d42738b0f1346087c3318a2d01562eb42348dbc81cb0b9c1878309046e113c03680450baa5c2411a83031412067c09c8047872a011c07289ff063a0612075c3ad042207ba072c4c9137e140a036c237020205aa003cca1004632d40728cb10a222e2c0a880eb18ee03b465e876d01f6001ca9e84d7086e25cc370893d18ca5b941a08989184e312c25c806d18b503ee0768cbd01d631dc0728cb1004632d465083230292) (ReplayFast.packedGroup 6 0x53bc00c856b0af609441cb8020802f002c0948117022a008c00b80610132011422e84510c66179402c8405074600aa00bc01f0026008c094811b06220184119802500d6060c50a8547127a262448b863308a20454022809900066184b55868b05ce1abc35880490dae00e400b839b30be013c06a8ab68073391c0c98dde804b004c188868b05ce008c4aa8039001e0264228801730be117200bc023001e18cc09481f5000609d42ea80170c2615acc528391004900e61bc80de804b0dc40128abf160e339c01c879b0169012617f80fc808f096411d404385fe010a00cc01900c9011600c9056806700640f24031803208a2015c019090500a63208046804b5ea40cc83c507a24a12010c06f00fa014c17381f500aa444418895851a221014014811d20bd007e0128127003e067400e82cd059606a411980b30b9d007e01288050066007c03a8099012e00642bc84b50a5e1aac83582d500422bbc06b805d01521142010d70930d5007e01280330132025c02580190af212d429786ab041a1c5c9b1823303ea0b5440297df00561144057899f08860304018911f033e268c00f802080571aac01297df100a112c0158a5f006100ce0858013047219f408581c70d5605cc402800b0066222c7f8808102f20b4403940338d5e002c11c867d021600940e388050d5641ac16a812702e604e422880b10a5e5c2453380e700e6098c0ac40318b66044a012c025005b007408540258d561eec0058a7f003201d4af89861005a026411b8025142e08a402b804c804b1aac3dd86af14fe02ac00c824700920eec012402d859a0122012c5e5207619e2010c02105ce00940bd837b01c5009601082370089008601986ab004208dc5e68e4300860c1c1bc80251c92201483582331c7639046a0851315d5009601082370066010c17f8d81060e391c0798bcd1c8600643c486e31c7a1c2457182832e3211440698675015e03da010c033228e2f340168e43008605ec17f8e471b02008471f8ff90dca38f2010c033228e33bc02182ff1b0205ec0108e090672391c1bc8bcd005a390c0458349023639043b98031004a3922018c033023639043b98117022a0434397804305fe360419c8c6902d22f340168acd1596201406386a1132e14040c4816100c616240188e3b0a26540c569854d176e01a404f893d12720ff443688a9037a0c7c2f1824b04925792045c23901621142010cd8119de1aac0b998690041017e009837a8067010c17380330d560c1c17f80231d72366c5f2814f20c2230c471808f0cf63a4c02f8ebb100a05cc70e8ea30a0a3aac39781db0ef23acc28b80c92fa1017e01183071d722f943c4809d1d45010e0798042806700cc02f88050d5605cc35081db0eea03cc08291112076279a02fc05f12ba143c01986ab14fd017e1b0804585ce0554071403381e600cc1738043803a040a019c0330a8a27bc4aa800b019e03cc08285e52b0900ce0058ebf06c2038c0118ebb01b62552016c1510046390a010ce491c8e2f340718020804b3bd4b2796b28043390c5718e3c803b008408c82cb1fd6008408c82cb003a006403d8b1703ca00cc01280890d621a8453a838880430dec0a18045001601e400c807b057a17dc0218021003a00b43558b1703ca041c53380cd2ec65c7c2b4967107da08cc7c1808b1662143c4de80e10db1011600c81e5162e025c02f4043801600746da89c0804300740108db500162702014cdbd19aa255411b8d86804309bc0bb8021005a00fc50e809b011217dc02180a3008a128401440a39a0a340c268800b1a110076062800b04de0dec016801d014626747e440a3805a002c1bd826f018a00740518b450085028e6928cf30ff62e5c033844b133a343c70289e2803b09bc062800b003a0dec5ca80a3133a29f2051c0c5001609bc016895512ba029c5a2401d818a002c137837b003a028c4ce8b54814700b4005826f018a2d140a880d906f6019c5a6895501861fe4bd98971060a43b449f8cf1107e3ddc05e80a31989030e5b28b4d12aa339411e80c2808b1aaca0c804525cd0316062801d84de007206cc26f003a40ea062c1f51439030e60c8c172d7e309204ec2ff30fe053c1739061117a258c45d955f117e262444d82b915fe2bf46438d9b06820274aed87a501861d9c3e480c50ed61da42c58e1d0bc6159c44980d902d206b467d89a53052351a06cc2a3053e036412d409d85fe366c1a087fb05ce039408d8a67013a0512072c0e51d46146475940e58dc62b8c82c8ea081c7314c4ce8a3881c3038c13b8021052e0a0496a40dd87c202a205bd069016d0346068812f021503463ab86af0c1e03441f8968681a31abc3ab8a0d1a720c242d096032fba03c205ac597106102563388094815b19c4aae967e815729fc15a40958fee1a5a039c131062101b60118eff00e601b4734407380e6000468b40918a42540a042c7f30a421c3a039c04703ea08ec10980730baa0b5477f880920d63be42898bfd05aa3bfc0a8836f05ce18341818f031c021fe42a69503127a24fc0339709122e228441f8ef31502134446396f510ce5a42039c00700e636fc5fe80471e0a433c1a29883110625040118eff02a205fa039c1f52bf61994867830b1e0607d403989091f02000c042407383ea02448678f0506163c0c003807325f60cf471589c70612)) (q (ReplayFast.packedGroup 6 0xbc012801c801b0d84012801d024200f2004c1f50072287c0048007002a07d43fc873300820544006893d127e22844c4883f017202ec0338137109a0114b84871505e602fc0258748801b1fe40a8854d0a1e0182004c0090c8207d4008801f1b2a00346d38027004a00541dd816b0a1e03d407995c7005236941328d7d1abd009e00486411751007e0048641175200540088025043e136c2f381f502a2007c173804c80234254004c0090a1e0044094811b13b9004600880270baa002428787bb01a2535a008c0090a1e004400a8025043e135c2ea8a7f175a28b4b458842804f009410f85e9001201c461f40118012143c00a85d5002200943dd86d7004e01245d386d7043e00543a084d71635009e012821f0bce136c349896912de26244a0874703960b9c1b780168023009c00a8bb9009e004410f85e709b63d7a008c1f51f1200e2004c0150022571c49f896b0012009c6d68025043e403461f4011804e00545dc8025043e00dc00a80270021002600a802700122ee4012821f006e0054013800900232ee4012821f2f4617a45be400d801a142a004c7fd02a2571ca3999152a0624f449c893b128a56a43e587c90ce219bc3368ad31152248c44088f3026a04dc04f80a1001210ac216837707aa163c029802b09da103c0b888ef11da01444228253021e0044361402b86ee00ac20781712a9623b4464884508ca0e32029c15702b607fa015c46b11920e3423184612bc900462c783d506ee014c43080511e7607fc0ad83150022015420788eb2a9625ec464802b1476032a02ac4ed08d625d4015405391de25fc207802b09d9014643f886103ae3cec0ff4027802a18fc029815100aa0164ae3966728e6645405b893b127e56a419e866f0cda163444088f312d60144013808529ee10b404f800906ee0f5402d81ff0fbe1b8452d405b82b6075c43e887911a2252436d838c80a3014461f40598f121cf202ac0150f12005c1a189db1845014e31f801517521484029801702a6016a029c0151752014c0fa80611f123c4409385bf0691014e31f97c9127e25144b588c506d2005c5be8051a01a287a01bc4d7175900be28f8002802b00dc01c80151a6e3e24029401580a2375401b8cdb002a0b9c0178bb32a4e1a644b28d792abe50b408c95a70fa235a2029c21f006e336c01780511baa18fc00a82e718920744806896501e622a4a1687d32af65a3c1138243029a043402986751af1014e19e96fc806f000401b4051802a010e173836e806f005400b80370086014201bc053002e2ecc0a7802f1b52375401b8dbc80a7005c00a802500a32d646244043804a04841954015850e00bc5d98c490066175402981f50072010c1b6830f0606087c6b287f70bd20d5438a80511b6619c405287eb015a01dc4b4896707ea1d9c4c489630e861b5c3da8dd50c7e1e3c3c687a3002a372a028c02f00660db405886871b520b7c3208033061e087c01783031aca2ecc806896912de210405c88f711421c5438686d71b52014400783c30baa5c241dd8dc50a1e5bd421681ab2169014e66d845d00a300cc0298c49001e019c0178bb300a20c3c021821f0bd201546d98eaf0129015603c807b020202c4018405380ce00bc5d98ffb002d01460178bb304620c3c1818d371426359200ac1a731f235e43b78a350a1e36a431e87f12b49003601c8051001a005440489b280a31754404801511ea14fa014c0290005013e02780231d75013e2a2800e809b0dbc01c4003800601b2003c003000d00f6001803c806b000c01a404b800632aa024c0031b39011e0018a0c808b000c6b3404180062ed2017c0031ba100760018dd8801b0b54001800d003a115421f843b08b203442e780a8801b09bc0064013800608fa006c0030482000c22a843f0876003400987af06de010416f82fd005d010600182a7010e0bf4b07401d800604fc22a843f0a5d00363d787ab0a7a0074009837302b2003403a9589055a0b4caf797090e6100e60018240803b00346d5801302b21ebc3d5853d00820b6c98a4013800610f45769824801f000c22c400b88aa000e005800f00060072007c00b003a112c00581a92b2a08cc01c400b8216002c009800e8017002c0858013009900ce085801d021600fcc45802308aa11640198097008e2b62021c23b00be08e2020d04b0a8663ec0a6402d8bd2007e85197a70f96106a00bc023002e36041dd80171b02006c6c68ba50082007c6c787fd005a0902020c50f002e360400d8d8d1eae17545d28d930fe65acc49d893f11e620fc0168ccd1502361422580b91b1e3dec0338d83085a02dc08583830dae0b9c09986d0805b143c022809908ba03bc01880670081005e00b802d1fdd0096028800d0baa0094049403980f6020a015c599153d009e3f98090804b17546b040218baa56b200cc2051ed900562ea81a2801f1174120800f002a371c22e801902720224013401980321abc23d401987e2000c120812f08b9005e1e1800f8322000e0058003002e067422e40038032003c01182e7002e143c00997f13096067409384510006175411c86af01620d2420290bd165500660098311002e03cc0ce8104802f04a408a8061008a005c02b845c802f04a4011806108a2045433d8045002e016422e40178252618400b802300860c1c00f80610132114408a81170876) (q (ReplayFast.packedGroup 4 0x5724b43800304ea268c00280190da5002e0808013007201ec03c82050016004c11380308007000c00780030612000c22e801500260814005c1ed0015005617f80572e3e089c01f81010061004622e8038801f0c2401c4007800e1172005c0230015001e0078009006600fc03c81010002008c01880070025003e1668032801b0c2400140098046003a003c0b10015000e0118007175a000c00980010011000e0088003001a0072001c017003a00540a8821f003e000c00a850f000e1ff42ea87bb0dae01fc621401f8e7a00760038003002a571c4a288c50022005c4a5801d16b2310a00ec0150022005cb23801d0242001c046401d8012001c6218231000e005c368802516b100461188009800e002466a40078006002400a8011003a2e44ae38945118a001c00b803b1295001e004801d182600545c8815100063e2410f84d70bd21d0400380430245007600a8001002e004409e895c80230054287851d0a22004400e873c8023004400a851d002a005c0e58945118a054c28785d50e7a005c012821f14fe1eec830807505ce5a3c62a401d80421de46d34011802a135c10f800d804a1cf2003c003001200545c8802d1825000e00180170012000401a4003801a087c00a8003128a23149ad80068007087c0e584d70005003600a800d2d3e) (ReplayFast.packedGroup 2 0x2800b001200cc000818701a2011c18180070006268a003c0070001002e002800d006500267c48004800f001c52b4005800e00e2001c275201100060048003000a0404000816a800b002c001c00304ea004400280dd2e120c0c18795c9003604a44e88df90bfe0562002c01102ea0db4181810501de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35696 : (runProg 6 (evenMask 217) (s35696,get4 s35696 0) p35696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h70 h74 h76 h78 h84 h88 h94 h102 h104 h106 h108
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3274 63),(R Z6274 u108 108),(R u1 Z3 1)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4212 u84 84),(R Z7044 u74 74),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1885,(R (R Z4888 u72 72) u106 106),Z7631,Z1885⟩,⟨Z2685,(R Z5635 u106 106),Z2685,Z2685⟩⟩,⟨⟨(R u1 Z211 1),Z3528,(R Z6499 u94 94),(R u1 Z211 1)⟩,⟨Z1294,Z4414,(R Z7139 u74 74),Z1294⟩,⟨(R Z2134 u106 106),(R (R Z5270 u84 84) u106 106),(R Z7743 u108 108),(R Z2134 u106 106)⟩,⟨(R u127 Z2847 127),Z5747,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z599 76),Z3686,(R Z6654 u108 108),(R u76 Z599 76)⟩,⟨Z1424,Z4576,Z7249,Z1424⟩,⟨Z2340,(R (R Z5383 u102 102) u106 106),Z2340,Z2340⟩,⟨Z3006,(R Z5848 u106 106),Z3006,Z3006⟩⟩,⟨⟨(R Z912 u84 84),Z3854,Z6771,(R Z912 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4773 u72 72) u84 84),Z7413,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z5532,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3164 127),(R Z6140 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3324,Z6310,(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),Z4254,(R Z7066 u74 74),(R u88 Z1156 88)⟩,⟨Z1930,(R Z5202 u84 84),(R Z7662 u108 108),Z1930⟩,⟨(R u113 Z2732 113),(R (R Z5673 u102 102) u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3575,Z6536,(R u15 Z305 15)⟩,⟨Z1311,Z4448,(R (R Z7164 u74 74) u108 108),Z1311⟩,⟨Z2151,(R (R Z5295 u84 84) u106 106),Z7767,Z2151⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z5769 u106 106),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z658 79),Z3732,(R Z6682 u108 108),(R u79 Z658 79)⟩,⟨Z1471,(R Z4612 u102 102),Z7279,Z1471⟩,⟨Z2362,Z5408,Z2362,Z2362⟩,⟨(R u127 Z3049 127),Z5963,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z965 u84 84),Z3881,Z6812,(R Z965 u84 84)⟩,⟨Z1773,(R (R Z4806 u72 72) u106 106),(R Z7443 u94 94),Z1773⟩,⟨(R u113 Z2569 113),Z5550,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3200,(R Z6168 u74 74),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,Z6411,(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),Z4316,(R Z7101 u74 74),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨(R u104 Z2009 104),(R Z5227 u84 84),(R Z7688 u94 94),(R u104 Z2009 104)⟩,⟨Z2769,Z5712,Z2769,Z2769⟩⟩,⟨⟨Z406,Z3617,Z6563,Z406⟩,⟨Z1356,Z4498,Z7185,Z1356⟩,⟨(R Z2237 u108 108),Z5313,Z7812,(R Z2237 u108 108)⟩,⟨(R u49 Z2932 49),(R (R Z5789 u102 102) u106 106),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z748 79),Z3762,Z6708,(R u79 Z748 79)⟩,⟨Z1513,(R Z4652 u106 106),Z7297,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5454,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3092,Z6006,Z3092,Z3092⟩⟩,⟨⟨(R Z996 u24 24),(R Z3998 u72 72),(R Z6838 u94 94),(R Z996 u24 24)⟩,⟨Z1817,(R Z4837 u72 72),Z7487,Z1817⟩,⟨(R u49 Z2607 49),(R Z5570 u106 106),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3233 63),Z6200,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,Z6454,(R u65 Z129 65)⟩,⟨Z1265,Z4366,(R (R Z7119 u74 74) u94 94),Z1265⟩,⟨Z2089,(R Z5247 u84 84),(R (R Z7724 u94 94) u108 108),Z2089⟩,⟨Z2801,Z5731,Z2801,Z2801⟩⟩,⟨⟨(R Z483 u12 12),Z3654,Z6594,(R Z483 u12 12)⟩,⟨Z1390,Z4534,Z7225,Z1390⟩,⟨(R Z2265 u12 12),Z5339,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2977,(R Z5818 u106 106),Z2977,Z2977⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z3816,Z6749,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,Z4694,(R (R Z7348 u94 94) u108 108),Z1606⟩,⟨(R u49 Z2518 49),(R Z5514 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3121 u108 108),(R Z6110 u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z1058,(R Z4034 u72 72),Z6862,Z1058⟩,⟨(R u104 Z1845 104),(R (R Z4861 u72 72) u106 106),Z7596,(R u104 Z1845 104)⟩,⟨Z2655,(R Z5599 u102 102),Z2655,Z2655⟩,⟨(R u127 Z3256 127),Z6231,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3294 127),Z6280,(R u1 Z7 1)⟩,⟨(R u70 Z1108 70),(R Z4222 u84 84),(R Z7049 u74 74),(R u70 Z1108 70)⟩,⟨Z1893,(R Z4897 u72 72),(R Z7641 u94 94),Z1893⟩,⟨(R Z2695 u84 84),Z5653,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3540,(R Z6512 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1298,Z4419,(R Z7146 u74 74),Z1298⟩,⟨Z2139,(R Z5275 u84 84),(R Z7754 u108 108),Z2139⟩,⟨Z2855,Z5751,Z2855,Z2855⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z3703,Z6660,(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u76 Z1432 76),Z4588,Z7254,(R u76 Z1432 76)⟩,⟨Z2344,(R Z5388 u102 102),Z2344,Z2344⟩,⟨(R Z3014 u106 106),Z5858,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z917,Z3860,Z6776,Z917⟩,⟨Z1734,(R (R Z4780 u72 72) u84 84),Z7419,Z1734⟩,⟨Z2541,Z5536,Z2541,Z2541⟩,⟨Z3177,(R (R Z6150 u74 74) u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,Z6316,(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),Z4267,(R (R Z7071 u74 74) u94 94),(R u88 Z1162 88)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z5206 u84 84),(R Z7673 u108 108),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u113 Z2743 113),(R Z5689 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3589,Z6546,(R u79 Z340 79)⟩,⟨Z1323,Z4458,(R Z7168 u74 74),Z1323⟩,⟨Z2155,(R Z5300 u84 84),(R Z7787 u108 108),Z2155⟩,⟨(R u88 Z2900 88),Z5774,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),Z3739,(R Z6688 u108 108),(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94)⟩,⟨(R Z1494 u94 94),(R Z4618 u102 102),(R Z7283 u108 108),(R Z1494 u94 94)⟩,⟨Z2377,Z5415,Z2377,Z2377⟩,⟨(R u127 Z3057 127),Z5978,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z972,Z3885,Z6816,Z972⟩,⟨Z1787,(R (R Z4817 u72 72) u102 102),Z7450,Z1787⟩,⟨(R u113 Z2573 113),(R Z5555 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3208,Z6176,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,Z6418,(R u65 Z71 65)⟩,⟨Z1241,Z4328,(R Z7106 u74 74),Z1241⟩,⟨(R u104 Z2061 104),(R Z5231 u84 84),(R Z7694 u94 94),(R u104 Z2061 104)⟩,⟨Z2774,Z5716,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z426 1),Z3632,Z6568,(R u1 Z426 1)⟩,⟨Z1366,Z4510,(R Z7191 u94 94),Z1366⟩,⟨Z2243,Z5327,(R Z7834 u108 108),Z2243⟩,⟨(R u113 Z2946 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z752 79),Z3767,(R Z6731 u74 74),(R u79 Z752 79)⟩,⟨Z1522,(R Z4659 u106 106),Z7320,Z1522⟩,⟨(R Z2476 u40 40),(R (R Z5474 u102 102) u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3096,Z6015,Z3096,Z3096⟩⟩,⟨⟨Z1032,(R Z4006 u72 72),(R Z6843 u108 108),Z1032⟩,⟨Z1822,(R Z4845 u72 72),Z7577,Z1822⟩,⟨(R u113 Z2622 113),Z5575,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3238 63),Z6212,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z147,Z3506,Z6460,Z147⟩,⟨Z1280,Z4384,(R (R Z7124 u74 74) u94 94),Z1280⟩,⟨Z2096,(R Z5258 u84 84),(R Z7728 u94 94),Z2096⟩,⟨(R Z2805 u102 102),(R Z5735 u106 106),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u15 Z524 15),Z3665,Z6600,(R u15 Z524 15)⟩,⟨Z1395,Z4542,(R Z7233 u108 108),Z1395⟩,⟨Z2300,Z5348,Z2300,Z2300⟩,⟨Z2984,Z5824,Z2984,Z2984⟩⟩,⟨⟨Z875,Z3828,Z6754,Z875⟩,⟨(R Z1630 u24 24),Z4706,Z7356,(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),Z5519,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3125 63),(R Z6120 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z1065,(R Z4046 u72 72),(R Z6876 u108 108),Z1065⟩,⟨Z1854,(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z7607 u108 108),Z1854⟩,⟨Z2665,Z5603,Z2665,Z2665⟩,⟨(R u127 Z3261 127),Z6243,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3298 127),Z6288,(R u1 Z18 1)⟩,⟨(R u70 Z1121 70),(R Z4238 u84 84),(R Z7053 u74 74),(R u70 Z1121 70)⟩,⟨Z1911,(R Z5193 u84 84),Z7646,Z1911⟩,⟨(R Z2699 u84 84),Z5657,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,(R Z6522 u94 94),(R u65 Z237 65)⟩,⟨Z1302,Z4428,(R Z7150 u74 74),Z1302⟩,⟨Z2143,(R (R Z5281 u84 84) u102 102),Z7758,Z2143⟩,⟨(R Z2880 u40 40),(R Z5755 u102 102),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z633 15),Z3710,Z6666,(R u15 Z633 15)⟩,⟨(R Z1442 u84 84),(R (R Z4596 u102 102) u106 106),Z7262,(R Z1442 u84 84)⟩,⟨Z2349,(R Z5397 u106 106),Z2349,Z2349⟩,⟨Z3018,Z5869,Z3018,Z3018⟩⟩,⟨⟨Z934,Z3864,Z6783,Z934⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z4785 u72 72),Z7424,(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2545 49),Z5540,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3186,(R Z6155 u74 74),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z6334,Z35⟩,⟨(R u88 Z1210 88),(R Z4280 u102 102),(R Z7079 u74 74),(R u88 Z1210 88)⟩,⟨Z1989,(R Z5218 u84 84),(R Z7680 u108 108),Z1989⟩,⟨Z2753,Z5700,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3596,(R Z6550 u108 108),(R u79 Z346 79)⟩,⟨(R (R Z1337 u74 74) u94 94),Z4472,(R Z7172 u74 74),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2189,(R Z5304 u84 84),Z7791,Z2189⟩,⟨(R u104 (R u88 Z2905 88) 104),Z5778,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z730 15),Z3746,Z6695,(R u15 Z730 15)⟩,⟨Z1499,Z4628,Z7287,Z1499⟩,⟨(R (R Z2395 u102 102) u106 106),Z5419,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3068,Z5990,Z3068,Z3068⟩⟩,⟨⟨Z979,Z3942,(R Z6829 u94 94),Z979⟩,⟨Z1796,(R Z4821 u72 72),Z7459,Z1796⟩,⟨(R u113 Z2577 113),Z5561,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3220,Z6188,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R Z6432 u108 108),(R u1 Z104 1)⟩,⟨Z1251,Z4338,(R Z7110 u74 74),Z1251⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5236 u84 84),(R Z7702 u94 94),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2778,(R Z5721 u102 102),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z449 65),Z3639,Z6579,(R u65 Z449 65)⟩,⟨Z1375,(R Z4518 u102 102),Z7199,Z1375⟩,⟨Z2248,(R Z5331 u102 102),Z7842,Z2248⟩,⟨(R u113 Z2955 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z767 15),Z3774,(R (R Z6737 u74 74) u94 94),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4670 u106 106),(R Z7327 u108 108),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 Z2494 104),(R Z5490 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3106,Z6023,Z3106,Z3106⟩⟩,⟨⟨Z1045,(R (R Z4016 u72 72) u102 102),Z6847,Z1045⟩,⟨Z1832,(R Z4851 u72 72),(R Z7584 u94 94),Z1832⟩,⟨(R u113 Z2633 113),Z5581,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3248 127),Z6218,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z157,Z3514,(R Z6476 u108 108),Z157⟩,⟨Z1286,(R Z4396 u106 106),(R Z7128 u74 74),Z1286⟩,⟨Z2107,(R Z5262 u84 84),Z7733,Z2107⟩,⟨(R u63 Z2814 63),Z5739,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3671,Z6615,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,Z4552,Z7237,Z1401⟩,⟨Z2321,Z5365,Z2321,Z2321⟩,⟨Z2989,(R Z5839 u106 106),Z2989,Z2989⟩⟩,⟨⟨Z886,Z3832,Z6760,Z886⟩,⟨Z1659,Z4718,Z7374,Z1659⟩,⟨(R u113 Z2529 113),(R Z5523 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3137 63),(R (R Z6128 u74 74) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z1074,(R Z4194 u84 84),Z6882,Z1074⟩,⟨(R u104 Z1863 104),(R (R Z4876 u72 72) u106 106),Z7620,(R u104 Z1863 104)⟩,⟨Z2670,Z5607,Z2670,Z2670⟩,⟨(R u63 Z3266 63),(R Z6250 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,Z6298,(R u65 Z22 65)⟩,⟨(R Z1150 u24 24),(R Z4245 u84 84),(R Z7058 u74 74),(R Z1150 u24 24)⟩,⟨(R Z1920 u102 102),(R Z5198 u84 84),Z7650,(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),Z5662,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3563,(R Z6531 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1306,(R Z4436 u102 102),(R Z7160 u74 74),Z1306⟩,⟨Z2147,(R Z5290 u84 84),(R Z7762 u108 108),Z2147⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5760 u102 102),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z3725,Z6672,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1454,(R Z4604 u102 102),Z7268,Z1454⟩,⟨Z2354,(R Z5401 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3036 63),(R Z5958 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z941,Z3874,(R Z6807 u94 94),Z941⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z4796 u72 72),(R Z7434 u94 94),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2549 49),Z5545,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3196,(R Z6162 u74 74),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,Z6348,(R u1 Z43 1)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z4298,(R (R Z7096 u74 74) u94 94),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5223 u84 84),Z7684,(R Z2002 u40 40)⟩,⟨Z2763,Z5706,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3613,Z6558,(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1341,Z4482,(R Z7177 u94 94),Z1341⟩,⟨Z2214,(R Z5309 u84 84),Z7804,Z2214⟩,⟨(R u49 Z2920 49),Z5784,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z737 15),Z3758,Z6703,(R u15 Z737 15)⟩,⟨Z1505,Z4638,Z7292,Z1505⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5429,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3085,Z5995,Z3085,Z3085⟩⟩,⟨⟨Z986,(R Z3990 u72 72),(R (R Z6834 u94 94) u108 108),Z986⟩,⟨Z1812,(R Z4825 u72 72),(R Z7482 u108 108),Z1812⟩,⟨(R u49 Z2596 49),(R Z5566 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R Z3227 u94 94),Z6195,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z6442,(R u65 Z118 65)⟩,⟨Z1260,Z4354,(R Z7115 u74 74),Z1260⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z5243 u84 84),(R Z7709 u94 94),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨Z2790,Z5726,Z2790,Z2790⟩⟩,⟨⟨Z469,Z3645,Z6587,Z469⟩,⟨Z1383,(R Z4526 u106 106),Z7217,Z1383⟩,⟨Z2256,Z5335,(R Z7847 u108 108),Z2256⟩,⟨Z2968,(R Z5812 u102 102),Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z3800,(R Z6745 u74 74),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4680,(R Z7338 u108 108),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z5509,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3115,(R Z6103 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z1051,(R (R Z4024 u72 72) u106 106),Z6854,Z1051⟩,⟨(R Z1839 u40 40),(R Z4856 u72 72),(R Z7592 u108 108),(R Z1839 u40 40)⟩,⟨Z2645,Z5585,Z2645,Z2645⟩,⟨(R u127 Z3252 127),Z6226,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3521,(R Z6494 u94 94),(R u76 Z176 76)⟩,⟨Z1290,Z4406,(R Z7133 u74 74),Z1290⟩,⟨Z2128,(R Z5266 u84 84),Z7738,Z2128⟩,⟨(R u127 Z2837 127),Z5743,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3679,Z6622,(R u79 Z551 79)⟩,⟨Z1409,Z4568,(R Z7245 u94 94),Z1409⟩,⟨Z2329,Z5376,Z2329,Z2329⟩,⟨Z2995,(R Z5844 u106 106),Z2995,Z2995⟩⟩,⟨⟨Z907,Z3845,Z6764,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4730,Z7392,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z5528,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3153 127),(R Z6135 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z1083,(R Z4199 u84 84),(R Z7040 u74 74),Z1083⟩,⟨Z1874,(R (R Z4884 u72 72) u106 106),Z7627,Z1874⟩,⟨Z2678,(R Z5623 u102 102),Z2678,Z2678⟩,⟨(R u63 Z3270 63),Z6260,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),(R Z6275 u108 108),(R u1 Z4 1)⟩,⟨(R u88 Z1103 88),(R Z4216 u84 84),(R Z7045 u74 74),(R u88 Z1103 88)⟩,⟨Z1886,(R Z4889 u72 72),Z7632,Z1886⟩,⟨Z2687,Z5639,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z213 1),Z3533,(R Z6500 u94 94),(R u1 Z213 1)⟩,⟨Z1295,Z4415,(R (R Z7140 u74 74) u108 108),Z1295⟩,⟨Z2135,(R Z5271 u84 84),Z7744,Z2135⟩,⟨(R u127 Z2849 127),Z5748,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z3688,(R Z6655 u108 108),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R u76 Z1426 76),Z4580,Z7251,(R u76 Z1426 76)⟩,⟨Z2341,(R Z5384 u102 102),Z2341,Z2341⟩,⟨Z3009,(R Z5850 u106 106),Z3009,Z3009⟩⟩,⟨⟨(R Z913 u84 84),Z3855,Z6773,(R Z913 u84 84)⟩,⟨Z1712,(R (R Z4774 u72 72) u84 84),Z7415,Z1712⟩,⟨(R u113 Z2538 113),(R Z5533 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3165 127),(R Z6146 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3325,Z6311,(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),Z4258,(R Z7067 u74 74),(R u88 Z1158 88)⟩,⟨Z1932,(R Z5203 u84 84),Z7663,Z1932⟩,⟨(R u113 Z2733 113),(R Z5675 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3577,Z6538,(R u15 Z308 15)⟩,⟨Z1314,Z4450,(R (R Z7165 u74 74) u108 108),Z1314⟩,⟨Z2152,(R (R Z5296 u84 84) u106 106),Z7768,Z2152⟩,⟨(R u104 Z2897 104),(R Z5770 u106 106),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z659 79),Z3733,(R Z6683 u108 108),(R u79 Z659 79)⟩,⟨Z1491,(R Z4613 u102 102),Z7280,Z1491⟩,⟨Z2365,Z5412,Z2365,Z2365⟩,⟨(R u127 Z3050 127),Z5967,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z966 u84 84),Z3882,(R Z6813 u108 108),(R Z966 u84 84)⟩,⟨Z1782,(R Z4813 u72 72),Z7444,Z1782⟩,⟨(R u113 Z2570 113),(R (R Z5552 u102 102) u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3201,Z6170,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,Z6412,(R u65 Z65 65)⟩,⟨Z1235,Z4318,(R (R Z7102 u74 74) u108 108),Z1235⟩,⟨(R u104 Z2010 104),(R (R Z5228 u84 84) u106 106),(R Z7689 u94 94),(R u104 Z2010 104)⟩,⟨Z2770,Z5713,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z3618,Z6564,(R u1 Z414 1)⟩,⟨Z1362,Z4500,Z7186,Z1362⟩,⟨(R Z2238 u108 108),Z5315,Z7813,(R Z2238 u108 108)⟩,⟨Z2935,(R Z5790 u102 102),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z749 79),Z3763,Z6710,(R u79 Z749 79)⟩,⟨Z1515,(R Z4654 u106 106),Z7299,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3093,Z6007,Z3093,Z3093⟩⟩,⟨⟨Z1023,(R Z4000 u72 72),Z6839,Z1023⟩,⟨Z1818,(R Z4838 u72 72),Z7488,Z1818⟩,⟨(R u49 Z2609 49),(R Z5571 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3234 63),Z6202,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z6455,(R u65 Z130 65)⟩,⟨Z1267,Z4370,(R (R Z7120 u74 74) u94 94),Z1267⟩,⟨Z2090,(R Z5254 u84 84),(R (R Z7725 u94 94) u108 108),Z2090⟩,⟨(R Z2802 u102 102),(R Z5732 u106 106),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z484 u14 14),Z3658,Z6595,(R Z484 u14 14)⟩,⟨Z1392,Z4536,Z7226,Z1392⟩,⟨(R Z2266 u12 12),Z5340,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2978,(R Z5819 u106 106),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z3823,Z6751,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1627 u24 24),Z4696,(R Z7350 u94 94),(R Z1627 u24 24)⟩,⟨(R u49 Z2521 49),Z5515,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3122 u108 108),(R Z6111 u74 74),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z1059,(R Z4036 u72 72),(R Z6869 u108 108),Z1059⟩,⟨Z1848,(R Z4862 u72 72),(R Z7600 u108 108),Z1848⟩,⟨Z2656,Z5600,Z2656,Z2656⟩,⟨(R u127 Z3257 127),Z6232,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3295 127),Z6282,(R u1 Z8 1)⟩,⟨(R u70 Z1112 70),(R Z4224 u84 84),(R Z7050 u74 74),(R u70 Z1112 70)⟩,⟨Z1894,(R Z4899 u72 72),(R Z7642 u94 94),Z1894⟩,⟨(R Z2696 u84 84),(R Z5654 u102 102),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3542,(R (R Z6514 u94 94) u108 108),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1299,Z4420,(R (R Z7147 u74 74) u108 108),Z1299⟩,⟨Z2140,(R Z5276 u84 84),Z7755,Z2140⟩,⟨Z2859,Z5752,Z2859,Z2859⟩⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),Z3704,Z6662,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,⟨Z1433,(R Z4590 u102 102),Z7255,Z1433⟩,⟨Z2345,(R Z5389 u102 102),Z2345,Z2345⟩,⟨(R Z3015 u106 106),Z5861,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z922,Z3861,Z6777,Z922⟩,⟨Z1735,(R (R Z4781 u72 72) u84 84),Z7420,Z1735⟩,⟨(R u49 Z2542 49),Z5537,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3182,(R (R Z6151 u74 74) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,Z6326,(R u65 Z31 65)⟩,⟨(R u88 Z1165 88),Z4270,(R Z7072 u74 74),(R u88 Z1165 88)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5207 u84 84),Z7677,(R (R Z1948 u6 6) u40 40)⟩,⟨(R u113 Z2744 113),(R Z5690 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3591,Z6547,(R u79 Z341 79)⟩,⟨Z1329,Z4460,(R Z7169 u74 74),Z1329⟩,⟨Z2156,(R Z5301 u84 84),(R Z7788 u108 108),Z2156⟩,⟨(R u104 (R u88 Z2901 88) 104),Z5775,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z726 15),Z3741,Z6691,(R u15 Z726 15)⟩,⟨(R Z1495 u94 94),(R Z4620 u102 102),(R Z7284 u108 108),(R Z1495 u94 94)⟩,⟨(R u78 Z2378 78),Z5416,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3061 127),Z5983,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z973,Z3886,Z6817,Z973⟩,⟨Z1788,(R Z4818 u72 72),Z7451,Z1788⟩,⟨(R u113 Z2574 113),(R Z5557 u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3209,Z6182,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3415,Z6428,Z88⟩,⟨Z1242,Z4330,(R (R Z7107 u74 74) u94 94),Z1242⟩,⟨(R u104 Z2062 104),(R Z5232 u84 84),(R Z7695 u94 94),(R u104 Z2062 104)⟩,⟨Z2775,(R (R Z5718 u102 102) u106 106),Z2775,Z2775⟩⟩,⟨⟨Z429,Z3633,Z6570,Z429⟩,⟨Z1369,Z4513,Z7192,Z1369⟩,⟨Z2244,Z5328,(R Z7835 u108 108),Z2244⟩,⟨(R u113 Z2947 113),(R (R Z5798 u102 102) u106 106),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z753 79),Z3769,(R Z6733 u74 74),(R u79 Z753 79)⟩,⟨(R Z1525 u14 14),(R Z4660 u106 106),(R Z7321 u94 94),(R Z1525 u14 14)⟩,⟨Z2477,(R Z5481 u106 106),Z2477,Z2477⟩,⟨Z3097,Z6018,Z3097,Z3097⟩⟩,⟨⟨Z1037,(R Z4007 u72 72),Z6844,Z1037⟩,⟨Z1826,(R Z4848 u72 72),(R Z7578 u94 94),Z1826⟩,⟨(R u113 Z2623 113),Z5577,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3241 63),(R Z6214 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z148,Z3508,(R Z6473 u108 108),Z148⟩,⟨Z1282,(R Z4388 u102 102),(R (R Z7125 u74 74) u94 94),Z1282⟩,⟨Z2102,(R (R Z5259 u84 84) u102 102),(R Z7730 u94 94),Z2102⟩,⟨Z2806,(R Z5736 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z529 15),Z3666,Z6607,(R u15 Z529 15)⟩,⟨Z1396,Z4544,Z7234,Z1396⟩,⟨Z2316,Z5349,Z2316,Z2316⟩,⟨Z2986,Z5831,Z2986,Z2986⟩⟩,⟨⟨Z878,Z3829,Z6755,Z878⟩,⟨(R Z1631 u24 24),Z4708,(R Z7357 u108 108),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),Z5520,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3126 63),(R Z6123 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z1070,(R Z4048 u72 72),(R Z6877 u108 108),Z1070⟩,⟨(R u104 Z1856 104),(R (R Z4870 u72 72) u102 102),Z7609,(R u104 Z1856 104)⟩,⟨Z2666,Z5604,Z2666,Z2666⟩,⟨(R u127 Z3263 127),Z6244,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3299 127),Z6290,(R u65 Z19 65)⟩,⟨Z1129,(R Z4240 u84 84),(R Z7055 u74 74),Z1129⟩,⟨Z1912,(R Z5194 u84 84),(R Z7647 u108 108),Z1912⟩,⟨Z2700,Z5658,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3559,(R Z6524 u94 94),(R u65 Z238 65)⟩,⟨Z1303,Z4430,(R Z7151 u74 74),Z1303⟩,⟨Z2144,(R (R Z5282 u84 84) u102 102),(R Z7759 u108 108),Z2144⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5757 u102 102),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z634 15),Z3716,Z6667,(R u15 Z634 15)⟩,⟨Z1447,(R Z4598 u102 102),Z7263,Z1447⟩,⟨Z2350,(R Z5398 u106 106),Z2350,Z2350⟩,⟨(R u63 Z3024 63),Z5872,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z935,Z3866,Z6784,Z935⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z4786 u72 72),Z7426,(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2546 49),Z5541,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3188,(R Z6158 u74 74),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z6338,(R u1 Z37 1)⟩,⟨(R u88 Z1212 88),Z4284,(R Z7080 u74 74),(R u88 Z1212 88)⟩,⟨Z1990,(R Z5219 u84 84),(R Z7681 u108 108),Z1990⟩,⟨Z2756,Z5701,Z2756,Z2756⟩⟩,⟨⟨(R Z349 u72 72),Z3598,(R Z6551 u108 108),(R Z349 u72 72)⟩,⟨(R Z1338 u74 74),Z4474,Z7173,(R Z1338 u74 74)⟩,⟨Z2191,(R Z5305 u84 84),Z7794,Z2191⟩,⟨Z2912,Z5779,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z731 15),Z3747,Z6699,(R u15 Z731 15)⟩,⟨Z1501,Z4632,Z7288,Z1501⟩,⟨Z2401,Z5421,Z2401,Z2401⟩,⟨Z3071,Z5991,Z3071,Z3071⟩⟩,⟨⟨Z980,(R (R Z3982 u72 72) u84 84),(R Z6830 u94 94),Z980⟩,⟨Z1799,(R Z4822 u72 72),Z7465,Z1799⟩,⟨Z2593,Z5562,Z2593,Z2593⟩,⟨Z3224,(R Z6190 u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z6435,(R u65 Z115 65)⟩,⟨Z1254,(R Z4342 u106 106),(R Z7112 u74 74),Z1254⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5237 u84 84),(R Z7703 u94 94),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z2779,(R Z5722 u102 102),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z450 65),Z3641,Z6580,(R u65 Z450 65)⟩,⟨Z1376,(R Z4520 u102 102),Z7201,Z1376⟩,⟨Z2250,Z5332,(R Z7843 u108 108),Z2250⟩,⟨(R u113 Z2956 113),(R Z5803 u102 102),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z768 15),Z3793,(R Z6738 u74 74),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4672 u106 106),Z7329,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5491 u106 106),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3108,Z6027,Z3108,Z3108⟩⟩,⟨⟨Z1046,(R Z4018 u72 72),Z6848,Z1046⟩,⟨Z1833,(R Z4853 u72 72),(R Z7585 u94 94),Z1833⟩,⟨(R u113 Z2634 113),Z5582,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3249 127),Z6219,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z160,Z3515,Z6482,Z160⟩,⟨Z1287,Z4400,(R Z7129 u74 74),Z1287⟩,⟨Z2108,(R Z5263 u84 84),Z7735,Z2108⟩,⟨(R u63 Z2815 63),Z5740,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3672,Z6618,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,(R Z4556 u102 102),(R Z7238 u94 94),Z1403⟩,⟨Z2326,Z5369,Z2326,Z2326⟩,⟨Z2990,(R Z5840 u106 106),Z2990,Z2990⟩⟩,⟨⟨Z887,Z3837,Z6761,Z887⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4720,Z7387,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z5524,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3140 63),(R Z6130 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z1075,(R Z4196 u84 84),Z6883,Z1075⟩,⟨(R Z1868 u108 108),(R Z4877 u72 72),(R Z7624 u108 108),(R Z1868 u108 108)⟩,⟨Z2671,(R Z5610 u106 106),Z2671,Z2671⟩,⟨(R u63 Z3267 63),Z6254,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R Z6306 u94 94),(R u65 Z23 65)⟩,⟨(R Z1151 u24 24),(R Z4246 u84 84),(R Z7060 u74 74),(R Z1151 u24 24)⟩,⟨(R Z1922 u102 102),(R (R Z5199 u84 84) u102 102),Z7651,(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z5665 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3566,(R Z6532 u94 94),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1307,Z4438,(R Z7161 u74 74),Z1307⟩,⟨Z2148,(R (R Z5292 u84 84) u106 106),Z7763,Z2148⟩,⟨(R u88 Z2889 88),(R Z5761 u106 106),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z3726,(R Z6675 u108 108),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1455,(R Z4606 u102 102),Z7269,Z1455⟩,⟨Z2356,(R Z5402 u106 106),Z2356,Z2356⟩,⟨(R u63 Z3037 63),(R Z5959 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z962,Z3875,Z6808,Z962⟩,⟨Z1765,(R Z4797 u72 72),(R Z7435 u94 94),Z1765⟩,⟨(R u49 Z2550 49),Z5547,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3197,(R Z6163 u74 74),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R Z6406 u94 94),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),Z4306,(R Z7097 u74 74),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨(R u104 Z2004 104),(R Z5224 u84 84),Z7685,(R u104 Z2004 104)⟩,⟨Z2765,(R Z5708 u102 102),Z2765,Z2765⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3614,Z6559,(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1343,(R Z4488 u106 106),Z7178,Z1343⟩,⟨Z2230,(R Z5310 u84 84),Z7806,Z2230⟩,⟨(R u49 Z2921 49),Z5785,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z739 15),Z3759,Z6704,(R u15 Z739 15)⟩,⟨Z1507,Z4640,Z7294,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5430,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3086,Z5996,Z3086,Z3086⟩⟩,⟨⟨Z990,(R Z3992 u72 72),(R Z6835 u94 94),Z990⟩,⟨Z1813,(R Z4827 u72 72),Z7483,Z1813⟩,⟨(R u49 Z2597 49),(R Z5567 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R Z3228 u94 94),Z6196,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z6446,(R u65 Z126 65)⟩,⟨Z1261,Z4356,(R Z7116 u74 74),Z1261⟩,⟨Z2083,(R Z5244 u84 84),(R Z7710 u94 94),Z2083⟩,⟨Z2794,Z5728,Z2794,Z2794⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3647,Z6590,(R (R Z480 u12 12) u14 14)⟩,⟨Z1387,(R Z4528 u106 106),Z7218,Z1387⟩,⟨Z2259,Z5336,(R Z7848 u108 108),Z2259⟩,⟨Z2971,(R Z5815 u102 102),Z2971,Z2971⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z3810,(R Z6746 u74 74),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4684,Z7340,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2512 49),Z5510,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3118 u108 108),(R Z6104 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z1052,(R Z4028 u72 72),Z6855,Z1052⟩,⟨(R Z1840 u40 40),(R Z4857 u72 72),Z7593,(R Z1840 u40 40)⟩,⟨Z2647,Z5586,Z2647,Z2647⟩,⟨(R u127 Z3253 127),Z6227,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3522,(R Z6495 u94 94),(R u76 Z182 76)⟩,⟨Z1291,Z4408,(R Z7134 u74 74),Z1291⟩,⟨(R Z2130 u106 106),(R Z5267 u84 84),Z7739,(R Z2130 u106 106)⟩,⟨(R u127 Z2840 127),Z5744,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3680,Z6626,(R u79 Z555 79)⟩,⟨Z1412,Z4572,(R Z7246 u94 94),Z1412⟩,⟨Z2330,Z5378,Z2330,Z2330⟩,⟨Z2998,(R Z5845 u106 106),Z2998,Z2998⟩⟩,⟨⟨Z908,Z3847,Z6767,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4768 u72 72) u84 84),Z7395,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z5529,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3154 127),(R Z6136 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z1085,(R Z4202 u84 84),(R Z7041 u74 74),Z1085⟩,⟨Z1875,(R (R Z4885 u72 72) u106 106),Z7628,Z1875⟩,⟨Z2679,(R Z5624 u102 102),Z2679,Z2679⟩,⟨(R u63 Z3271 63),Z6264,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),(R Z6276 u108 108),(R u1 Z5 1)⟩,⟨(R u88 (R u70 Z1105 70) 88),(R (R Z4217 u84 84) u102 102),(R Z7047 u74 74),(R u88 (R u70 Z1105 70) 88)⟩,⟨Z1887,(R Z4893 u72 72),(R (R Z7638 u94 94) u108 108),Z1887⟩,⟨Z2690,Z5648,Z2690,Z2690⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3536,(R Z6503 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1296,Z4416,(R Z7142 u74 74),Z1296⟩,⟨Z2137,(R Z5272 u84 84),Z7745,Z2137⟩,⟨(R u127 Z2850 127),Z5749,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),Z3697,(R Z6656 u108 108),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,⟨Z1427,Z4584,(R Z7252 u108 108),Z1427⟩,⟨Z2342,(R Z5386 u102 102),Z2342,Z2342⟩,⟨(R Z3012 u106 106),(R Z5851 u106 106),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z914 u84 84),Z3858,(R Z6774 u108 108),(R Z914 u84 84)⟩,⟨Z1723,(R (R (R Z4775 u72 72) u84 84) u102 102),Z7417,Z1723⟩,⟨(R u113 Z2539 113),Z5534,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3166 127),(R Z6147 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3326,Z6312,(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),Z4262,(R Z7069 u74 74),(R u88 Z1159 88)⟩,⟨Z1941,(R Z5204 u84 84),Z7664,Z1941⟩,⟨(R u113 Z2738 113),(R Z5679 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3578,Z6539,(R u15 Z309 15)⟩,⟨Z1316,Z4454,(R (R Z7166 u74 74) u108 108),Z1316⟩,⟨Z2153,(R (R Z5297 u84 84) u106 106),Z7774,Z2153⟩,⟨(R u88 Z2898 88),(R Z5772 u106 106),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z660 79),Z3735,(R Z6686 u108 108),(R u79 Z660 79)⟩,⟨Z1492,(R Z4614 u102 102),Z7281,Z1492⟩,⟨Z2369,Z5413,Z2369,Z2369⟩,⟨(R u127 Z3051 127),Z5968,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z967 u84 84),Z3883,Z6814,(R Z967 u84 84)⟩,⟨Z1785,(R Z4815 u72 72),Z7445,Z1785⟩,⟨(R u113 Z2571 113),(R Z5553 u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3202,Z6172,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3410,Z6414,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1236,Z4322,(R Z7104 u74 74),Z1236⟩,⟨(R u104 Z2013 104),(R Z5229 u84 84),(R (R Z7692 u94 94) u108 108),(R u104 Z2013 104)⟩,⟨Z2771,Z5714,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z415 1),Z3619,Z6566,(R u1 Z415 1)⟩,⟨Z1363,Z4502,Z7187,Z1363⟩,⟨(R Z2240 u108 108),Z5316,Z7816,(R Z2240 u108 108)⟩,⟨(R u113 Z2940 113),(R Z5792 u102 102),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z750 79),Z3764,Z6711,(R u79 Z750 79)⟩,⟨Z1518,(R Z4656 u106 106),Z7304,Z1518⟩,⟨Z2454,(R Z5466 u106 106),Z2454,Z2454⟩,⟨Z3094,(R Z6011 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z1025,(R Z4002 u72 72),Z6840,Z1025⟩,⟨Z1820,(R (R Z4842 u72 72) u106 106),(R Z7567 u94 94),Z1820⟩,⟨(R u49 Z2610 49),Z5573,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3235 63),Z6203,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z6456,Z139⟩,⟨Z1268,Z4374,(R (R Z7122 u74 74) u94 94),Z1268⟩,⟨Z2093,(R Z5255 u84 84),(R (R Z7726 u94 94) u108 108),Z2093⟩,⟨(R Z2803 u102 102),(R Z5733 u106 106),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3661,Z6596,(R (R Z485 u12 12) u14 14)⟩,⟨Z1393,Z4538,(R Z7227 u94 94),Z1393⟩,⟨(R Z2267 u12 12),Z5341,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2981,(R Z5821 u106 106),Z2981,Z2981⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z3826,Z6752,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1628 u24 24),Z4700,(R Z7351 u94 94),(R Z1628 u24 24)⟩,⟨(R u49 Z2522 49),Z5517,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3123 u108 108),(R Z6112 u74 74),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z1063,(R Z4038 u72 72),Z6873,Z1063⟩,⟨(R u104 Z1850 104),(R Z4864 u72 72),Z7602,(R u104 Z1850 104)⟩,⟨Z2661,(R Z5601 u106 106),Z2661,Z2661⟩,⟨(R u127 Z3258 127),Z6234,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3296 127),Z6286,(R u1 Z9 1)⟩,⟨(R u88 (R u70 Z1114 70) 88),(R Z4232 u84 84),(R Z7051 u74 74),(R u88 (R u70 Z1114 70) 88)⟩,⟨Z1896,(R Z4900 u72 72),Z7643,Z1896⟩,⟨(R Z2697 u84 84),Z5655,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3543,(R (R Z6515 u94 94) u108 108),(R u65 Z232 65)⟩,⟨Z1300,Z4422,(R Z7148 u74 74),Z1300⟩,⟨Z2141,(R (R (R Z5278 u84 84) u102 102) u106 106),Z7756,Z2141⟩,⟨Z2860,(R Z5753 u102 102),Z2860,Z2860⟩⟩,⟨⟨Z618,Z3706,Z6663,Z618⟩,⟨(R u76 Z1436 76),(R Z4592 u102 102),Z7256,(R u76 Z1436 76)⟩,⟨Z2347,(R Z5390 u106 106),Z2347,Z2347⟩,⟨(R Z3016 u106 106),Z5863,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z925,Z3862,Z6780,Z925⟩,⟨Z1736,(R (R Z4782 u72 72) u84 84),Z7422,Z1736⟩,⟨(R u49 Z2543 49),Z5538,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3183,(R (R Z6152 u74 74) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R Z6330 u108 108),(R u65 Z32 65)⟩,⟨Z1167,Z4274,(R Z7074 u74 74),Z1167⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5208 u84 84),(R Z7678 u108 108),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u113 Z2745 113),(R Z5692 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3593,Z6548,(R u79 Z343 79)⟩,⟨(R (R Z1335 u74 74) u94 94),Z4462,(R Z7170 u74 74),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2157,(R Z5302 u84 84),(R Z7789 u108 108),Z2157⟩,⟨(R u88 Z2903 88),Z5776,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z727 15),Z3742,Z6692,(R u15 Z727 15)⟩,⟨(R Z1496 u94 94),(R Z4622 u106 106),(R Z7285 u108 108),(R Z1496 u94 94)⟩,⟨(R u78 Z2384 78),Z5417,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3062 127),(R Z5986 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z974,Z3934,(R Z6824 u108 108),Z974⟩,⟨Z1789,(R (R Z4819 u72 72) u106 106),Z7452,Z1789⟩,⟨(R u113 Z2575 113),(R Z5558 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3214,Z6184,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R Z6430 u108 108),(R u1 Z91 1)⟩,⟨Z1247,(R Z4334 u102 102),(R Z7108 u74 74),Z1247⟩,⟨(R u104 Z2064 104),(R Z5233 u84 84),(R Z7696 u94 94),(R u104 Z2064 104)⟩,⟨Z2776,(R Z5719 u102 102),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z3635,Z6571,(R u65 Z446 65)⟩,⟨Z1370,Z4515,(R Z7197 u108 108),Z1370⟩,⟨Z2245,Z5329,(R Z7836 u108 108),Z2245⟩,⟨(R u113 Z2952 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z3771,(R Z6735 u74 74),(R (R u79 Z757 79) u80 80)⟩,⟨(R Z1526 u14 14),(R Z4664 u106 106),Z7322,(R Z1526 u14 14)⟩,⟨(R Z2478 u40 40),(R Z5488 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3099,Z6019,Z3099,Z3099⟩⟩,⟨⟨Z1038,(R Z4008 u72 72),Z6845,Z1038⟩,⟨Z1827,(R Z4849 u72 72),(R Z7580 u94 94),Z1827⟩,⟨(R u113 Z2624 113),Z5579,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3244 63),(R Z6215 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z153,Z3510,(R Z6474 u108 108),Z153⟩,⟨Z1283,Z4392,(R (R Z7126 u74 74) u94 94),Z1283⟩,⟨Z2104,(R Z5260 u84 84),(R Z7731 u94 94),Z2104⟩,⟨(R u63 Z2808 63),(R Z5737 u106 106),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3668,(R Z6610 u108 108),(R u15 Z531 15)⟩,⟨Z1398,Z4548,Z7235,Z1398⟩,⟨Z2318,Z5350,Z2318,Z2318⟩,⟨Z2987,Z5836,Z2987,Z2987⟩⟩,⟨⟨Z879,Z3830,Z6756,Z879⟩,⟨(R u88 Z1650 88),Z4712,Z7359,(R u88 Z1650 88)⟩,⟨(R u113 Z2527 113),Z5521,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3127 63),(R Z6124 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z1071,(R Z4190 u84 84),Z6878,Z1071⟩,⟨(R u104 Z1857 104),(R (R Z4873 u72 72) u102 102),Z7611,(R u104 Z1857 104)⟩,⟨Z2667,Z5605,Z2667,Z2667⟩,⟨Z3264,Z6246,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),Z6291,(R u65 Z20 65)⟩,⟨Z1141,(R Z4242 u84 84),(R Z7056 u74 74),Z1141⟩,⟨(R Z1918 u102 102),(R Z5195 u84 84),Z7648,(R Z1918 u102 102)⟩,⟨(R u49 Z2701 49),Z5659,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R Z6526 u94 94),(R u65 Z239 65)⟩,⟨Z1304,Z4432,(R (R Z7158 u74 74) u108 108),Z1304⟩,⟨Z2145,(R (R Z5283 u84 84) u102 102),(R Z7760 u108 108),Z2145⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z5758 u102 102),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z3718,Z6670,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1452,(R Z4600 u102 102),Z7264,Z1452⟩,⟨Z2351,(R Z5399 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3025 63),(R Z5882 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z938,Z3868,Z6790,Z938⟩,⟨(R Z1761 u102 102),(R Z4788 u72 72),(R Z7429 u108 108),(R Z1761 u102 102)⟩,⟨(R u49 Z2547 49),(R Z5542 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3194,(R Z6159 u74 74),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z6346,(R u1 Z38 1)⟩,⟨(R u88 Z1217 88),(R Z4288 u106 106),(R Z7081 u74 74),(R u88 Z1217 88)⟩,⟨(R Z1999 u40 40),(R Z5220 u84 84),Z7682,(R Z1999 u40 40)⟩,⟨Z2757,Z5703,Z2757,Z2757⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3601,(R Z6552 u108 108),(R (R Z374 u6 6) u24 24)⟩,⟨(R (R Z1339 u74 74) u94 94),Z4476,Z7175,(R (R Z1339 u74 74) u94 94)⟩,⟨Z2203,(R Z5307 u84 84),Z7795,Z2203⟩,⟨(R u49 Z2914 49),Z5781,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z732 15),Z3749,Z6700,(R u15 Z732 15)⟩,⟨Z1502,Z4634,Z7290,Z1502⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5424 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3082,Z5992,Z3082,Z3082⟩⟩,⟨⟨Z984,(R (R Z3984 u72 72) u84 84),(R Z6831 u94 94),Z984⟩,⟨Z1800,(R Z4823 u72 72),(R Z7480 u108 108),Z1800⟩,⟨Z2594,Z5564,Z2594,Z2594⟩,⟨(R Z3225 u94 94),(R Z6192 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z6438,(R u65 Z116 65)⟩,⟨Z1256,(R Z4344 u106 106),(R (R Z7113 u74 74) u108 108),Z1256⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R (R Z5238 u84 84) u102 102),(R (R Z7707 u94 94) u108 108),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨Z2781,(R Z5723 u102 102),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),Z3642,(R Z6583 u108 108),(R u65 Z452 65)⟩,⟨Z1381,Z4522,Z7215,Z1381⟩,⟨Z2253,(R Z5333 u106 106),(R Z7845 u108 108),Z2253⟩,⟨(R u113 Z2958 113),(R Z5805 u102 102),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z811,Z3794,(R Z6739 u74 74),Z811⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4674,Z7330,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),(R Z5492 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3110,Z6028,Z3110,Z3110⟩⟩,⟨⟨Z1048,(R Z4020 u72 72),(R Z6851 u108 108),Z1048⟩,⟨Z1834,(R Z4854 u72 72),(R Z7586 u94 94),Z1834⟩,⟨(R u113 Z2635 113),Z5583,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3250 127),Z6222,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3517,Z6490,(R Z163 u12 12)⟩,⟨Z1288,Z4402,(R Z7131 u74 74),Z1288⟩,⟨Z2121,(R Z5264 u84 84),(R Z7736 u108 108),Z2121⟩,⟨(R u63 Z2826 63),Z5741,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3675,Z6619,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1405,Z4560,(R Z7239 u94 94),Z1405⟩,⟨Z2327,Z5371,Z2327,Z2327⟩,⟨Z2991,(R Z5841 u106 106),Z2991,Z2991⟩⟩,⟨⟨Z888,Z3842,Z6762,Z888⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4724,(R Z7389 u108 108),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z5525 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3151 127),(R Z6131 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z1076,(R Z4197 u84 84),(R Z7037 u74 74),Z1076⟩,⟨Z1871,(R Z4882 u72 72),(R Z7625 u108 108),Z1871⟩,⟨Z2672,Z5615,Z2672,Z2672⟩,⟨(R u63 Z3268 63),Z6255,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R Z6307 u94 94),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z4248 u84 84),(R Z7062 u74 74),(R Z1153 u24 24)⟩,⟨Z1923,(R Z5200 u84 84),(R Z7655 u108 108),Z1923⟩,⟨(R u113 Z2727 113),Z5668,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z3572,Z6534,Z300⟩,⟨Z1308,Z4440,(R Z7162 u74 74),Z1308⟩,⟨Z2149,(R (R Z5293 u84 84) u106 106),Z7765,Z2149⟩,⟨(R u104 Z2891 104),Z5762,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z656 79),Z3729,(R Z6679 u108 108),(R u79 Z656 79)⟩,⟨Z1456,(R Z4608 u102 102),Z7270,Z1456⟩,⟨Z2359,Z5404,Z2359,Z2359⟩,⟨Z3042,(R Z5960 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z963,Z3878,Z6809,Z963⟩,⟨Z1770,(R Z4799 u72 72),(R (R Z7439 u94 94) u108 108),Z1770⟩,⟨(R u49 Z2551 49),Z5548,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3198,(R Z6164 u74 74),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,(R Z6408 u94 94),(R u1 Z45 1)⟩,⟨(R u88 (R Z1232 u72 72) 88),Z4310,(R Z7098 u74 74),(R u88 (R Z1232 u72 72) 88)⟩,⟨(R u104 Z2006 104),(R Z5225 u84 84),Z7686,(R u104 Z2006 104)⟩,⟨Z2767,(R Z5710 u106 106),Z2767,Z2767⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3615,Z6560,(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,Z4492,(R Z7183 u108 108),Z1350⟩,⟨Z2235,(R Z5311 u84 84),(R Z7809 u108 108),Z2235⟩,⟨(R u49 Z2926 49),Z5787,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z741 15),Z3760,Z6706,(R u15 Z741 15)⟩,⟨Z1509,Z4646,Z7295,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3087,Z5998,Z3087,Z3087⟩⟩,⟨⟨(R Z992 u24 24),(R Z3994 u72 72),(R Z6836 u94 94),(R Z992 u24 24)⟩,⟨Z1814,(R (R Z4831 u72 72) u106 106),Z7484,Z1814⟩,⟨(R u49 Z2598 49),(R Z5568 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R Z3229 u94 94),Z6198,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,Z6448,(R u65 Z127 65)⟩,⟨Z1262,Z4358,(R Z7117 u74 74),Z1262⟩,⟨Z2084,(R Z5245 u84 84),(R (R Z7718 u94 94) u108 108),Z2084⟩,⟨Z2797,Z5729,Z2797,Z2797⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3649,Z6591,(R (R Z481 u12 12) u14 14)⟩,⟨Z1388,Z4530,(R Z7222 u108 108),Z1388⟩,⟨Z2263,Z5337,Z7850,Z2263⟩,⟨Z2972,(R Z5816 u102 102),Z2972,Z2972⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z3813,(R Z6747 u74 74),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4688,Z7341,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z5511,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3119,(R Z6106 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z1053,(R Z4030 u72 72),(R Z6858 u108 108),Z1053⟩,⟨(R Z1843 u40 40),(R Z4858 u72 72),Z7594,(R Z1843 u40 40)⟩,⟨Z2652,(R Z5589 u102 102),Z2652,Z2652⟩,⟨(R u127 Z3254 127),Z6228,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3524,(R Z6496 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1292,Z4410,(R Z7135 u74 74),Z1292⟩,⟨(R Z2131 u106 106),(R (R Z5268 u84 84) u102 102),Z7740,(R Z2131 u106 106)⟩,⟨(R u127 Z2841 127),Z5745,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3682,Z6627,(R u79 Z556 79)⟩,⟨Z1421,Z4573,(R Z7247 u94 94),Z1421⟩,⟨Z2338,Z5380,Z2338,Z2338⟩,⟨Z3002,(R Z5846 u106 106),Z3002,Z3002⟩⟩,⟨⟨Z910,Z3848,(R Z6768 u94 94),Z910⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4770 u72 72) u84 84),Z7396,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z5530,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3162 127),(R Z6138 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z1094,(R Z4206 u84 84),(R (R Z7042 u74 74) u94 94),Z1094⟩,⟨Z1879,(R (R Z4886 u72 72) u106 106),Z7629,Z1879⟩,⟨Z2681,Z5631,Z2681,Z2681⟩,⟨(R u63 Z3272 63),Z6270,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3293 127),Z6279,(R u1 Z6 1)⟩,⟨(R u88 Z1106 88),(R (R Z4218 u84 84) u102 102),(R (R Z7048 u74 74) u108 108),(R u88 Z1106 88)⟩,⟨Z1892,(R Z4894 u72 72),(R Z7640 u94 94),Z1892⟩,⟨Z2694,Z5651,Z2694,Z2694⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3539,(R Z6504 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1297,Z4418,(R Z7144 u74 74),Z1297⟩,⟨Z2138,(R Z5273 u84 84),Z7747,Z2138⟩,⟨(R u127 Z2852 127),Z5750,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),Z3699,Z6659,(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,⟨(R u76 Z1430 76),Z4586,Z7253,(R u76 Z1430 76)⟩,⟨Z2343,(R Z5387 u102 102),Z2343,Z2343⟩,⟨Z3013,Z5853,Z3013,Z3013⟩⟩,⟨⟨Z915,Z3859,Z6775,Z915⟩,⟨Z1733,(R (R (R Z4777 u72 72) u84 84) u106 106),(R Z7418 u108 108),Z1733⟩,⟨(R u113 Z2540 113),(R Z5535 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3175,(R Z6148 u74 74),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,Z6314,(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),Z4266,(R Z7070 u74 74),(R u88 Z1161 88)⟩,⟨(R Z1945 u40 40),(R Z5205 u84 84),Z7665,(R Z1945 u40 40)⟩,⟨(R u113 Z2739 113),Z5686,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3579,Z6540,(R u15 Z320 15)⟩,⟨Z1318,Z4456,(R Z7167 u74 74),Z1318⟩,⟨Z2154,(R Z5299 u84 84),Z7783,Z2154⟩,⟨(R u104 Z2899 104),(R Z5773 u106 106),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),Z3738,(R Z6687 u108 108),(R u78 (R u70 Z706 70) 78)⟩,⟨Z1493,(R Z4616 u102 102),Z7282,Z1493⟩,⟨(R Z2371 u14 14),Z5414,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R u127 Z3056 127),Z5970,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z969,Z3884,Z6815,Z969⟩,⟨Z1786,(R Z4816 u72 72),(R Z7448 u108 108),Z1786⟩,⟨(R u113 Z2572 113),(R Z5554 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3203,Z6174,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,Z6416,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1239,Z4326,(R Z7105 u74 74),Z1239⟩,⟨Z2029,(R Z5230 u84 84),(R Z7693 u94 94),Z2029⟩,⟨Z2773,Z5715,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z420 1),Z3620,Z6567,(R u1 Z420 1)⟩,⟨Z1364,Z4506,Z7190,Z1364⟩,⟨Z2241,(R Z5320 u106 106),(R Z7833 u108 108),Z2241⟩,⟨(R u113 Z2943 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z751 79),Z3765,Z6712,(R u79 Z751 79)⟩,⟨(R Z1521 u14 14),(R Z4657 u106 106),Z7305,(R Z1521 u14 14)⟩,⟨(R Z2475 u40 40),Z5469,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3095,Z6014,Z3095,Z3095⟩⟩,⟨⟨Z1031,(R Z4004 u72 72),Z6842,Z1031⟩,⟨Z1821,(R Z4844 u72 72),(R Z7573 u108 108),Z1821⟩,⟨(R u113 Z2621 113),Z5574,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3237 63),Z6210,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z6459,Z141⟩,⟨Z1273,Z4378,(R (R (R Z7123 u74 74) u94 94) u108 108),Z1273⟩,⟨Z2095,(R Z5256 u84 84),(R Z7727 u94 94),Z2095⟩,⟨(R Z2804 u102 102),(R Z5734 u106 106),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z512,Z3663,Z6599,Z512⟩,⟨Z1394,Z4540,Z7228,Z1394⟩,⟨Z2295,Z5342,Z2295,Z2295⟩,⟨Z2982,(R Z5822 u106 106),Z2982,Z2982⟩⟩,⟨⟨Z864,Z3827,(R Z6753 u94 94),Z864⟩,⟨Z1629,Z4704,(R Z7352 u94 94),Z1629⟩,⟨(R u49 Z2524 49),Z5518,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3124,(R Z6118 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z1064,(R Z4042 u72 72),(R Z6875 u108 108),Z1064⟩,⟨(R u104 Z1851 104),(R Z4866 u72 72),Z7604,(R u104 Z1851 104)⟩,⟨Z2664,Z5602,Z2664,Z2664⟩,⟨(R u127 Z3259 127),Z6242,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3297 127),Z6287,(R u1 Z12 1)⟩,⟨(R u88 (R u70 Z1118 70) 88),(R Z4234 u84 84),(R Z7052 u74 74),(R u88 (R u70 Z1118 70) 88)⟩,⟨Z1897,(R Z4902 u72 72),Z7644,Z1897⟩,⟨(R Z2698 u84 84),(R Z5656 u106 106),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,(R (R Z6516 u94 94) u108 108),(R u65 Z233 65)⟩,⟨Z1301,Z4426,(R Z7149 u74 74),Z1301⟩,⟨Z2142,(R (R Z5279 u84 84) u102 102),Z7757,Z2142⟩,⟨Z2870,(R (R Z5754 u102 102) u106 106),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z630 15),Z3708,Z6664,(R u15 Z630 15)⟩,⟨(R u76 Z1439 76),(R (R Z4594 u102 102) u106 106),(R Z7260 u108 108),(R u76 Z1439 76)⟩,⟨Z2348,Z5393,Z2348,Z2348⟩,⟨(R Z3017 u106 106),Z5867,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z926,Z3863,(R Z6782 u94 94),Z926⟩,⟨Z1737,(R (R Z4783 u72 72) u84 84),(R Z7423 u94 94),Z1737⟩,⟨(R u49 Z2544 49),Z5539,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3184,(R Z6154 u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z6331 u108 108),(R u65 Z34 65)⟩,⟨Z1181,Z4276,(R Z7078 u74 74),Z1181⟩,⟨Z1977,(R (R Z5215 u84 84) u106 106),(R Z7679 u108 108),Z1977⟩,⟨Z2750,Z5699,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z344 79),Z3595,(R Z6549 u108 108),(R u79 Z344 79)⟩,⟨(R Z1336 u94 94),Z4470,(R Z7171 u74 74),(R Z1336 u94 94)⟩,⟨Z2162,(R Z5303 u84 84),(R Z7790 u108 108),Z2162⟩,⟨(R u104 (R u88 Z2904 88) 104),Z5777,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z728 15),Z3745,Z6694,(R u15 Z728 15)⟩,⟨(R Z1497 u94 94),(R Z4624 u106 106),(R Z7286 u108 108),(R Z1497 u94 94)⟩,⟨(R u78 Z2390 78),Z5418,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3063 127),(R Z5988 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z978,(R Z3939 u102 102),Z6826,Z978⟩,⟨Z1791,(R Z4820 u72 72),Z7458,Z1791⟩,⟨(R u113 Z2576 113),(R Z5559 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3215,Z6186,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z6431 u108 108),(R u1 Z92 1)⟩,⟨Z1248,(R Z4336 u102 102),(R Z7109 u74 74),Z1248⟩,⟨(R u104 Z2073 104),(R Z5234 u84 84),(R (R Z7700 u94 94) u108 108),(R u104 Z2073 104)⟩,⟨Z2777,(R Z5720 u102 102),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z3637,Z6572,(R u65 Z447 65)⟩,⟨Z1371,Z4516,Z7198,Z1371⟩,⟨Z2247,Z5330,Z7837,Z2247⟩,⟨(R u113 Z2953 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z766 15),Z3773,(R Z6736 u74 74),(R u15 Z766 15)⟩,⟨Z1553,(R Z4668 u106 106),Z7324,Z1553⟩,⟨(R Z2479 u40 40),(R Z5489 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3101,Z6022,Z3101,Z3101⟩⟩,⟨⟨Z1044,(R (R Z4014 u72 72) u102 102),Z6846,Z1044⟩,⟨Z1828,(R (R Z4850 u72 72) u102 102),(R (R Z7583 u94 94) u108 108),Z1828⟩,⟨(R u113 Z2632 113),Z5580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3247 63),(R Z6216 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z154,Z3512,(R Z6475 u108 108),Z154⟩,⟨Z1285,(R Z4394 u106 106),(R (R Z7127 u74 74) u94 94),Z1285⟩,⟨Z2105,(R (R Z5261 u84 84) u106 106),(R Z7732 u94 94),Z2105⟩,⟨(R u63 Z2811 63),Z5738,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3670,(R Z6611 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,Z4550,Z7236,Z1399⟩,⟨Z2319,Z5363,Z2319,Z2319⟩,⟨Z2988,(R Z5838 u106 106),Z2988,Z2988⟩⟩,⟨⟨Z885,Z3831,(R Z6759 u108 108),Z885⟩,⟨(R (R Z1655 u80 80) u94 94),Z4716,Z7361,(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2528 113),Z5522,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3128 63),(R (R Z6126 u74 74) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z1072,(R Z4192 u84 84),Z6881,Z1072⟩,⟨Z1860,(R (R Z4874 u72 72) u102 102),(R Z7618 u108 108),Z1860⟩,⟨Z2668,Z5606,Z2668,Z2668⟩,⟨(R u63 Z3265 63),Z6248,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z6292,(R u65 Z21 65)⟩,⟨Z1142,(R Z4244 u84 84),(R (R Z7057 u74 74) u94 94),Z1142⟩,⟨(R Z1919 u102 102),(R Z5197 u84 84),Z7649,(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),Z5660,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3561,(R Z6528 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1305,(R Z4434 u102 102),(R Z7159 u74 74),Z1305⟩,⟨Z2146,(R (R Z5284 u84 84) u102 102),(R Z7761 u108 108),Z2146⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5759 u102 102),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z3719,Z6671,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1453,(R Z4602 u102 102),(R Z7267 u108 108),Z1453⟩,⟨Z2353,(R Z5400 u106 106),Z2353,Z2353⟩,⟨(R u63 Z3031 63),(R Z5883 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z940,Z3873,Z6791,Z940⟩,⟨(R Z1762 u106 106),(R Z4795 u72 72),Z7432,(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),(R Z5544 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3195,(R Z6160 u74 74),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z6347,(R u1 Z39 1)⟩,⟨(R u88 Z1223 88),Z4292,(R Z7095 u74 74),(R u88 Z1223 88)⟩,⟨(R Z2001 u40 40),(R Z5222 u84 84),Z7683,(R Z2001 u40 40)⟩,⟨Z2761,Z5704,Z2761,Z2761⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3602,Z6555,(R (R Z375 u6 6) u40 40)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z4478 u102 102),Z7176,(R (R Z1340 u74 74) u94 94)⟩,⟨Z2212,(R Z5308 u84 84),(R Z7803 u108 108),Z2212⟩,⟨(R u49 Z2917 49),Z5783,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z735 15),Z3756,Z6702,(R u15 Z735 15)⟩,⟨Z1504,Z4636,Z7291,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5427,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3083,Z5994,Z3083,Z3083⟩⟩,⟨⟨Z985,(R Z3986 u72 72),(R Z6833 u94 94),Z985⟩,⟨Z1809,(R Z4824 u72 72),(R Z7481 u108 108),Z1809⟩,⟨(R u49 Z2595 49),Z5565,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R Z3226 u94 94),Z6194,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z6440,(R u65 Z117 65)⟩,⟨Z1259,Z4350,(R Z7114 u74 74),Z1259⟩,⟨(R u104 (R Z2081 u72 72) 104),(R (R Z5240 u84 84) u106 106),(R Z7708 u94 94),(R u104 (R Z2081 u72 72) 104)⟩,⟨Z2788,(R Z5724 u102 102),Z2788,Z2788⟩⟩,⟨⟨(R Z455 u74 74),Z3644,(R Z6584 u108 108),(R Z455 u74 74)⟩,⟨Z1382,Z4524,(R Z7216 u94 94),Z1382⟩,⟨Z2254,Z5334,(R Z7846 u108 108),Z2254⟩,⟨Z2965,(R Z5810 u102 102),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z3799,(R Z6742 u74 74),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4676,Z7331,(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z5493 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3112,(R Z6102 u74 74),Z3112,Z3112⟩⟩,⟨⟨Z1049,(R (R Z4022 u72 72) u106 106),Z6853,Z1049⟩,⟨Z1838,(R Z4855 u72 72),(R Z7587 u94 94),Z1838⟩,⟨(R u113 Z2636 113),Z5584,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3251 127),Z6223,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3519,Z6491,(R Z165 u12 12)⟩,⟨Z1289,Z4404,(R (R Z7132 u74 74) u108 108),Z1289⟩,⟨Z2122,(R Z5265 u84 84),Z7737,Z2122⟩,⟨(R u127 Z2834 127),Z5742,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3677,Z6620,(R u79 Z550 79)⟩,⟨Z1407,(R Z4564 u106 106),(R (R Z7243 u94 94) u108 108),Z1407⟩,⟨Z2328,(R Z5375 u106 106),Z2328,Z2328⟩,⟨Z2992,(R Z5843 u106 106),Z2992,Z2992⟩⟩,⟨⟨Z889,Z3843,Z6763,Z889⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4726,(R Z7391 u108 108),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z5527,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3152 127),(R Z6132 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z1081,(R Z4198 u84 84),(R Z7038 u74 74),Z1081⟩,⟨Z1873,(R (R Z4883 u72 72) u106 106),(R Z7626 u108 108),Z1873⟩,⟨Z2673,(R (R Z5618 u102 102) u106 106),Z2673,Z2673⟩,⟨(R u63 Z3269 63),Z6256,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R Z6308 u94 94),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z4250 u84 84),(R (R Z7063 u74 74) u108 108),(R Z1154 u24 24)⟩,⟨Z1929,(R (R Z5201 u84 84) u106 106),Z7657,Z1929⟩,⟨(R u113 Z2731 113),Z5671,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3574,Z6535,(R u15 Z302 15)⟩,⟨Z1310,(R Z4444 u106 106),(R (R Z7163 u74 74) u108 108),Z1310⟩,⟨Z2150,(R (R Z5294 u84 84) u106 106),Z7766,Z2150⟩,⟨(R u88 Z2892 88),(R Z5768 u106 106),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z657 79),Z3730,(R Z6680 u108 108),(R u79 Z657 79)⟩,⟨Z1470,(R Z4610 u102 102),(R Z7278 u108 108),Z1470⟩,⟨Z2360,Z5406,Z2360,Z2360⟩,⟨(R u127 Z3045 127),Z5962,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z964 u84 84),Z3880,Z6810,(R Z964 u84 84)⟩,⟨Z1771,(R Z4802 u72 72),(R Z7441 u94 94),Z1771⟩,⟨(R u113 Z2568 113),Z5549,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3199,(R Z6166 u74 74),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3395,Z6410,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),Z4314,(R Z7099 u74 74),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z5226 u84 84) u102 102),Z7687,(R u104 Z2007 104)⟩,⟨Z2768,Z5711,Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3616,Z6562,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1355,Z4494,Z7184,Z1355⟩,⟨(R Z2236 u108 108),(R Z5312 u84 84),(R Z7811 u108 108),(R Z2236 u108 108)⟩,⟨(R u49 Z2929 49),Z5788,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z747 79),Z3761,Z6707,(R u79 Z747 79)⟩,⟨Z1511,Z4648,(R Z7296 u94 94),Z1511⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3091,Z5999,Z3091,Z3091⟩⟩,⟨⟨(R Z995 u24 24),(R Z3996 u72 72),(R Z6837 u94 94),(R Z995 u24 24)⟩,⟨Z1815,(R Z4834 u72 72),Z7486,Z1815⟩,⟨(R u49 Z2606 49),(R Z5569 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3232 63),Z6199,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R Z6452 u94 94),(R u65 Z128 65)⟩,⟨Z1264,Z4362,(R (R Z7118 u74 74) u94 94),Z1264⟩,⟨Z2086,(R Z5246 u84 84),(R (R Z7723 u94 94) u108 108),Z2086⟩,⟨(R Z2800 u102 102),Z5730,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3651,Z6592,(R (R Z482 u12 12) u14 14)⟩,⟨Z1389,Z4532,Z7224,Z1389⟩,⟨(R Z2264 u12 12),Z5338,Z7852,(R Z2264 u12 12)⟩,⟨Z2975,(R Z5817 u106 106),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z3814,Z6748,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4692,(R Z7343 u94 94),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R Z5512 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3120 u108 108),(R Z6108 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z1057,(R Z4032 u72 72),Z6860,Z1057⟩,⟨(R Z1844 u40 40),(R (R Z4859 u72 72) u102 102),Z7595,(R Z1844 u40 40)⟩,⟨Z2654,Z5598,Z2654,Z2654⟩,⟨(R u127 Z3255 127),Z6230,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z194,Z3525,(R Z6498 u94 94),Z194⟩,⟨Z1293,Z4413,(R Z7136 u74 74),Z1293⟩,⟨(R Z2133 u106 106),(R Z5269 u84 84),Z7742,(R Z2133 u106 106)⟩,⟨(R u127 Z2846 127),Z5746,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3684,Z6628,(R u79 Z557 79)⟩,⟨(R u76 Z1423 76),Z4575,Z7248,(R u76 Z1423 76)⟩,⟨Z2339,Z5381,Z2339,Z2339⟩,⟨Z3004,(R Z5847 u106 106),Z3004,Z3004⟩⟩,⟨⟨(R Z911 u84 84),Z3849,Z6769,(R Z911 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4772 u72 72) u84 84),(R Z7412 u94 94),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z5531,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3163 127),(R Z6139 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z1099 u6 6) u24 24),(R Z4210 u84 84),(R Z7043 u74 74),(R (R Z1099 u6 6) u24 24)⟩,⟨Z1880,(R (R Z4887 u72 72) u106 106),Z7630,Z1880⟩,⟨Z2684,(R Z5634 u106 106),Z2684,Z2684⟩,⟨(R u63 Z3273 63),Z6272,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35696 ok35696)
