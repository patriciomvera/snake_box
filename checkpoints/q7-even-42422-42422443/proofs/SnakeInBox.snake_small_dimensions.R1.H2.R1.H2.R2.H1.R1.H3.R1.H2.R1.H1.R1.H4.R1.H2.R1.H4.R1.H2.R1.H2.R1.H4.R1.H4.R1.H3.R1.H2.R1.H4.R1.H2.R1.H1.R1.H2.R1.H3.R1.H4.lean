import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s22017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963853888912736280) (lf 57349) (lf 57349)) (node (lf 11511308765289750364200) (lf 1117012562409111628) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15638257863) (lf 7453367392674450538516) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 1204243) (lf 981870486713892892) (lf 1204243) (lf 1204243)) (node (lf 57730333745161) (lf 1004410480183771174) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856946281) (lf 9002956961756329164850) (lf 62129856946281) (lf 62129856946281)) (lf 3178861)) (node (node (lf 12550627467) (lf 1117002666804314152) (lf 12550627467) (lf 12550627467)) (node (lf 16443482261) (lf 122610311200856) (lf 16443482261) (lf 16443482261)) (lf 113643749955258445950812216) (lf 10939105320)) (node (node (lf 128655344099490) (lf 1117005965339246636) (lf 128655344099490) (lf 128655344099490)) (node (lf 1826911) (lf 81369766199308) (lf 1826911) (lf 1826911)) (lf 3260675) (lf 1135017070347386952))) (node (node (node (lf 1597587) (lf 819738702581776408) (lf 1597587) (lf 1597587)) (node (lf 16980074653) (lf 1135030259722092640) (lf 16980074653) (lf 16980074653)) (node (lf 136904835915977) (lf 91265371144230) (lf 136904835915977) (lf 136904835915977)) (lf 3162439)) (node (node (lf 10182836931263069331474) (lf 9298122869240100470812) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053962173398212802) (lf 1044957720505810986) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111830139851395719213236274) (lf 1062960569982206008) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3424633)) (node (node (lf 221207) (lf 1008926169741606952) (lf 221207) (lf 221207)) (node (lf 999917328870719638) (lf 107756703023112) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980598971) (lf 138549404860456)) (node (node (lf 30240126951443) (lf 1117010363385823278) (lf 30240126951443) (lf 30240126951443)) (node (lf 15101313244) (lf 111055640920076) (lf 15101313244) (lf 15101313244)) (lf 3293453) (lf 1008926176385433690))) (node (node (node (lf 4764803079) (lf 7896134288639582126104) (lf 4764803079) (lf 4764803079)) (node (lf 1663171) (lf 127558314950664) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1062942977796014122) (lf 15906726059) (lf 15906726059)) (lf 3195219)) (node (node (lf 10268893331) (lf 100059182383144) (lf 10268893331) (lf 10268893331)) (node (lf 61028197556295) (lf 6376063032) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 7748542345840383574084) (lf 139104933028083) (lf 139104933028083)) (lf 10939293740)) (node (node (lf 3557105669) (lf 819754091852234796) (lf 3557105669) (lf 3557105669)) (node (lf 51133398278219) (lf 93462246801416) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245789) (lf 10939662380)) (node (node (lf 64324987412501) (lf 1116991671688069172) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 108857557303308) (lf 1990891) (lf 1990891)) (lf 3490077) (lf 8043483061248158040088))) (node (node (node (lf 2885787659) (lf 85764860084252) (lf 2885787659) (lf 2885787659)) (node (lf 118211393167559) (lf 1004393986301149204) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016824868412175078228012) (lf 97862440910898) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408225)) (node (node (lf 48932092846089) (lf 1008906378532012072) (lf 48932092846089) (lf 48932092846089)) (node (lf 12470512453668972421186) (lf 122608834773062) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 8707908146763358076998) (lf 16712130803) (lf 16712130803)) (lf 107212585173016)) (node (node (lf 3825541159) (lf 927851479636181036) (lf 3825541159) (lf 3825541159)) (node (lf 51133398229021) (lf 107758045659144) (lf 51133398229021) (lf 51133398229021)) (lf 2056415) (lf 1135014320561684532)) (node (node (lf 135801968320663) (lf 963880277192048712) (lf 135801968320663) (lf 135801968320663)) (node (lf 827461) (lf 1099008059235991564) (lf 827461) (lf 827461)) (lf 3244331) (lf 1134990677302902808)))) (node (node (node (node (lf 155655) (lf 810731500911099928) (lf 155655) (lf 155655)) (node (lf 11585104751532957909018) (lf 1135030259721961548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781959) (lf 7748542319452104507412) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 10134659219) (lf 9150395794262824747036) (lf 10134659219) (lf 10134659219)) (node (lf 15638012101) (lf 122606687289382) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 9003074055346641010738) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408241)) (node (node (lf 51129237020685) (lf 119852807847976) (lf 51129237020685) (lf 51129237020685)) (node (lf 134155184259220) (lf 129757338239064) (lf 134155184259220) (lf 134155184259220)) (lf 136905708437736) (lf 109962102112296)) (node (node (lf 3020251149) (lf 1117010363385823276) (lf 3020251149) (lf 3020251149)) (node (lf 778319) (lf 93462246801420) (lf 778319) (lf 778319)) (lf 3326211) (lf 123158389325900))) (node (node (node (lf 73733) (lf 7600959361861928157208) (lf 73733) (lf 73733)) (node (lf 16980025501) (lf 122609640030271) (lf 16980025501) (lf 16980025501)) (node (lf 128108541542600) (lf 1098969576328593446) (lf 128108541542600) (lf 128108541542600)) (lf 3342663)) (node (node (lf 10268876947) (lf 100059182366760) (lf 10268876947) (lf 10268876947)) (node (lf 51132458688581) (lf 1004410480989077554) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 127550328864824) (lf 16443662515) (lf 16443662515)) (lf 3219847)) (node (node (lf 86441664369572614215221262) (lf 1117015860944044072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53332287348809) (lf 129749619933192) (lf 53332287348809) (lf 53332287348809)) (lf 16846250171) (lf 98966985670700)) (node (node (lf 11289920813158069854226) (lf 819754095744565300) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 942183) (lf 129749620293644) (lf 942183) (lf 942183)) (lf 3227925) (lf 1117015865977405536))) (node (node (node (lf 79187223900077411688054791) (lf 8043744270026546003992) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11953832472922519257092) (lf 122606686879756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16846250155) (lf 8707746001783609655338) (lf 16846250155) (lf 16846250155)) (lf 3424599)) (node (node (lf 12282159251) (lf 837768490630152232) (lf 12282159251) (lf 12282159251)) (node (lf 13893198023) (lf 129757338239032) (lf 13893198023) (lf 13893198023)) (node (lf 16980582645) (lf 9002920942854914785348) (lf 16980582645) (lf 16980582645)) (lf 107212584615960)) (node (node (lf 1315106070263562244) (lf 1008905279020367916) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 104576584825608357357961242) (lf 882803388063301640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980549869) (lf 98966985670702)) (node (node (lf 11363716797751741530132) (lf 8265105214304626065460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990819) (lf 945866977925742604) (lf 1990819) (lf 1990819)) (lf 3490079) (lf 83565971046424))) (node (node (node (lf 11476885643) (lf 837755296490520604) (lf 11476885643) (lf 11476885643)) (node (lf 8486466154191170060422) (lf 1004410478975811604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16913375466) (lf 1098976173398360114) (lf 16913375466) (lf 16913375466)) (lf 3514795)) (node (node (lf 10268885140) (lf 102259682132008) (lf 10268885140) (lf 10268885140)) (node (lf 14698602707) (lf 1099000917913403462) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 8707854105766852788298) (lf 16577880279) (lf 16577880279)) (lf 107212853018652)) (node (node (lf 57728185999399) (lf 109958679560236) (lf 57728185999399) (lf 57728185999399)) (node (lf 68725987057693) (lf 127550328864776) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577) (lf 1008913531129298998)) (node (node (lf 135252212498582) (lf 1135017065582264392) (lf 135252212498582) (lf 135252212498582)) (node (lf 16443613413) (lf 7748398204264028389396) (lf 16443613413) (lf 16443613413)) (lf 3359023) (lf 837753097467297816)))) (node (node (node (node (lf 1138821) (lf 8264952076524132401176) (lf 1138821) (lf 1138821)) (node (lf 16845856947) (lf 8265123247394833252438) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642341) (lf 1098959680724205588) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 12013723795) (lf 981870486714155036) (lf 12013723795) (lf 12013723795)) (node (lf 43435877294091) (lf 1004400584847409194) (lf 43435877294091) (lf 43435877294091)) (node (lf 1990771) (lf 107758045659192) (lf 1990771) (lf 1990771)) (lf 3506545)) (node (node (lf 10478164982626875817996) (lf 138546787221544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48934106587207) (lf 1099000919389798492) (lf 48934106587207) (lf 48934106587207)) (lf 2056315) (lf 117658683621416)) (node (node (lf 1351139264859291660) (lf 1135026961187029036) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1827023) (lf 93464394285068) (lf 1827023) (lf 1827023)) (lf 3457287) (lf 963883583041880142))) (node (node (node (lf 4630618117) (lf 900803495874592792) (lf 4630618117) (lf 4630618117)) (node (lf 516143) (lf 122607492284424) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 1062940778773020710) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 12147990677) (lf 113254932512808) (lf 12147990677) (lf 12147990677)) (node (lf 51132458688525) (lf 1044957721042681906) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 1062970465587003448) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 14899429526) (lf 1135043453861691432) (lf 14899429526) (lf 14899429526)) (node (lf 48934106505241) (lf 765703198936973320) (lf 48934106505241) (lf 48934106505241)) (lf 68727732084845) (lf 13086851116)) (node (node (lf 8929043885775664726162) (lf 8264979113515059462196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925349) (lf 945863679390810124) (lf 1925349) (lf 1925349)) (lf 3375385) (lf 1135043458626453624))) (node (node (node (lf 40133852209159) (lf 9298122867041077215256) (lf 40133852209159) (lf 40133852209159)) (node (lf 13490495621) (lf 122608834625548) (lf 13490495621) (lf 13490495621)) (node (lf 62129722712109) (lf 9002956957358282653738) (lf 62129722712109) (lf 62129722712109)) (lf 3391835)) (node (node (lf 14429905047) (lf 963869282075574312) (lf 14429905047) (lf 14429905047)) (node (lf 1695945) (lf 1004418178778546244) (lf 1695945) (lf 1695945)) (node (lf 16712114357) (lf 1062957271447437380) (lf 16712114357) (lf 16712114357)) (lf 878304192119652376)) (node (node (lf 56628003282983) (lf 100060658843692) (lf 56628003282983) (lf 56628003282983)) (node (lf 9224371956933029675162) (lf 107756703383560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056891) (lf 123158389325870)) (node (node (lf 16443154581) (lf 9150566944242804670516) (lf 16443154581) (lf 16443154581)) (node (lf 7852597349) (lf 1098989367538040844) (lf 7852597349) (lf 7852597349)) (lf 3227941) (lf 900803493189976088))) (node (node (node (lf 9887797112474035109892) (lf 963856087935942684) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 57729259987013) (lf 122605479329812) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 8560172053591711318066) (lf 7584211051) (lf 7584211051)) (lf 3228003)) (node (node (lf 1253524) (lf 102262098051112) (lf 1253524) (lf 1253524)) (node (lf 14832787653) (lf 1044957722653294666) (lf 14832787653) (lf 14832787653)) (node (lf 2039929) (lf 1062977062656868440) (lf 2039929) (lf 2039929)) (lf 878301993364799516)) (node (node (lf 7046766601) (lf 117653516156972) (lf 7046766601) (lf 7046766601)) (node (lf 123709890977949) (lf 1099005860212703240) (lf 123709890977949) (lf 123709890977949)) (lf 8658034785) (lf 963877535123947578)) (node (node (lf 66524279136309) (lf 9150566955237920948296) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 7305712375291212873748) (lf 1892455) (lf 1892455)) (lf 3162419) (lf 963853888912719896)))) (node (node (node (node (lf 1597575) (lf 7379517368183718068248) (lf 1597575) (lf 1597575)) (node (lf 1532085) (lf 9150593984532266614870) (lf 1532085) (lf 1532085)) (node (lf 66527500509225) (lf 9002812839971183280166) (lf 66527500509225) (lf 66527500509225)) (lf 3227973)) (node (node (lf 14161436819) (lf 9150512887853136592924) (lf 14161436819) (lf 14161436819)) (node (lf 99740291179273090748661770) (lf 1004413778987139114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896947) (lf 108857557303352) (lf 7986896947) (lf 7986896947)) (lf 3277173)) (node (node (lf 120956816408724) (lf 1008923970718318632) (lf 120956816408724) (lf 120956816408724)) (node (lf 103367511432038939215151126) (lf 81365202731016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8255135803) (lf 123158389325864)) (node (node (lf 11142328850567594852366) (lf 136347495825452) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12987084341976450695256) (lf 945853783786012684) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3293449) (lf 1008923977362178134))) (node (node (node (lf 13221666949) (lf 981868287690899480) (lf 13221666949) (lf 13221666949)) (node (lf 614467) (lf 122609103093768) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 891806189405798442) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 3691192343) (lf 7516553256) (lf 3691192343) (lf 3691192343)) (node (lf 59928551661581) (lf 122608834625592) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681444) (lf 7453376426261984362564) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3408255)) (node (node (lf 1368227) (lf 123151745138732) (lf 1368227) (lf 1368227)) (node (lf 66526963769369) (lf 91265370996744) (lf 66526963769369) (lf 66526963769369)) (lf 14020102025499227619420) (lf 119857706909740)) (node (node (lf 31339638579221) (lf 900818889037381684) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 1062957271447273484) (lf 1925351) (lf 1925351)) (lf 3375389) (lf 6715317487938654404632))) (node (node (node (lf 79791760605869319544422404) (lf 1008889886931681304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 47834057990151) (lf 122610311200780) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722466349) (lf 882803388063350834) (lf 62129722466349) (lf 62129722466349)) (lf 3539291)) (node (node (lf 31337759285257) (lf 1116991671687872552) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728595) (lf 1062972120760156228) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 8707773038774536716358) (lf 8121147507) (lf 8121147507)) (lf 963859940656201752)) (node (node (lf 126456052375714) (lf 1116992771199516716) (lf 126456052375714) (lf 126456052375714)) (node (lf 53332555817037) (lf 120952453529608) (lf 53332555817037) (lf 53332555817037)) (lf 974959) (lf 107214463926324)) (node (node (lf 65424633258023) (lf 1116991671688364084) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 129749620555788) (lf 7315693637) (lf 7315693637)) (lf 3162407) (lf 981868287690604568))) (node (node (node (lf 9887797121271134789636) (lf 1116978477548240924) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 57729259986953) (lf 1099000914557960212) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 7748524321546269409330) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 3959644179) (lf 963880277192015912) (lf 3959644179) (lf 3959644179)) (node (lf 14161584277) (lf 1004423677276291154) (lf 14161584277) (lf 14161584277)) (node (lf 66528305946681) (lf 9003074085033454960744) (lf 66528305946681) (lf 66528305946681)) (lf 981891931620196380)) (node (node (lf 10994736874783114616842) (lf 136347495530540) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15101304989) (lf 882786895388639244) (lf 15101304989) (lf 15101304989)) (lf 3195139) (lf 109964249628744)) (node (node (lf 31339638497305) (lf 981902372551442508) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986798631) (lf 81369766494228) (lf 7986798631) (lf 7986798631)) (lf 3359031) (lf 1116976278525018136))))) (node (node (node (node (node (lf 90117) (lf 6715425574329711493144) (lf 90117) (lf 90117)) (node (lf 1531963) (lf 1135026961187029068) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 7748515297854340235284) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 3422724115) (lf 1008892084880769052) (lf 3422724115) (lf 3422724115)) (node (lf 13490512069) (lf 1004411579695415334) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186217) (lf 990889780731117618) (lf 70926084186217) (lf 70926084186217)) (lf 3244397)) (node (node (lf 14698373275) (lf 1135017065582231592) (lf 14698373275) (lf 14698373275)) (node (lf 16443285653) (lf 127550328864831) (lf 16443285653) (lf 16443285653)) (lf 113643749955258445145505848) (lf 4496654376)) (node (node (lf 128654337392778) (lf 1135020364117164076) (lf 128654337392778) (lf 128654337392778)) (node (lf 794719) (lf 1062930883167813644) (lf 794719) (lf 794719)) (lf 3285391) (lf 113262784528460))) (node (node (node (lf 7158066364012550996100) (lf 9150404799263056248856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482909) (lf 14965792776) (lf 1482909) (lf 1482909)) (node (lf 136904835899593) (lf 990883183661088806) (lf 136904835899593) (lf 136904835899593)) (lf 3211591)) (node (node (lf 10182836929063844724740) (lf 1116978477548830748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 981897982089117834) (lf 1062972119015325738) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 115454627168312) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 221199) (lf 119854284357672) (lf 221199) (lf 221199)) (node (lf 1108007568553951382) (lf 108856348868616) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739) (lf 138551552344104)) (node (node (lf 63225610018867) (lf 7379517383576880857140) (lf 63225610018867) (lf 63225610018867)) (node (lf 843877) (lf 115454224302092) (lf 843877) (lf 843877)) (lf 3326221) (lf 1117012567442522202))) (node (node (node (lf 2617368583) (lf 8265069170114444247064) (lf 2617368583) (lf 2617368583)) (node (lf 1728707) (lf 129757338238984) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1098971775351849002) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 10268893319) (lf 123151745138728) (lf 10268893319) (lf 10268893319)) (node (lf 43435743043599) (lf 14965997624) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 909834882774548548) (lf 16712114419) (lf 16712114419)) (lf 878287699444989976)) (node (node (lf 6778429481) (lf 900818886352863276) (lf 6778429481) (lf 6778429481)) (node (lf 67626206978123) (lf 93464394285064) (lf 67626206978123) (lf 67626206978123)) (lf 16980599029) (lf 13087146028)) (node (node (lf 3825639445) (lf 1135006070465986612) (lf 3825639445) (lf 3825639445)) (node (lf 1925315) (lf 1044943972181000204) (lf 1925315) (lf 1925315)) (lf 3522845) (lf 8264843990133075312664))) (node (node (node (lf 5033271307) (lf 85764994301980) (lf 5033271307) (lf 5033271307)) (node (lf 8486466157489772093634) (lf 1004396185324437524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554371817700) (lf 990889780730855474) (lf 138554371817700) (lf 138554371817700)) (lf 3440993)) (node (node (lf 84628054144109948558278664) (lf 100063074762792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12470404365078690807826) (lf 1004423676470984774) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 8707809069770579001418) (lf 16712130791) (lf 16712130791)) (lf 1116999920173121560)) (node (node (lf 2751782921) (lf 963880277192015916) (lf 2751782921) (lf 2751782921)) (node (lf 68725718605853) (lf 1062957271447273480) (lf 68725718605853) (lf 68725718605853)) (lf 2023663) (lf 900827140072210486)) (node (node (lf 100617260679318) (lf 1008916274136842312) (lf 100617260679318) (lf 100617260679318)) (node (lf 15906709733) (lf 747678905762365460) (lf 15906709733) (lf 15906709733)) (lf 3309867) (lf 83565971079192)))) (node (node (node (node (lf 155659) (lf 7600869289869380583448) (lf 155659) (lf 155659)) (node (lf 11585104751532957843482) (lf 136347495825484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577781927) (lf 8707773011286746021908) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 10403094675) (lf 9150485866255372320796) (lf 10403094675) (lf 10403094675)) (node (lf 127556839325892) (lf 1004423674323501094) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657395039200723052) (lf 891820483057057848) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3441009)) (node (node (lf 10477894764999764770828) (lf 123151745384488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 134154513055892) (lf 134155384815704) (lf 134154513055892) (lf 134154513055892)) (lf 16712122612) (lf 109955995164712)) (node (node (lf 7315234859) (lf 1135024762163740716) (lf 7315234859) (lf 7315234859)) (node (lf 1843423) (lf 882798990016725004) (lf 1843423) (lf 1843423)) (lf 3350935) (lf 13087146060))) (node (node (node (lf 4630585349) (lf 7896107267041817853976) (lf 4630585349) (lf 4630585349)) (node (lf 138550948823196) (lf 14965374984) (lf 138550948823196) (lf 138550948823196)) (node (lf 1117020816129425608) (lf 7305793449980110340134) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443)) (node (node (lf 10537345173) (lf 102258474057768) (lf 10537345173) (lf 10537345173)) (node (lf 59928551710789) (lf 1004411580500721714) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 129749620555832) (lf 16577880275) (lf 16577880275)) (lf 3375485)) (node (node (lf 1269911) (lf 1135030259721961512) (lf 1269911) (lf 1269911)) (node (lf 66526963769431) (lf 81367618715656) (lf 66526963769431) (lf 66526963769431)) (lf 16846119099) (lf 107214463729708)) (node (node (lf 11289920815357093109778) (lf 9150404814656219037748) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 942187) (lf 134148203675660) (lf 942187) (lf 942187)) (lf 3277077) (lf 1135030264486920288))) (node (node (node (lf 11208417415) (lf 8265105198911463276568) (lf 11208417415) (lf 11208417415)) (node (lf 97926681079912863791333380) (lf 122607492284428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 8707755008982864412714) (lf 15772246187) (lf 15772246187)) (lf 3211609)) (node (node (lf 14429642899) (lf 900818886352863272) (lf 14429642899) (lf 14429642899)) (node (lf 16040714439) (lf 134155384815672) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028021) (lf 8707809066472044118084) (lf 139104933028021) (lf 139104933028021)) (lf 107212584632344)) (node (node (lf 1315106070263595012) (lf 98963563118636) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 104576584825608357357895706) (lf 891810587452260360) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980549853) (lf 109964249595950)) (node (node (lf 12148170901) (lf 963869283820683316) (lf 12148170901) (lf 12148170901)) (node (lf 8929278100447367282850) (lf 111056580591628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847) (lf 810731499300388888))) (node (node (node (lf 13624500363) (lf 900805692213231644) (lf 13624500363) (lf 13624500363)) (node (lf 8486466157489704943750) (lf 1004411578487455764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371817700) (lf 7305793456577180106802) (lf 138554371817700) (lf 138554371817700)) (lf 3539297)) (node (node (lf 10268885140) (lf 963872580610506792) (lf 10268885140) (lf 10268885140)) (node (lf 16309215443) (lf 1004418179181199434) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 9003074068540780544074) (lf 16577781975) (lf 16577781975)) (lf 89620667007004)) (node (node (lf 57727112241161) (lf 1117002666804314156) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725718491165) (lf 129749620555784) (lf 68725718491165) (lf 68725718491165)) (lf 8658067569) (lf 1116999922186387510)) (node (node (lf 1107986125593821334) (lf 9150512912042392404040) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906676933) (lf 765693306419363860) (lf 15906676933) (lf 15906676933)) (lf 3457327) (lf 900803493190008856)))) (node (node (node (node (lf 1597573) (lf 810731503327019032) (lf 1597573) (lf 1597573)) (node (lf 12550758555) (lf 9150566962934502342742) (lf 12550758555) (lf 12550758555)) (node (lf 66528037642313) (lf 8707908119275567382548) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 14161207443) (lf 1008892084881031196) (lf 14161207443) (lf 14161207443)) (node (lf 58829979639883) (lf 122606955462698) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 1044942872669356088) (lf 7852679251) (lf 7852679251)) (lf 3539313)) (node (node (lf 10478164980977407000588) (lf 1008919572671741992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 65426915254355) (lf 1062977070374420584) (lf 65426915254355) (lf 65426915254355)) (lf 8389615707) (lf 117660831105064)) (node (node (lf 25841409253391) (lf 123152819290156) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843297) (lf 97860293378060) (lf 1843297) (lf 1843297)) (lf 3178761) (lf 1008919579315667022))) (node (node (node (lf 172037) (lf 9150485864056349065240) (lf 172037) (lf 172037)) (node (lf 1597507) (lf 14965735432) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 801734195918815274) (lf 7315742795) (lf 7315742795)) (lf 3490125)) (node (node (lf 6641530511650192507012) (lf 117653515894824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 59928551710733) (lf 1062972119552196658) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 1062977062656868408) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 2214830105) (lf 109955994992684) (lf 2214830105) (lf 2214830105)) (node (lf 66526426882073) (lf 801731996492808200) (lf 66526426882073) (lf 66526426882073)) (lf 68727329366109) (lf 113260637044780)) (node (node (lf 8929061900174174208146) (lf 9150422829054728552500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990885) (lf 107758045659148) (lf 1990885) (lf 1990885)) (lf 3408153) (lf 702645107438092312))) (node (node (node (lf 40134926082057) (lf 8265123213309972791320) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026930679425286276) (lf 122609103093772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 1062942977796276266) (lf 68727060930661) (lf 68727060930661)) (lf 3440987)) (node (node (lf 7896026202252887867526) (lf 981883680853491752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1843407) (lf 122608700555332) (lf 1843407) (lf 1843407)) (node (lf 16980549813) (lf 8707854102468317904964) (lf 16980549813) (lf 16980549813)) (lf 89620398833688)) (node (node (lf 10847144907794660253702) (lf 963870381587218476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 9224371956933029609626) (lf 108856349229064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056879) (lf 10939662382)) (node (node (lf 134152566751380) (lf 1008905280094470196) (lf 134152566751380) (lf 134152566751380)) (node (lf 7047258181) (lf 1062964968028782604) (lf 7047258181) (lf 7047258181)) (lf 3260709) (lf 83567984312344))) (node (node (node (lf 9887797121270128132100) (lf 981870486713860124) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 40136939708425) (lf 1004423673115541524) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 8707746006181656166450) (lf 7584211047) (lf 7584211047)) (lf 3309923)) (node (node (lf 1269787) (lf 1116994970222805032) (lf 1269787) (lf 1269787)) (node (lf 16443482323) (lf 1062972121162809418) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122665) (lf 1099005860212703320) (lf 70926621122665) (lf 70926621122665)) (lf 900827138327379996)) (node (node (lf 1400875) (lf 119852807847980) (lf 1400875) (lf 1400875)) (node (lf 16980353243) (lf 1099008059235991560) (lf 16980353243) (lf 16980353243)) (lf 8657969249) (lf 1008913531397734458)) (node (node (lf 31339772715033) (lf 9150593976835685220424) (lf 31339772715033) (lf 31339772715033)) (node (lf 7449944167) (lf 7748434233061047418900) (lf 7449944167) (lf 7449944167)) (lf 3309875) (lf 981868287690637336)))) (node (node (node (node (lf 1204363) (lf 819738700165857304) (lf 1204363) (lf 1204363)) (node (lf 1532061) (lf 1117010363386036310) (lf 1532061) (lf 1532061)) (node (lf 108807751488355205487820872) (lf 882796790993584166) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260741)) (node (node (lf 1220629) (lf 8043744272225569259548) (lf 1220629) (lf 1220629)) (node (lf 99740291233316286277107722) (lf 1004418177033715754) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255332435) (lf 1062958370958917688) (lf 8255332435) (lf 8255332435)) (lf 3309941)) (node (node (lf 270363) (lf 117655261069352) (lf 270363) (lf 270363)) (node (lf 103367511432038939215052822) (lf 91262015340552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980599027) (lf 10939662376)) (node (node (lf 11142328850567594819598) (lf 963869282075574318) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 106390194929471084095537184) (lf 1098976173398310924) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326217) (lf 117660831318102))) (node (node (node (lf 1105927) (lf 1008889885857775640) (lf 1105927) (lf 1105927)) (node (lf 680003) (lf 122609640030216) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 945849385739550762) (lf 16040960235) (lf 16040960235)) (lf 3490127)) (node (node (lf 5838675991) (lf 136347495268392) (lf 5838675991) (lf 5838675991)) (node (lf 59929625468941) (lf 122609103093816) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724918087124272316468) (lf 891820484265033796) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3473791)) (node (node (lf 1400995) (lf 7516569644) (lf 1400995) (lf 1400995)) (node (lf 66526426767385) (lf 1044926379994693640) (lf 66526426767385) (lf 66526426767385)) (lf 14020102025499227553884) (lf 123156241842220)) (node (node (lf 64325255864371) (lf 9150485879449511854132) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 1098986069003108364) (lf 1990887) (lf 1990887)) (lf 3391773) (lf 7379400274593406222360))) (node (node (node (lf 9740205152083657170950) (lf 9150593950447406153752) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 98531217821735768226848834) (lf 127558314950668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792233005) (lf 891810587452309554) (lf 68726792233005) (lf 68726792233005)) (lf 3277149)) (node (node (lf 48929945329673) (lf 1135006070465789992) (lf 48929945329673) (lf 48929945329673)) (node (lf 63228026216531) (lf 1099000917779185732) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 9002920943954426413126) (lf 8121147479) (lf 8121147479)) (lf 963877532842246168)) (node (node (lf 126455045701766) (lf 1135007169977434156) (lf 126455045701766) (lf 126455045701766)) (node (lf 68725987057755) (lf 127550328602632) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950) (lf 963877534721294388)) (node (node (lf 93696104730989123407855654) (lf 9298276004821570879540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 893029) (lf 134148203937804) (lf 893029) (lf 893029)) (lf 3309863) (lf 1008889885857480728))) (node (node (node (lf 5301723147) (lf 900805692213264412) (lf 5301723147) (lf 5301723147)) (node (lf 57730333745221) (lf 1004396186532397094) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943823) (lf 9002902918560800620594) (lf 16040943823) (lf 16040943823)) (lf 3260777)) (node (node (lf 3959644171) (lf 981894675969933352) (lf 3959644171) (lf 3959644171)) (node (lf 16443400341) (lf 1044957723190165586) (lf 16443400341) (lf 16443400341)) (lf 66527500640313) (lf 1008913529384468508)) (node (node (lf 10994736881380184383498) (lf 138546787221548) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 139103322218653) (lf 891794094777597964) (lf 139103322218653) (lf 139103322218653)) (lf 3219847) (lf 927851487487967304)) (node (node (lf 66524279119913) (lf 1008923970718318668) (lf 66524279119913) (lf 66524279119913)) (node (lf 6912794663) (lf 1044916484390191124) (lf 6912794663) (lf 6912794663)) (lf 3408183) (lf 1134990677302935576))))) (node (node (node (node (node (lf 155653) (lf 6862999526919656341528) (lf 155653) (lf 155653)) (node (lf 11584834533905444192282) (lf 123152819290188) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16040911047) (lf 8707745989688981749780) (lf 16040911047) (lf 16040911047)) (lf 3178809)) (node (node (lf 5570207763) (lf 810733699934355484) (lf 5570207763) (lf 5570207763)) (node (lf 128106595147973) (lf 1004413778718703654) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323242088) (lf 1062947375842787378) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 113254932774952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 134155184259268) (lf 127550328922200) (lf 134155184259268) (lf 134155184259268)) (lf 136905775554793) (lf 10939121704)) (node (node (lf 1053944578863022218) (lf 1008923970718318636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778331) (lf 91263223513100) (lf 778331) (lf 778331)) (lf 3293443) (lf 117660831105100))) (node (node (node (lf 872488965) (lf 9297978751853001097240) (lf 872488965) (lf 872488965)) (node (lf 2072757) (lf 122605479125012) (lf 2072757) (lf 2072757)) (node (lf 1117020816129425608) (lf 1044926379994841126) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260743)) (node (node (lf 10182836931262867980292) (lf 3087368232) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1053955576127045770) (lf 1099000916034355242) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 1062964968028782648) (lf 16846332147) (lf 16846332147)) (lf 3506553)) (node (node (lf 778267) (lf 1117012562409111592) (lf 778267) (lf 778267)) (node (lf 1108007568553853078) (lf 5905678344) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315707) (lf 10939121708)) (node (node (lf 32439150206995) (lf 7896026217641687826484) (lf 32439150206995) (lf 32439150206995)) (node (lf 942181) (lf 5906038796) (lf 942181) (lf 942181)) (lf 3178773) (lf 1135026965952036954))) (node (node (node (lf 4764852231) (lf 9150512885654113337368) (lf 4764852231) (lf 4764852231)) (node (lf 1613893) (lf 134155384815624) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 7305793452179133595690) (lf 16040943787) (lf 16040943787)) (lf 3342675)) (node (node (lf 12282175639) (lf 136347495284776) (lf 12282175639) (lf 12282175639)) (node (lf 12322920488879339945998) (lf 122610311200824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641320629) (lf 8117477227315245695044) (lf 136905641320629) (lf 136905641320629)) (lf 89620398538776)) (node (node (lf 6778429485) (lf 98961147199532) (lf 6778429485) (lf 6778429485)) (node (lf 51133398212635) (lf 1062942977795899400) (lf 51133398212635) (lf 51133398212635)) (lf 16980599021) (lf 136350381572140)) (node (node (lf 7852204085) (lf 9150512901047276126260) (lf 7852204085) (lf 7852204085)) (node (lf 1925283) (lf 1062958370958917644) (lf 1925283) (lf 1925283)) (lf 3359007) (lf 9297861658262689251352))) (node (node (node (lf 2885804043) (lf 810733698323644444) (lf 2885804043) (lf 2885804043)) (node (lf 7896134315035445444742) (lf 1004400583371014164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554371817700) (lf 1044932977064607794) (lf 138554371817700) (lf 138554371817700)) (lf 3473761)) (node (node (lf 84628054252200188107210772) (lf 1116992771199516712) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12470512451469747699730) (lf 1044957722384859206) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 9002956974950468698186) (lf 16712130775) (lf 16712130775)) (lf 1135014318682636312)) (node (node (lf 7046766631) (lf 981894675969933356) (lf 7046766631) (lf 7046766631)) (node (lf 68725987057741) (lf 108857557303304) (lf 68725987057741) (lf 68725987057741)) (lf 2023647) (lf 107214598144054)) (node (node (lf 135252212596902) (lf 109958679593032) (lf 135252212596902) (lf 135252212596902)) (node (lf 16443580645) (lf 6567806583544469602324) (lf 16443580645) (lf 16443580645)) (lf 3326251) (lf 810731499300421656)))) (node (node (node (node (lf 9518817189505810874372) (lf 7896017195049270280216) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12550824107) (lf 9150548944137946316878) (lf 12550824107) (lf 12550824107)) (node (lf 15503777959) (lf 1044916484390453268) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 12013707411) (lf 927827290380402716) (lf 12013707411) (lf 12013707411)) (node (lf 1663051) (lf 1062972118746890278) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 909834881834975288) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393)) (node (node (lf 85837127537679366701088780) (lf 7516815400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 134155184144532) (lf 1044957723861254236) (lf 134155184144532) (lf 134155184144532)) (lf 16712122600) (lf 109964249595944)) (node (node (lf 59926403964941) (lf 1008926169741606956) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827035) (lf 891806189405683724) (lf 1827035) (lf 1827035)) (lf 3416479) (lf 136352529055820))) (node (node (node (lf 1409392645) (lf 8043681219631762702360) (lf 1409392645) (lf 1409392645)) (node (lf 516155) (lf 122605478772744) (lf 516155) (lf 516155)) (node (lf 136355080093896) (lf 7453367402570055188518) (lf 136355080093896) (lf 136355080093896)) (lf 3260747)) (node (node (lf 10268876933) (lf 109955994976296) (lf 10268876933) (lf 10268876933)) (node (lf 42336231399437) (lf 1004413779524010034) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 134148203937848) (lf 16577880243) (lf 16577880243)) (lf 3391869)) (node (node (lf 1826971) (lf 136347495825448) (lf 1826971) (lf 1826971)) (node (lf 53332287348761) (lf 1044916484389896200) (lf 53332287348761) (lf 53332287348761)) (lf 9298289549712696230074) (lf 100066497314860)) (node (node (lf 6863008549520194945170) (lf 9297978767246163886132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13060808272824844976194) (lf 891820483057057804) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3293461) (lf 136352529055856))) (node (node (node (lf 13355901063) (lf 963853890657894424) (lf 13355901063) (lf 13355901063)) (node (lf 11953940559313576148996) (lf 14965735436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 9002902914162754109482) (lf 1941613) (lf 1941613)) (lf 3277145)) (node (node (lf 12282159239) (lf 98961147199528) (lf 12282159239) (lf 12282159239)) (node (lf 1071978770998051014) (lf 1004411581708681284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114405) (lf 9002956971651933814852) (lf 16712114405) (lf 16712114405)) (lf 878300893584719896)) (node (node (lf 1368103) (lf 1116991671687872556) (lf 1368103) (lf 1368103)) (node (lf 9224371956933029675210) (lf 97862440861704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980484317) (lf 13086851118)) (node (node (lf 16443154611) (lf 9298122882434240004148) (lf 16443154611) (lf 16443154611)) (node (lf 1876069) (lf 990902974870536204) (lf 1876069) (lf 1876069)) (lf 3178789) (lf 819738698689347608))) (node (node (node (lf 111062084173963) (lf 85767007567900) (lf 111062084173963) (lf 111062084173963)) (node (lf 1646665) (lf 1004413777510744084) (lf 1646665) (lf 1646665)) (node (lf 16913375460) (lf 7453367409167124955186) (lf 16913375460) (lf 16913375460)) (lf 3162467)) (node (node (lf 10268885140) (lf 981886979388424232) (lf 10268885140) (lf 10268885140)) (node (lf 14430134419) (lf 122609103208522) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1062964968028831826) (lf 16577650871) (lf 16577650871)) (lf 107212853067804)) (node (node (lf 3825541129) (lf 1135017065582231596) (lf 3825541129) (lf 3825541129)) (node (lf 12839366271999406604316) (lf 134148203937800) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8658067553) (lf 1135014320695902262)) (node (node (lf 31339772813353) (lf 8265105225299742343240) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547845) (lf 801722101290909716) (lf 16443547845) (lf 16443547845)) (lf 3506479) (lf 83567984345112)))) (node (node (node (node (lf 1138823) (lf 9150395792063801491480) (lf 1138823) (lf 1138823)) (node (lf 16845856939) (lf 9298140915524447191126) (lf 16845856939) (lf 16845856939)) (node (lf 66528037642281) (lf 765703199876530214) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 12013756563) (lf 1116978477548535836) (lf 12013756563) (lf 12013756563)) (node (lf 50033081278475) (lf 1004410480452206634) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 1062957271447273528) (lf 7852679219) (lf 7852679219)) (lf 3539315)) (node (node (lf 10478164982626875768844) (lf 1117005965339246632) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 65426915254343) (lf 1099005867393450088) (lf 65426915254343) (lf 65426915254343)) (lf 8389615675) (lf 123156241842216)) (node (node (lf 61026049810471) (lf 1117015860944044076) (lf 61026049810471) (lf 61026049810471)) (node (lf 70925010313305) (lf 882803388063301644) (lf 70925010313305) (lf 70925010313305)) (lf 3211529) (lf 1117005970372755534))) (node (node (node (lf 4630683653) (lf 9298059816646293913624) (lf 4630683653) (lf 4630683653)) (node (lf 565315) (lf 122608700391432) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 7748434245155675324458) (lf 7315742763) (lf 7315742763)) (lf 3359055)) (node (node (lf 1237015) (lf 119852807585832) (lf 1237015) (lf 1237015)) (node (lf 59929625468997) (lf 1099000916571226162) (lf 59929625468997) (lf 59929625468997)) (node (lf 2007157) (lf 1099005860212703288) (lf 2007157) (lf 2007157)) (lf 3359103)) (node (node (lf 6509830173) (lf 5100650540) (lf 6509830173) (lf 6509830173)) (node (lf 66526963769417) (lf 91263223513096) (lf 66526963769417) (lf 66526963769417)) (lf 114852675792889672658419804) (lf 117658683621420)) (node (node (lf 1482805) (lf 7896107282434980642868) (lf 1482805) (lf 1482805)) (node (lf 1876163) (lf 990899676335603724) (lf 1876163) (lf 1876163)) (lf 3424537) (lf 702645107706527768))) (node (node (node (lf 9740205143286557491204) (lf 9150566928849641881624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1630279) (lf 122609640030220) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 1098971775352111146) (lf 68727060930637) (lf 68727060930637)) (lf 3473755)) (node (node (lf 1253401) (lf 1008905279020367912) (lf 1253401) (lf 1253401)) (node (lf 1843401) (lf 1004423676336767044) (lf 1843401) (lf 1843401)) (node (lf 9298276040563618513076) (lf 8707908145663846449220) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107212584878104)) (node (node (lf 10847144912192706764806) (lf 1008906378532012076) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9224371956382669815962) (lf 111055640920072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007735) (lf 136352529055790)) (node (node (lf 1499191) (lf 9150593965840568942644) (lf 1499191) (lf 1499191)) (node (lf 860261) (lf 1098993765584617484) (lf 860261) (lf 860261)) (lf 3309861) (lf 927825091356852248))) (node (node (node (lf 9887797121271134789642) (lf 1008892084880736284) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 57730333745223) (lf 1044957719029415956) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 9002893911361545863218) (lf 7584211023) (lf 7584211023)) (lf 3342691)) (node (node (lf 3959660571) (lf 109956263641128) (lf 3959660571) (lf 3959660571)) (node (lf 14832787605) (lf 1099000918181838922) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077785) (lf 1099008059235991640) (lf 66528306077785) (lf 66528306077785)) (lf 107212853313564)) (node (node (lf 32438747504683) (lf 123151745384492) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832853149) (lf 801722100888010764) (lf 14832853149) (lf 14832853149)) (lf 3162371) (lf 1116999922454822970)) (node (node (lf 66524279136297) (lf 1135017065582559304) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274567) (lf 801722103438393364) (lf 7047274567) (lf 7047274567)) (lf 3375413) (lf 1008889885857513496)))) (node (node (node (node (lf 1335435) (lf 7896026202248525037592) (lf 1335435) (lf 1335435)) (node (lf 2072763) (lf 9150593986731289870426) (lf 2072763) (lf 2072763)) (node (lf 108807456308923179341512744) (lf 909818389160460326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)) (node (node (lf 29139004497941) (lf 8265105201110486532124) (lf 29139004497941) (lf 29139004497941)) (node (lf 120410416439435) (lf 122606955724842) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 945866977925742648) (lf 8255332403) (lf 8255332403)) (lf 3252619)) (node (node (lf 270351) (lf 1117010363385823272) (lf 270351) (lf 270351)) (node (lf 135804116066455) (lf 93461307031560) (lf 135804116066455) (lf 135804116066455)) (lf 16980599019) (lf 136347495456808)) (node (node (lf 1466419) (lf 1008905279020367918) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 107756703383564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178765) (lf 1117010368419266646))) (node (node (node (lf 1006706695) (lf 1116976278525280280) (lf 1006706695) (lf 1006706695)) (node (lf 1614019) (lf 14965997576) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 93464394399786) (lf 16846266603) (lf 16846266603)) (lf 3539279)) (node (node (lf 3691175955) (lf 138546786959400) (lf 3691175955) (lf 3691175955)) (node (lf 12249124504285601153036) (lf 122609640030264) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13724936101522781798452) (lf 8707755023276515573828) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506559)) (node (node (lf 1466531) (lf 136347495284780) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438467608) (lf 1062940778772611080) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14020102025498824900700) (lf 123151745310764)) (node (node (lf 3557187605) (lf 981883680853688372) (lf 3557187605) (lf 3557187605)) (node (lf 1892547) (lf 909835981346619404) (lf 1892547) (lf 1892547)) (lf 3440925) (lf 702645109854011416))) (node (node (node (lf 9740205152083657170948) (lf 9298167903037351002136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 98531217785703672605851654) (lf 129757338238988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630630988) (lf 909824986230226994) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3318163)) (node (node (lf 48932092846101) (lf 900819985864507432) (lf 48932092846101) (lf 48932092846101)) (node (lf 50033618214931) (lf 1004413780866187334) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 1044943972181147718) (lf 8121147447) (lf 8121147447)) (lf 981891931351760920)) (node (node (lf 1035927981061849222) (lf 1008908577555300396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332555816989) (lf 129749620293640) (lf 53332555816989) (lf 53332555816989)) (lf 2056439) (lf 981891933230809140)) (node (node (lf 93696104730989123407855638) (lf 7896107283534492270646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 1062970465587003404) (lf 7852564549) (lf 7852564549)) (lf 3326247) (lf 83570400231448))) (node (node (node (lf 5301723143) (lf 85767007600668) (lf 5301723143) (lf 5301723143)) (node (lf 48933166948361) (lf 1004400584578973734) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 9002920932959310135346) (lf 16040911055) (lf 16040911055)) (lf 3309929)) (node (node (lf 6107389979) (lf 1008916274136809512) (lf 6107389979) (lf 6107389979)) (node (lf 16443482309) (lf 1062972121699680338) (lf 16443482309) (lf 16443482309)) (lf 113643749955258445950943320) (lf 1116999920441557020)) (node (node (lf 129205167022219) (lf 963883575726948396) (lf 129205167022219) (lf 129205167022219)) (node (lf 16980353181) (lf 909808493555515404) (lf 16980353181) (lf 16980353181)) (lf 3227907) (lf 981894683016511560)) (node (node (lf 66524279119897) (lf 1117010363385823308) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040927463) (lf 1062930883168108564) (lf 16040927463) (lf 16040927463)) (lf 3424567) (lf 810731499300438040))))) (node (node (node (node (node (lf 90119) (lf 7379508360984463310872) (lf 90119) (lf 90119)) (node (lf 11585104751532957909034) (lf 1117015860944044108) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040911015) (lf 7453376399873705295892) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 5570453523) (lf 7896017197248293535772) (lf 5570453523) (lf 5570453523)) (node (lf 15638012103) (lf 1004418176765280294) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 1098976173398622258) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375473)) (node (node (lf 1286173) (lf 117653516156968) (lf 1286173) (lf 1286173)) (node (lf 120960373522580) (lf 127558314950744) (lf 120960373522580) (lf 120960373522580)) (lf 136905708437736) (lf 98966985670696)) (node (node (lf 1053944578863022218) (lf 117655261069356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778327) (lf 1044926379994693644) (lf 778327) (lf 778327)) (lf 3318163) (lf 119859854393420))) (node (node (node (lf 1409359877) (lf 900803493458673688) (lf 1409359877) (lf 1409359877)) (node (lf 2072733) (lf 122608700391487) (lf 2072733) (lf 2072733)) (node (lf 136355080093924) (lf 1062940778772758566) (lf 136355080093924) (lf 136355080093924)) (lf 3293511)) (node (node (lf 10182836931263069331460) (lf 98959536521256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8634058124478159274122) (lf 122607492333618) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 120952453791800) (lf 16443662547) (lf 16443662547)) (lf 3187075)) (node (node (lf 778263) (lf 123152819290152) (lf 778263) (lf 778263)) (node (lf 9076798001593970114710) (lf 127550328242184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203) (lf 13086605356)) (node (node (lf 63225878454323) (lf 8264961099116549947444) (lf 63225878454323) (lf 63225878454323)) (node (lf 876647) (lf 127550328602636) (lf 876647) (lf 876647)) (lf 3195157) (lf 123158389456992))) (node (node (node (lf 4765048839) (lf 9298086838244058185752) (lf 4765048839) (lf 4765048839)) (node (lf 11953940561512800755778) (lf 122605478772748) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16846250187) (lf 7748515309948968140842) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 14429659287) (lf 819754091852234792) (lf 14429659287) (lf 14429659287)) (node (lf 12322920488879339913230) (lf 127558314950712) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 8707773037675025088580) (lf 16980549875) (lf 16980549875)) (lf 89620398571544)) (node (node (lf 1315106069726691332) (lf 963869282075574316) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 104575551798932480008470554) (lf 97860293378056) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139104664527069) (lf 138549404860460)) (node (node (lf 7852171285) (lf 8043744285419708792884) (lf 7852171285) (lf 7852171285)) (node (lf 1990851) (lf 1098987168514752524) (lf 1990851) (lf 1990851)) (lf 3408159) (lf 83565836828696))) (node (node (node (lf 5033517067) (lf 819740897712603164) (lf 5033517067) (lf 5033517067)) (node (lf 8486430125394151096454) (lf 122605479067668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906717924) (lf 1062947375842525234) (lf 15906717924) (lf 15906717924)) (lf 3490145)) (node (node (lf 84628054252200188107210760) (lf 1135007169977434152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12470512453668770955282) (lf 1062972120894373958) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 1062960569982320714) (lf 16712130743) (lf 16712130743)) (lf 89620666974236)) (node (node (lf 31338833174537) (lf 1008916274136809516) (lf 31338833174537) (lf 31338833174537)) (node (lf 53332555702301) (lf 1062958370958917640) (lf 53332555702301) (lf 53332555702301)) (lf 137455464202462) (lf 963877534855512118)) (node (node (lf 135252212596886) (lf 1117002666804346952) (lf 135252212596886) (lf 135252212596886)) (node (lf 15638241477) (lf 7305676346494193844244) (lf 15638241477) (lf 15638241477)) (lf 3391789) (lf 819738698689380376)))) (node (node (node (node (lf 1106053) (lf 8043591147639215128600) (lf 1106053) (lf 1106053)) (node (lf 12550824091) (lf 9150593980134220103758) (lf 12550824091) (lf 12550824091)) (node (lf 1908841) (lf 1062930883168370708) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 14161191059) (lf 963856087936237596) (lf 14161191059) (lf 14161191059)) (node (lf 50033081294923) (lf 1099000915765919782) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706664) (lf 945863679390810168) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 136347495530536) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1761367) (lf 1062972122370768988) (lf 1761367) (lf 1761367)) (lf 16712106216) (lf 10939367464)) (node (node (lf 7315234829) (lf 1117012562409111596) (lf 7315234829) (lf 7315234829)) (node (lf 1827031) (lf 945849385739436044) (lf 1827031) (lf 1827031)) (lf 3383707) (lf 138551552344140))) (node (node (node (lf 106501) (lf 8265042148516679974936) (lf 106501) (lf 106501)) (node (lf 516151) (lf 122606686879752) (lf 516151) (lf 516151)) (node (lf 136355080077512) (lf 1044926379995103270) (lf 136355080077512) (lf 136355080077512)) (lf 3293515)) (node (node (lf 12147957909) (lf 5100634152) (lf 12147957909) (lf 12147957909)) (node (lf 59929625469003) (lf 1004423675128807474) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 1044956066809086008) (lf 16846315731) (lf 16846315731)) (lf 3416479)) (node (node (lf 1826967) (lf 138546787516456) (lf 1826967) (lf 1826967)) (node (lf 66526426882121) (lf 1062930883167813640) (lf 66526426882121) (lf 66526426882121)) (lf 2072701) (lf 102265520603180)) (node (node (lf 8929061901273753084066) (lf 7896044232040197341236) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1892581) (lf 909834881834975244) (lf 1892581) (lf 1892581)) (lf 3326229) (lf 138551552344176))) (node (node (node (lf 13356032135) (lf 9150548914451132366872) (lf 13356032135) (lf 13356032135)) (node (lf 11953940561512599404548) (lf 122608700391436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930667) (lf 8707809052178392956970) (lf 68727060930667) (lf 68727060930667)) (lf 3359067)) (node (node (lf 14429642887) (lf 927840484519739432) (lf 14429642887) (lf 14429642887)) (node (lf 15101190345) (lf 1004413780731969604) (lf 15101190345) (lf 15101190345)) (node (lf 136905641205941) (lf 1044942872669519940) (lf 136905641205941) (lf 136905641205941)) (lf 878301993096364056)) (node (node (lf 30239724216359) (lf 900819985864507436) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191345281055680184474) (lf 1062947375842476040) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1139548161054703836) (lf 117660831105070)) (node (node (lf 134702322573461) (lf 8265123228703135580212) (lf 134702322573461) (lf 134702322573461)) (node (lf 7315726437) (lf 1062960569982205964) (lf 7315726437) (lf 7315726437)) (lf 3195173) (lf 837753097467265048))) (node (node (node (lf 42334217805837) (lf 927827290380107804) (lf 42334217805837) (lf 42334217805837)) (node (lf 48933166964805) (lf 1004418175557320724) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 7748515314347014651954) (lf 1957999) (lf 1957999)) (lf 3195235)) (node (node (lf 1253526) (lf 1008908577555300392) (lf 1253526) (lf 1253526)) (node (lf 8929206034056095482002) (lf 1004423676739420234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 1044956066809086040) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878300893853155356)) (node (node (lf 7046897705) (lf 113254932774956) (lf 7046897705) (lf 7046897705)) (node (lf 15101305051) (lf 1062977062656868360) (lf 15101305051) (lf 15101305051)) (lf 8658034801) (lf 107214866579514)) (node (node (lf 31339772813337) (lf 9150548940839411433544) (lf 31339772813337) (lf 31339772813337)) (node (lf 1099008067021611204) (lf 7231925398996240449556) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522863) (lf 927825091356885016)))) (node (node (node (node (lf 1204359) (lf 9297969744653746339864) (lf 1204359) (lf 1204359)) (node (lf 1126002723126591642) (lf 1008923971792142422) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129453998121) (lf 801731996895559718) (lf 62129453998121) (lf 62129453998121)) (lf 3195205)) (node (node (lf 14161240211) (lf 1134992876326453276) (lf 14161240211) (lf 14161240211)) (node (lf 99739700883462732043010058) (lf 1004411579963850794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896979) (lf 909835981346619448) (lf 7986896979) (lf 7986896979)) (lf 3178869)) (node (node (lf 14832345237) (lf 981902372551442472) (lf 14832345237) (lf 14832345237)) (node (lf 48934106488855) (lf 1099008066416705644) (lf 48934106488855) (lf 48934106488855)) (lf 8255332443) (lf 123151745310760)) (node (node (lf 11142328850567594852390) (lf 1135030259721961516) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555800609) (lf 891810587452260364) (lf 53332555800609) (lf 53332555800609)) (lf 3260681) (lf 981902379597906006))) (node (node (node (lf 565253) (lf 963853888912982040) (lf 565253) (lf 565253)) (node (lf 581699) (lf 122608834625544) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 801734198066298922) (lf 8255266891) (lf 8255266891)) (lf 3408207)) (node (node (lf 1677910023) (lf 123151745122344) (lf 1677910023) (lf 1677910023)) (node (lf 51132458639373) (lf 122608700391480) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 1099008059235991608) (lf 68727597867061) (lf 68727597867061)) (lf 3383707)) (node (node (lf 6509830169) (lf 117653515911212) (lf 6509830169) (lf 6509830169)) (node (lf 53332287234073) (lf 882796790993436680) (lf 53332287234073) (lf 53332287234073)) (lf 14020102025499227619436) (lf 117660831105068)) (node (node (lf 3825639475) (lf 8265042163909842763828) (lf 3825639475) (lf 3825639475)) (node (lf 1876131) (lf 1044942872669356044) (lf 1876131) (lf 1876131)) (lf 3490073) (lf 6641530511643681980440))) (node (node (node (lf 9740205152082650513412) (lf 9298140881439586730008) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 47834058006599) (lf 14965997580) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 8707908131370195288106) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)) (node (node (lf 48929945346057) (lf 98963563118632) (lf 48929945346057) (lf 48929945346057)) (node (lf 15034073288) (lf 1044957722250641476) (lf 15034073288) (lf 15034073288)) (node (lf 2023543) (lf 9003074065242245660740) (lf 2023543) (lf 2023543)) (lf 927848735823216664)) (node (node (lf 100066766635142) (lf 100063074762796) (lf 100066766635142) (lf 100066766635142)) (node (lf 1810525) (lf 5906038792) (lf 1810525) (lf 1810525)) (lf 1007727) (lf 138549404860462)) (node (node (lf 31339772796967) (lf 9298167918430513791028) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 127550328864780) (lf 7852630117) (lf 7852630117)) (lf 3326245) (lf 963853888912687128))) (node (node (node (lf 81000834017453136196747268) (lf 85769423487004) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 48933166964745) (lf 1062972117538930708) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210991) (lf 7453376416366379712562) (lf 7584210991) (lf 7584210991)) (lf 3178857)) (node (node (lf 6107144219) (lf 927851479636181032) (lf 6107144219) (lf 6107144219)) (node (lf 16443400389) (lf 122609640079442) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 9003074078436385194076) (lf 66528306077753) (lf 66528306077753)) (lf 963877533110681628)) (node (node (lf 58827831894059) (lf 7516815404) (lf 58827831894059) (lf 58827831894059)) (node (lf 16980386013) (lf 81367618715660) (lf 16980386013) (lf 16980386013)) (lf 3187075) (lf 1135014320964337722)) (node (node (lf 66524279136281) (lf 963883575726948428) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274535) (lf 8707664924895688933396) (lf 7047274535) (lf 7047274535)) (lf 3424565) (lf 83570400264216)))) (node (node (node (node (lf 1597579) (lf 8264961083723387158552) (lf 1597579) (lf 1597579)) (node (lf 16980074677) (lf 1117015860944175200) (lf 16980074677) (lf 16980074677)) (node (lf 108807751456828358694338600) (lf 945847186716295206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661)) (node (node (lf 10182728842672787832836) (lf 9150548916650155622428) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 129207314768011) (lf 1004423674591936554) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 111056580591672) (lf 7718199347) (lf 7718199347)) (lf 3375481)) (node (node (lf 516129) (lf 1135024762163740712) (lf 516129) (lf 516129)) (node (lf 1108007568553951430) (lf 3758194696) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599003) (lf 136352529055784)) (node (node (lf 32439284441139) (lf 1116991671687872558) (lf 32439284441139) (lf 32439284441139)) (node (lf 12987084341976450662432) (lf 108856349229068) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3244301) (lf 1135024766928781398))) (node (node (node (lf 2617319431) (lf 1134990677303197720) (lf 2617319431) (lf 2617319431)) (node (lf 1630403) (lf 122610311200776) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1044928579018096682) (lf 15906726091) (lf 15906726091)) (lf 3162451)) (node (node (lf 5838921751) (lf 98959536537640) (lf 5838921751) (lf 5838921751)) (node (lf 1695823) (lf 5906096184) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 9002902928456405270596) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539327)) (node (node (lf 3557138473) (lf 138546786975788) (lf 3557138473) (lf 3557138473)) (node (lf 12691900403601495359512) (lf 1098969576328445960) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 139105067245805) (lf 123158389325868)) (node (node (lf 7852171315) (lf 1008905279020564532) (lf 7852171315) (lf 7852171315)) (node (lf 1892515) (lf 945864778902454284) (lf 1892515) (lf 1892515)) (lf 3473693) (lf 7895909108658213191704))) (node (node (node (lf 1138699) (lf 1116976278525575192) (lf 1138699) (lf 1138699)) (node (lf 98531217821732469624815622) (lf 134155384815628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016382146554406048989228) (lf 945853783786061874) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457)) (node (node (lf 31338296188937) (lf 963870381587218472) (lf 31338296188937) (lf 31338296188937)) (node (lf 63228026183699) (lf 1004418178912763974) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 1062958370959065158) (lf 7986667575) (lf 7986667575)) (lf 1008913529116033048)) (node (node (lf 1035927981061849222) (lf 109956263641132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 68725718605901) (lf 134148203675656) (lf 68725718605901) (lf 68725718605901)) (lf 2056431) (lf 1008913530995081268)) (node (node (lf 93696104730989123407757334) (lf 9150548930943806783542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 958565) (lf 1062977062656868364) (lf 958565) (lf 958565)) (lf 3162411) (lf 1116976278524985368))) (node (node (node (lf 5301985295) (lf 963856087935975452) (lf 5301985295) (lf 5301985295)) (node (lf 57729259970569) (lf 122606687027238) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877774) (lf 8707809056576439468082) (lf 131407344877774) (lf 131407344877774)) (lf 3342697)) (node (node (lf 14698127515) (lf 109958679560232) (lf 14698127515) (lf 14698127515)) (node (lf 14832672917) (lf 1099000918718709842) (lf 14832672917) (lf 14832672917)) (lf 113643749955258445950943288) (lf 1135014318951071772)) (node (node (lf 102266058326154) (lf 981897974504865836) (lf 102266058326154) (lf 102266058326154)) (node (lf 1135030266232520860) (lf 945837291111350284) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3252619) (lf 109964249923656)) (node (node (lf 66524279021593) (lf 1008926169741606988) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577798375) (lf 7305793440084505690132) (lf 16577798375) (lf 16577798375)) (lf 3473719) (lf 819738698689396760))))))
set_option maxRecDepth 524288 in
private def p22017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe341a74353871a0d4a6c0c23f1b01061609d81849a3b0e3c68e458d827a16326cac6630b6b1a8c2da4d9388ae2d726c8c0851ae1363e1f284271b1b0eec26a45fd8d4617f26c5c69b0975362625d8d87849a1a6e30e869a9b0b020c6b84d838b5a1a6a6c0c04f081a09aa126c235049935fe1de801902b535f627380c503cd0e861bb83a09af704d4335810f0b87184c2e1439f87060e7a215c403085535e606281e29aef198c350c6a30d4135d6201842697a30aac15c8bd09ae715742a74d71846a00d40518d5b049935be121823d06153426120844b079517a61c583a08bcb18442f245998816101c2b3458b8cba166224cc139080605621fccd090bd107661fc849903b20eb40aa858b0ce90616225806b030935662b484b70a7134b61e9841e997701840bd4bdd85160b2c1354bcd979a333c13c8cba979f06346964bcd84fe09cc66e49ed867627b25c0c333065a0cc44f94b779702038406d8b7697032e9406c8b8093a327644e88d5913b52ed65e68bcf176a0aac5ee4bcf979a2f3c1548bb89adb09fc1e9824c979f0abc5e6cbcf179a0ad45d74d6b8aba14326b4c56b0a71334e15882ad19a5359e018824e80cf019c0bd424f87b2093a696c2b907b210d411a8061006234b230ec65d0c39359609580ee9a3f021401981c71a3e358e68c80a28b5b19742d64d6183fe12ea6afc3e90a9213526aec235056e042405b85871ab7187c2d7c6110b5d14b61dc83bb0a590576206815c9ab315ac289845506be14ec2458d578d5a1abc3444d5588ee115c2454d53870615cc1ce451b8a36159a6a8c23f07220e3c13545f18d4e17c26a7cd4f08ae11645044d4f92ea11544cb4d4d82da058c60d4d4b81320bba0eec22f03b9352615f86169a8f00ac1254d458d6e17a2086c383073a04346a1c6611a831abc2dd451d818e03ba28dc51d0a360f2a69fc44308fd056e09c815a82bb04e40ae401d888e0a94150801d0a460f2a692c3e50992109a68dc0f70695340e23b848c958311dc0a7819a957f0f8c21f84668ccf19a43334683818a03ba315c51901fa0822310c38b06f20e822d5c38d0a56159a2cac03904a5163625980990361161e0e080830149160e1ea81488aff0fec023825e8aef051c230c05707df173c15fc6a90b2900f601e8ca907c60f9c1f28cab19220fbc5d2403d96ae00a415f8c9f0b1a30f40338171079a161c1f58cab0b1e051c2e985830b5617442bf86830b9a15dc31f857508663494656803d08c20acc5d2403d886608e455f8ac10a66329c17882ff19462fe424980851a3618ac0e3803d01ee0b9a2c6cb570052161c15f8c9f076e0ec42c681828b0f2d5c0b880291a4a32b41e683b7076632442c38149036a071c0df8bf918c202340d9820d187a039c5d2458796ae324413f8029057e327c11c83cd0baa161c30e824c857f340c1da83b1057e08dc64c82c905490afe6818b57079a0ed41d88d3f19220fac65582a5174a05c40c781470b9a15dc31082bf059209e464c4d3f9a062d5c13f8d3f0c2a15dc31083b507620afc1524d3f879a0932681cb57079a2e940128d03192208d413f824d16ae2e94012806b187a06241e6861d0b0e175469ec171028d340e5ab8ba5004a01ac61e8189002a349465683cd076a0ebc1f58cab02e210d40a385cd0ba215dc2bf866d0d0634f465382f1194608ec24983ad07ea32641418d029a7b14cc15d84609a7715342344247846a091a69cc02f031e052a69bc235049d34d61258d3388c234c630c8d2f8d3a1a0a692cd2507da324401b83cd1a5e051c691c17116ad177e69185de9a5f0fa4695c58f195534a615c8ba4857f0afc1648c9907ea010412e4d258baa161c30e83ed192200dc11a83e519520f34692824c87df063c226802f195a0f341db83b3046a091415c83ef1a5634a468f814b18c22fe40da808d0366080c1068c3d00c210d4696c17b0bbe15dc30a824e9a570ae411a83cd0baa161c30e824e9a530f341f28cad031e06fc0a54d2789da03440f34d2584fe2d5a691c6a70c29340e16482668b1f063c5d2458d87d632ac02f858d17f22e94159818f07d632ac219823907da32b41e682ff05f2329c651853306823434681829a8b1b2e941f58cab0866017c0c7862a81cf00c40c483e1028d02de1ee8035049d00f605280a3001a04cc05b81110b7216ec2c7858d0b8a16cc094803d01cd348604280a49a3f0f7c0e3814a9a3b13b406883229a370bf41788cad1946071c042814b014a34662e98d178d0a16aa2e3c1290ca21abc2e3462b87b600bc159862b195a071c0a585d11a2b15fc2cf80728c5708e417b82fd1946329c1a0810905620a6c03b862b0d4e1672689c5050acd344605d84db01ce140c352c5b70cd21a92687c51f06a133fe1208cfe9a1b10cc157846099ff112c03582a481170f2c23f84a50acd022604580890261177609e81cf19fd162e2c585dc8c4f19743134d0b8ab6123435a8d098d6e1a1a683c6a70c5534162bb86208cf31a9c2ef46438b06190a2bdc57b0cf1188e2bd86229a0718ac35386808c5f08f414482528bc3161c31745d98d4e1762236c69d0bc111a623683b108d1340606180c100450576027815c99ff023425481b099fb20f4503832d13f9323667e8ca10572323267ec2b3055a32525b2c27104fe09ec5b24cfb809604c2124c2350491) (ReplayFast.packedGroup 6 0x28166a78a2108b628125c0cb81196613e467c4b8189ea13ec65b49ed93da216c417832f109527b65c089ed143137464ca896706761fd26e6cdcd1ba122061ad83691101373619b8dcc9bab115c29e432781a20c9a3e2c35b0f89374e28984889ba3373c4f783391055373e195832d1065373619a8329109d33a626d8500998b02e405d8952812f2ed434e8cc5057233a2049c097012604c2673cce717b20ab46684dcb8ff611543fb4dc985d20c7a6e3c2cd05ad36be05f8dae9b8b11040c146af81fa181c105442f86d611542b5813513661abc244442d885a0ebc21740a9815202b40114dc3807e05526e0c09d0266043a6dfc135136536f6289853a9b7716dc300460d8c1a043a6dcc19f0c5536de0cf8208835b02340d64db581a20c926d9c6bd0a7136c63018674891315b4244434f848609041a74daf89be07726d6c017016516ce2d9810a8c7b164431e460d8b821832357c6650aae1aba2ddc3690b7536ae2d685e29b530ba468e4da780e636962d1861e9b47155c29d4da18af6185a6cfc6bd0735366620482689adb031407646498c92198a6b3c88904992e463238ac18cbe0e7a31bc6510c6d276e05580ec93b30a3c4eac479058912b62568566833311e40cc49d1883e27062bd85ce9377199c1cf49b386d215b41ce49ab81ea1454105499f8c7619c24a6c0ab01e123666b6848a9113175c30f48158a320a3c1a546bf80fe0b1a359c52b06a918ce22a856b06d603dc289828f0a760af41a545e78b861aca2a9cb91031e314a247c0c503d1122635f839c86e3100c0ad42bd8c221ac20c8c5150d4611dc0ba86871a8a181c6b38198823b047415e881513822534037894d043a26cc46c89d9138211644dd8417059e1a242f3819102ea267a167c48f0aa6122215ec8d913b204744dd84171382276c2b58455091e1a4434486670c661a5415e8889059e27541b2853b0a2a086c4d942cf938204744dd88d913b2105c4ed84550ad6123c34886670c661a2434a82bd1112366429d855713a20dc42f442bd93b2276c22a856b06d614ec28885570a2a27444d98103129a01bc15e828d06a60dbc4ea811f826a0e7208ec9c113b2236416789d50ae604744ed811f102b089c444411f826a0d9c1ce86611a82367a08ec57308aa0d946d0839d023a047c09b8135102a222410d8683136626ac28a853b0d563514560899e9b43198433286950d1a3682167c3a1059d368629d855709150dee1bd85e88223350c0884d9f843a25344d9806f1b3b03d40884d9b8aea18526ccc3570bd116ce6a085b29adb35541cf4d678246082a6aec39d1aab199c3484d4788f2066a69ac6430c35346e28983489a23192418c4cd387361afe29d86bd8d2a198235dc61d0b8916162c285c48d730f8c2134129825219c235bc3dd1b111ad61b4839a8d5f1a3424542cf8bd20dbc16789c51382276423a89d08cd7183c33546ad813212cc0d946a9846a34d2086c13502191a9e1998d108d4715ac6aa43a187160e8234ec2b319a51a6615c8d668d1f00ac6b6418182720602127c235049d19a611a8d468cbb00d46ae4657870a346a00ec2410039161e01a8586833308c40cc439d87060e7212dc23704b5097e11b825e83bf08bc0ef419b8462066a14cc2390531076e11781da840f08b410341978462065a125c2350495184e01a824885cb08ec172425d846e0972170c23b05c10b8e11d82e2868f0e141a3434b870a0d2a162c3890589164630985908c1f184c30746038c26180a2f7c6130bdd04a633481288b8319a42e046338cd218ca31dc6690c75184633486568b6f19a42db400d8c2200322ebc6110bad168e30885a28b3718442cd45858cba16122d0c65d0b41012634780488d1b1a3c34646398d1e18e22f5c68f0bd517de35185f68c931a8c32446958d5e1ab2328c6af0ca1182635786088bcf1abc2f3466f8d6e19ba2c4c6b70b11193e35b864e8c8f1adc32346358d6e18d2303c6b70c0d17e635b85f88d0b1a1434c465b8d0a196a326c6850c99167e34e859e8c971aa432545cb8d4e172a2bac6a70ae918fe353863e8ab71aec2ad46758d7e156a339c6b90ab519c635e855a8cdf1ad42ad44a18d2a12821d6c671075919b633783ac8b9719b41d645c98cea0eb22e2c673075904a62e481288b23172c09445898b8a04a2024c591009100362c4800c8b0b161400645818b0200322bec57d001915e62bc800c8aeb15d400645bb826a0e0c1ce86610d5e16ec07a810f0d5a145429c865f0d6e181c0e08208840b08b41024209845a0822105c22d04150d261c2834886330e1c18c431b870e0c6a163c389058d0a5e11c8296853708e414d42e784760b9a1cdc38307350e661c183989a1f0e346874d0982763422033c43900cd352e2598d4a816f08d405b4d3987b634e2315c22d0c5515fe11b857e8b2b08f42ca42cd87220b320bfc13b02fd060e09d81829b2f04ec0c04253847a094a1a6c38d06990a9e12082a68547090415142a184820a820acc13902b1057e09c815e835b04f40d641b1827a06c2177c24305dd055e09c815684d308fc1344327871e0c9a192c38f06490c8e1c78322835f04f40d741b3827a06ca0c3c13b030d09ae11f826a84cf08fc1334263847e098a132c23f04c90a9612082a4863f0e3c18f4321871e0c821aac38d06a90d461c68350869f)) (q (ReplayFast.packedGroup 6 0xe3c1c6839105460a8400d83c105dd211652d884514ea399c58989db05760ae458682ff15ad276e4228a751cce2c4c68f8aa113ee16742d086790baa393469c820313b5347e1c6839100d6112c15349f7805e399c589818f1c4d276e0da8ac7038a06dc58a8ab1011a271e25481b2908b026c41fc613025e03aa41cc52f06fd1f1613e8a408c2720fc29787c50f7e0e2c1c6837f020e20e441d8b07138e0ca417e830105e62b5c53a8afb006a184c0428e7090732c1c3e288451cce2bc441c82fd15ae215e1568a5a90a70ca4408484387160e4442148398f7e0e2c2b28391107121163e2883f1626116c4298ad705fe0bf41788a75162a347c57d483f8f8a1efc1c58391108a2c4c41f885315ae0bc45838afb06222b9414182d6907f1f1441f87bf0a96271a429ce6f05562bc2423c07b00fa15d2422c38d0722399c578884510ae211c147883e908b399c57887c50a8e1efc1c585650722276c58388398a0e20e4147884390860cac422483987160e3442987bf0aca2c1c283883893b71efc4e3c38b0aca2c1c2838e2091430e3c1c68e68910f0e3c1c6839104c609941dc8015054d217615b8d3690730cac42a47bd8f861ef43e047c5907208943e247bd86b21ef23e2c7c5162a2b1c586838b038a228241ccb0d071620e4443885d06be20ea443c35b06b220fa41ccb0d07160e34429885706ca20e23e2cb0d07160e3444389c713b6134c3e289f710a60da442b49f786ba0d8c42e49db910e088c4e3cb0d071622861c68811101e0d644044887958e1efc097838f0aca0e440e181b714ea2ac42ee8b0705f607a46c08afb06222b923dfc38b071e0e34443884910962284586835d06b61efc11388509143228456b8391071e221c420838d109220dc14789179cde2bc2450c887158e0e3c2b282fd162a142458384f9109d221e09789db110e245c56b835707160e341bf852f0a9a271c578838b071e0e4458982ab13f627dc52d82ab07b210cc11a80310d32187c30c85a31a5e228422e49c7871a0e441508cff0546399c52d843107722a8400a8b131aa20634572823707b239bc6998698922f04bc17f80ec9143018c23a8e76833301fc0cc4887825e03b45868ac7071e0e3405580af1cf2228444381c5162a13244e3835d142607ec48b49c7913e07ec4384887871e0e344e3835d110d2286739838f071a228273cc0af158e0e2c1c789c907160e3c2b2850d143207ec48c4e778ae601c450ac1351cda0e72450ca1506ba2282739c38f071a0d6c1b4889a9ce3356c04f4e6f9cce296c15c8b129cdb35542464e659b4a39426f0c5191bc236e2731c32f066a2462704ca5b14ae39b47378e731ce2296c73283d31c1219f430e82471cce398c1808a589ce339c452d4e7394ae296c52f84f51ce539d604782ee9ce739941e98e711c1219f430e8037049939be52d8a47006a39941e9824d0c2e15ec7378e091ce305bc5264e6f94ae39b627d8a4c9cd70ccc4e44a4b871e0e3404080850106295452584b305dd39a61218d4a949329446c08a489ccf0e341c8843f054138261e9838f072238245288d8114920fdc20f8e6584fe28aa731c2a91cc30adc5294e5f8ada14f2698c43307b234c224ec49d0a2a06aa3e2c7c10f8a1f0a72ec3d11c25396e0c48cba9c7b018c1588e3c968b06245a24e5980c6021408482b1068202942d28d070c7e0a6c1d582e69caf147c1a64e55888211aa729c4b908aa106a728c063056601ca14cc06308660a62727c3f504f2010412e4e4d886a063465d4dc387ee370a725c3f504f2107a14cc2b30531358e6b18d38864f13b41934e4987620ebc1648267002a0a92723c0370295391669a8d369c87021c24f82e69c83036c02c406587d210fc235404380ca010c00646bb87ee1aea698cd371a62117a71fc18f028d38f61a0829a9c7701dc1b18d0c9c7302140514d4982922224125402b805609346a480569c6f189c2e24e359a0a18541264e338cf205ea70bcd971c2e05fa718c0bb19d21a9635280e49c5f010402c4e2d806603640b68df29c570f0426a4e29806e359c0a44e2780c201ca712cd67028d388e00782529c430c3c67e832b066620ea70fc3b9054926ee4dd86009c3b0ce450849d187aa27442c14e1b90aa0d6442d4e19865a287268cc0330386036468c4e17877200540af4e1581c20162709c4f50975360e30085b701c935866c180a28be712540418e13035217cc2f885ad0d2e35840514e1383e607d40518d830975384625481ae8ba3018403b459f8b3e1742707c27d049934660518d190b05383613c83f50082097a705c033014634640a44e0984e20fd46964e07893e021c1724e0581ba028a701c14b1c0312ec34285d29bff125425d431986660c626fec22d0a2a19ba258c037048e22240a344ad896212b26fdc5150a7537e626d832f09f936ce03f89d48697199c308839d02360d2a4d9c35b0a2615b409a8db3136537de13d8d2c9beb00a40b683df038a37ce02c83ef029137c605d85711bdf04dc6f6c0e50b6a198c1cf4deb820614ac1a84de98992142a6f3c0f50a2a08226f2c56d06b60e726f1c4df017e077a18cc0bb09b60c626f0c6090ce5377e2eb85c89bbb1f8422b87dc9bb70f841264dd98d7a14f26ebc68d0b7d33e65ae80db17f928165028d4f13250446088839a944307dc05c84dd03bd) (q (ReplayFast.packedGroup 6 0x164457c82431a962abc580849504f613d40df8d888b232bbc073806306da19742b0c00b16220f442b282f915f2141c58084f50ac20a0451f4561849208e41c5838f071a0e4424e831115c636045458a3f007e05ac20f86770cfa15d42c582dd1c32016224ec38f071a0e445098a0d051e27f21b6c025147d09261c7839107ee0fd40e7ca8b1b022b8a0a5c5491ca9039e005812d01ce29cc5368119039e29dc1b6814b093a0bdc53483d3006221741248614893b29cc096811914de0d041c5838d131a22042a4899082970ac40da849d0c7e0f54017814b0baa187469b8a6905ee073453782e114c912760da85cd02970f54017814a86db039c5398a6d025a04640e78a7707d215240c48e5514c50b861a08e428493152431f8d070456092453783411c7a390c21c8a65041a298a124c54907d215841c7812d071a090c6a58e55042d073e03182b100160f3c21981cf14de0bdc53480311a6e185430f86191a0e168c697849c839f10cc11c800b068238f43168d070c8618543408e430d32299453483ed039e298c0c783cf1a1a14bc10681cd0455073e254800b079e15940c68d0d0a5e073428684d481cf002c18182fb04920b84073836d031a10d40e783a7040632ec5e785e315a22b3c56a85e11c79073e21a83cf00c20bec18181cf057616445758acf155a127c0188d370c2a187c31f87be8b23164456883411c7a18b43218e431551164615d80311a6e185430f86191a0e168c6978590839f196c56a40e780160c0c17d824905c201840738b0115f22bbc56a823b08720f4c01882ad1a6e185430f86790c7e194c1d38aaf010e127c172800d0b960c4401d83f11aa22b8a073c00b06060bec12482e100c215940738aeb15da2b3c1e98031056e34dc30a861f0c7e18c41d587bf155a12a40e7850d1abd1efe17d8aeb04762bb41c78391010e0b94006831115ba3604542803f147118c631f86790476018432983a7155a021c24f82e5001a172c188803b07e2354456e40e78872039c56883411c7a18c431685e50c86390c55483a70ca7080c72d40e788720ac41e980311a6e185430f8d070bae38f4073816f15790e9e254808d039e06ca170c38f07222a5454c8a9b153a2a7c1e98031055a0d0413d85f30c2a187c30b86191a0e18fc2d1857b1a5e38f47218591074e0eac5488aa305c212a40e78311152e357c6c084f114f60594696424985f60c0c1c5838f0aca0e3405b836d0ca62b4c5688acf15aa0d0434e82488ca7194c32dcaef046a1a6430f85a30062063c7284653846a1a6430c8d2f0c3e168c30a8d07057200c400583cf071e0e442c88aeb15da09ec0c784b102ca2a146c0897106222b722c8c0630866127614d818f00c638ea1b6c38b071e15941c68af3161e2c2457e8ad9055a0d04124c9f913fe0cac2868a008017127452d800b0312063c5508b13016f1104052c3e90a921192005c84515ae296c018849d016e0f840058a7506022c34583885710ba1f14258861f0bae391c0fc8ac68017002c4228ad707c2296c01880b7013a093c2ea8b070c3a1f14126400b801629d405b8591160d002e052884515ae296c018849d016e0bec1808afb161a2c1c42b87c50492185430f861b0c7e168c32d807706da002c19682e2849f0f8472340a5893a02945868b07016e0c0432940a5908a2b5c52d80310f7e093c15682490c3e16bc24e838f071a0d0457d82431a960bec5588a75010604240de80a4849f296c5788d1f1542211456b80311cce2c4c15c824f0c3e168c0308031031a01ca4e2c1d101651efe42287bf15ad17462e88da5049d245e2a3837e910b00dc1244857908a2b5c1548916908b127458380b70606194e53a859181b6290224ec59115ae1274737885715e1164624e8a5b0ca62bc415885908ca7399c58982bb0b232c342c88a408b03190c2c04591816e0bfc58380db14e9161e6bb8502893b127405b838b071e2c1c199833913f5127605b80d507160e3c2b28b070a0e33f2021c4950b5e0f7411a81c10b0e020c25e84bb026603dc24e81ab03520d8c1a480b90ca619642fe860f0b22288402189aa907f0e2c1c7838d0666387205bc0b714b51efe3e28b068c2715341bf42e7937e22141ae89bc816f02dc3098ad70062211457882e7161a0ac41c7838d0f7e2bec1218d4b05f62ac453a8b070106042404f8d170c361f1412447bf85ce184c56b8031108a2bc458682b10f7e04bc1c7856507220d0441f8b0706222b946c087c50492185431f8e43156207a42ee483f85b20c1a309c613025e0c0c07542e7860220fa05bc0b705ce2c322f9c2ad1a6d0b9e41f8b15108a2bc403186130f7e15941c680af05fe0bd456b8afb160e141c156803107ba34dc30a82e705ba28041c5838d065627fa173c3910f7e0c44572863f09262114578823905ce15d401d8d5107e2172c563829309f207144e240b7816e00b40188a750be62b5a05bcb150c260e3c2b2838d016e17cc6998afb0486352c55880af160e141c0df811d09f22b1a699c3570cbb0b6418245f3908a2bc415887bf05f22bec1a0838b0aca0e34583850713fe0e341958a00816f2114578838f071a29d408480b715ae08f41ef81c71cb2029c57d8d171a96174c55881490be62b1a05bc109108a2bc4158865d016e2ac430f88a10b5e2bec042809e93ef34dc4448e4693b7) (ReplayFast.packedGroup 6 0x1c60c98d1f02d20f541c6839100e210c415041939a3e05a401783d50b9a051c0b78ac880e308ec33c85cb1976127c249820315660e9c58b4045858e009468f815302d2002c18a836d008a09b4443807114d501161c8838f051a28941a18a6f032629846c08a6b00c200bc1c0804502e228b2022c23b086a0f540a385cd0b9e19e468285cb0af605e424d8497083a1204241855b0bd618e40cd8db3008a09720c9c23b086a018401783d5071e0e041c6839102ca051c2e685cf0cf2172c2bd81790936125c20e8193032a120c2ad863913aa25fc16d897c86db276c0124315858e009468f815302d200bc00583d5071a0e444ed82a3054200541dc8d5106da0e5471f816f02ca0c521cac5d50b42389a1b6c435005e0f5415d82b906da0c0c17f8b1104922be451f84930476377c14c436d805e0f5456682c115a208dc1b685cd1c7e05bc55b436d886a19e42e58e4d093e124c1018aa9074e2b6a18ac15b14fd0b1e0128d1f02a6298c68f8aa3001605a4163836d005e0f541c68391072a2a7c4ed82a305422a6c00a8431077208ec6a88a9707ea0c542e685d50b961874249885d154a0c0c54a439580160f5468f838b071a0e44150837f08620bfc2978a95153a09ec354436d85760ae454f82ff15290c5601783d51c7e05bc54942c7805e0f5468f838d0722041c08b8a9f15260aec0b781470baa168403b805f054505a60c781891545054e733802481cf0234059408f9b420932012c08f004a05a40a982c7062a0bfc2b2850701ce10cc017800b079e0bd41c7839106da38fc14c8165147629145178a35147a360427a827b146e0a2c18889ee86db08e42e685d50c3a17cc5688adb0582124c2e5434586222ae218ac08f06020092163c02f01ce0c0416342df84fe19a2163c2f515d6002c1e78af50926002c55d816f09ee071470081468537041c41c40e7805e002c52180e70c3e175c14cc3d51a79039e17a800b05fe2b641e980e6852f2b9c6c08a8c82a705a40478025031e0bd4017830105fe002c56c83d501ce187c2eb81531592002c2b28b170a1213dc0e2811c82d30094047838b071a045c3094153836a160c0b781711465039e00585f315d62b3c51c823b0d1d00960478a6d004a039c12a838b07220a2c16b40e78016159417e8a7914e2141c27a82f1093a0c44537407184ea29c2012ca6d011e002c53580e700e229a40128a7707d60a0c1c783911c460992012c391071e36045308a2d007e05ac01282f114de018c11c8343079e10cc0a985cd1c7d054e2ba82df0b9501c60058a6b052e29b4156803107a6023c0738391071e360453083431a6e185c2bd80710a5e054c53b854702d229e420f84f514e1054e30c8d2f0c2a341c30e8297055a0f4c11c834308660a6422e85c50a2e054a038ca6d00e2023a14bc27f1459054e1c8838f14d636045308343144a0e04240848302d2185c2bd86150bb2107c26c86710c760b1c03e807f02a505a60b48a6680e30ab4018800b07a634dc30f85a300c60e2c1c6837f020e01c2073c0630016039c083829714d20f4c01882ad1a6e187c2d18070852f002c097838b071e15941c682fd14f2141c53880eb052d039e005812f07160e3c2b2838d14e2039c53480eb05fa29e4283829789ea2874509832d10a9039e0058a7100c60e2c1c683d300620ab413d824b0c2a341c14d843314ee039c48b8a7881cf0ab40058391071e29ac6c08a61068628941c08a2d07a200fc0b5802500c609fc12586150c2e1764683857b02aa054c14d8297083e107426e807f08ee10dc279899f058d023e09680e7011e29cc536811906290d0e1c7839107ee0fd45308d8114d50c561588a7900160e2c2b28a710a0e13d41ca889506ba281a047c0e706da023c18a834305620be42b28507068a0e2c1c7839519fa281c055835d11290e561c68a00868b0ac41c68af7068228021a1c0e700160eac2c88b0a862b002c57a8343062a13d457643438aca141a18ac00b15da0be4575831506860a0451c434387160e3c1c689f113e627bc6e7835d0156222a18ac38b071e0e341418add0622284c50c835913f90b1631e82c485870b7412c857485830e3c1c883f707ea04a65408d811599023e1b680e7011e04a456741a182ca107a094c00b15b62b4c27a80630472289c2b2850707160e3c1c0838d072228d4012828103422a046c08acd051627ac4f989f113de0b0c1608397072a0d141a18317062a04a20d0cad305022b6c27a83d1071e0e341fb816b007e107c33b867b0bb215d43428dc3060a090c6a58561155212440d084ba811f1594073850706da002c2f0808f075713dc27a8ac2811f0eac04745e3871e0e445448d8115c1178600585e107ee0fd414945e180162c2c2b28507011e164627d8aca87570f4c1d483f707ea0a4c1828031071e0e341c882431a96217430d868509760eac6c081bf15550eae0df8a7c85270e3c1c88a8f1b022ba2047c2b700620f4c11a838d011e2bd4585885d0c2a341c1d585cb14020e2c1c783910526283c506835d065a226405588428ac30e3c1c68e7487570e3c1c683ab092238f473a8afe811f00c41e9885d0c361a1404783048a6702340d9408f87a60e3c1c682431a96023c177849107820ecc25c84bb0a5e14cc0df846515650db6073800b071e0e345778b1100c60f441b6856115aa)))) (q (q (ReplayFast.packedGroup 6 0x15a41b4833913e3367c72f49ef8ae212dc24ec369093927ae1178de093d335ec1ce49d9865a24721b6c0411c1a0db402b49d5843a08940d949bb845e137c6d88de28c5b04dc316499f817213ca4c8c1351b3925f62b8897c8b6702742d9498d89b60c6a4bec13712f926262b9839e92ff15cc1cc45b3826616cc072497d94420ce44dd4845979a211248bc09d022522c604480d28c5b15cc316839e84c3098423f489d8662262244dcc8d17522e741558ba0913300a414c82790082118244ac0d103d1223e35084fc911b2dbc66a827319c11ef63de8626907b025441e459f99e22f5c15c8cce800700bc001859f028d074e08d8b6b16ce09bc5b1411b823632f413b8cd0823709cc13e8cde822b08340e941138226046c08a488b85e6347235ec121021d16761b48dbf0d7a16722ddc56d0b75221e10c818690bf287c42f832d14352206025815e90bb1ab40f5485b8fa202744354857826e171242ac45708b227a2427c103042d013e027815a908f115c22c8910908b2da45b28b609087040c07f822a907b083c0d94839826e0ce426e80b90ae20e7c331882f8b6a17f435084f301ca0704280482d8ad212dc28048298672264a40ac571026e0ce41cf47c58fea0cac3f847bf83fa229a3dec33906662612313c7f9132a0cb44c445db8bb6189c2bf46db8596013c133469991621a6445646d98c2a341412f46a98426061a34cc25711651a3e0fb81ff11511a0619a87ea8cf702746f64679811a06c232ec27904fe32f232dc4f719e9194e04982ee8b0f161c1cf4079916e1f1c19688b280eb1374281400380f2000c03a4647866e1f1a31ecd77073d18c6350868a8c5b1994242c68d0909186666b8ceb055a2f8230bc8b9121a116c4974613802a060a2f9c02f1ac5178e1998e308bc300d42f945c7855634c22e2c35b1ba516762b58dd489370ff424d447b826a11ea219c3d5086501561958054889f00cc2274591806217ca2c1c07f13b1158607e8814853300a414c4547846a1a621e9c2350d1d0b7e1e982de86330f8418c451789da36d2284c3fd07fe159a26cc37509b113ce26e81dc89b30ba41a8449d9bb236fa1a8c0ff06a109960268264893710ec1f183ca892f101413344918b32057c061813088f70d741cd43f18db21b6c1e54077865601da0e4c19f03910ea623d83ca8703115c2b5848a863300dc4fb42c38abe153a0cac4d10a1d020609a810e80ef15c467440558ae204dc5c88318805b0e8c11b812d071a0e44207808105ee015452b8af7004a00b404d82fd02322c040848295032a2bb468f82a31cce2a7402f8b09031a0aec03b8891111a0b0c2ce419586820ac4448405581020bdc0ca805505fa2be202ac3a30622103c03883a3010209d40ca82fd06060a5c52c802d147e010406d825f06da015218bc0db109506561d1808107160e3c096838d06ae0654188830302320a5412a89fb06c2284212ac38f071a095214ac38b071e0e34447889b06b222720cac35701020bdc096840f14aa009404d811901360424097838b071a03ac1f88a3a811f18fc1724081881e02041d18195004a124452b83d300e2293401b816f09f6023c6fb425586ce0d744fc40818102095412cc0dd01b628ca12aca3d01b22b0a040c09b025e03ac1d18255081e0a2c248819507a600d4126861f0b3616bc30a838b071e15941c68391105620b4414882f092e020412c808515ee14346e7425984b208dc04f88470aea04d407b8295062e015451e431787020c5c1888a290b8e0d1a040c09b025e03ac1c5882f071a20b41c7882b006a093430f85af096a0bcc25382ef160202041d4449781360e3c1c6835706ba0c1c04f84a701020bba248c3a3032a0954097838b071e0e342078ad30922026c51a828b01d6036c415882d105e0c446e78ad109920bcc41a835b15a9124656983a3081e0a5c17d8ad106222b4c1c78565081e143455b84fb02de2472241c4a909a91176323869e889f070c0a4443787160e4416b43f181b61ef21d4c09f1b9e13244d988348747103c1d183a882530e3c1c881288747178c20f828108360b060b883d5038634640048e2c84930214702407187ee0fd420f83f707ea01c41d1841b036e0b02038c07105020b040da83f507ee0fc4097838b071e15941c68391081e106c077850d01c210dc27d8833052612a42278d81051620f417e8e1b0491113e0978565150607a46a8801703610e8e1c78391074510de0e282c0886705c40a443d1857e169a160c3f707ea103c16083a9804a0f42160c3f707ea106c2f184fb0aca103c286812f071e0e341c8809b01ba03b437182c1010a020c2198d4b07472aac6c08a7c858304bc04d80ed07ea0fdc2f1841b01ba1594207850d09f60e2c42d838f109e0ca41c6885507460ea46b882c11c420d6412482fd07a20a4c0168d611c2510ce1c78391150e360456f441f871e0e4451b8d81145d106e1c783911572360453f43d1871e0e4452443ab82ca05c45174397888208346cb4395897a00dc6c3436d8b3618a21a1c03f1be50c5616d8e6b10210b6e195833910190b1e7048a4e82d30a5c0128168852f0094523419584ea09c456941938362085a0b4ce090606293a0a9c44f083501c61fb83f50bc501166d08d2c804b00940058153058e011453b816900e2276c57e4169871e0e441fb83f5052d) (q (ReplayFast.packedGroup 6 0x48e0c58549161d03e6042808301f10486005816f158903ee24a849301f32abc4508af8817b0f540b882991382392a04fc7dd10ee027446b404983e2067c26e85150ad212dc2fc85f50d3e1aac0e4882d09fe14e429b8033079e0d5c05e860b1bce18ac10482070246048409280f901f610d40c584f3045a17fc301848107e6049c20c817102ca076c04f85a50b52169c697864b08be0d9419e82e30b9615d425083110091076e19c833305c6076c31286230c86096c33642e38bd21cf20edc1db0c8a172412dc2e30941076e2f2800d02f2012423c825a824f00cc0a385d50b9e16b42bd809f0676107205ec4b70a2a15a40cf81f10bf21aac29b853906ae137434f84ff079e17d40e4882d006617f40ed889509e605941fb8127017a08b424086490bd2249a324c369066a027c33f841c8bf317e43038a8e8bef17dc305452789ca0c7a253c4cd09860f2a088c13502211296200826286a3129425383508a47040c35944af82ea12ba24fc5230a4e0f2a227c3ff09d20f2a123cd35048d0c6e0b7844e8353127c0d440a79312192418d407f80fe029a5dac4e70acd13ae67d815e864b13ac1924b4d895a06ba4d5c3df1c0518365a68b4b04de2d22257c0f50c1a26aa255c4af0956159a5d0c3eb04a52b96201815e894712942518566958701fc6a34ab1958604c2554c4e309c20f2a281c4db0666140a4c6c0bb0666263202ec4e50649016e02e800100b5174615c85d09507098c54184098812159a0cdc07f03352a4620988d68917104c23b86311bf1066e23b848b07f2066a053c4791b66029c0cd46318c62123242ec43d08c918ee2b78aa881a3034428b8d1d009e21722f6c1991b66029e31d85ec805b00b400540a1814e00140504a158ae62852540c085010631ba4cfc0271c1d22560fb899e85d713a417546bf88f21afa219c029086510362768894809f103402742c587120b1253dc32b1be11f165488a808f7b2ac44c4449794f62b92165c2cb092d189e31387bd0f890e6e2b8839a81c704dc0714b8b831e062c5c54ad795ae2f7a5c8c92912320ccc3ed4b1587c200dc6a44ae195be2b822a9c55316292e1e45b87c7067222ea476c0f701ea23b25b2c4dd09fd2d8605c80e51b7636ba5a2c5731aba122a4ecc9d90fbe0cac3eb49d98672276259dc2ad096111861ea827900821182593cb2702da058459e4b2796ba058c6134b23975206246204b1d96d2059459c4add831e2b7258acc5303122f622f5c14f0bd52c4e5918271164d2c360b18b868b0b011c2c24b0796360594593424f849e0f8401b8d668e23241c19687d28d8b1b14388832d0e292226127888911092bde57d8af702de058459d4af795ee2d6a57dc16d02e2058c6124407880e056a57bc16516692bd624986b695e3309c0c58c14958f058c56344bd892612f2575cb5702c63082323c647116d2b9648088fd065623e253dce6314f52b8648088fd06721f4256fcadf066a0cdc3ef4adf8fb60cec4944a0b8832105c5054add83162c7256bc18918ad2b365a28b28958f00fc23045538316154a230c02908c20522559cd0101dd2ac62b98e6c955b063c6594a2583ee289246cc57311b12aae4bc83390fd9236622c88d8955326242098e6c8a3303dc1ae808086c31da43c986fb0f121dcc3d084dd06c21462551c3e109612a864bf8a9d9aaa0b3a0cbc175032d2a6e1398bc28bd7077c2f58196953315cc46c4a978996142a54ac7f9066e25aa340cdd106721a02548c23f047a0a2a4fcc9f90a7519ae6df866b1355098620282608bef17dc0e440778ae20cac31e80768c1f04ac0368d00845b08b426e81f1033e19d4301860f151f13cc09082088d3b0dcc2a74097976a025c34e82bb056e331a339c19f0ce618246f34155808e055235ac56906721ad2546c36f0bd1285e658830117f919fe2d7867e8bd717ac2ff45878ae2136c195858690bf2f0413c8bd690b332cc5d382b91925213642f8a17109a216250bc3390666285a426c32b10992a261568c04950f12a40d84577805215da191c2ed06452a1608d8b6a9507101413149ed9b9a27b24eec0bb01722772540cbdd080a0a2a53fc607040929f60cf8dae94f724a4194891c94eb01a40984a6d86aa198c16c8d1094c7071467a4a5b848608f41824a4984fe2c92521c01504cd179e289836301ee179a4dec36506b626f2280c4b70ae21402520c2431bd61e92086c36700de0432517c4451b2d28a609a80f5131219ac102482f817213744174a27829e378a36dc4050db519461fe84288ac30eec1e0847e8a330e242b085190ca1179e08785e71ab1289605c84dd0d492886121823f064e1cda50fc1e703ca03340ad4a118ad2284250ec4db1bf9284609a8a10943710ec23246bd827204f40f245b582660e6c33186610b6a350435e80e494230da425b85018a020e6a507cdfd0a2a1aac29c46518ca219ca23ecde701ea18321d4c47d0751038e6ca80e2940f32ac6948c90940318cc3f9467b817204dc0f7867a8e7f090c11f831e8d931b1c36483ca8c6f1cec39f83ca8aab104c20c88b885d70bac18f45018cc6198435086950a0215546ac45838ac218dc2c149fd8a2603dc29c89f98bce043a48bc06f122d27de2fe81dc93e30d9409b89f08d4b1a9428049eb870a27aa29ec45b06d6044c2f3853c83d703440f549f38266) (ReplayFast.packedGroup 6 0xcc41278189031e11a46254067847a08fc1208c8b175a311465c8bff01ba00bc0c480a31b56019a2d2c243047a16946238bb103121caa2d2c5e1076a0f0c121824f0b4a2e3c232818b17a517860f3875b0662175e6b686cc8b4b0ed41e18243049e06240c78465189d0e960e6831b878608f412187310bc20c442eb8b9517de31640178a81049203742d28d170be618fc2e98c7305ca0e9418d812518e1175e39885e1003e00dc13785d716ea093c0c4818f17ca37145fb45d7803e021413783e1049e09346b8861f01ba175c5c98d390312319c6e28c328bc308f411f824118ee31ac5f88b9718b600dc1f085e11ab60922398c01f047a08fc1218c6f18f22e641378727849e06240c78c351b8a31fa386c54b09a90b8601b83e10552391417046ff822e02ca0f2c4e703c91be6057830a8dab0f842c846d38f560d7c3d046ad99ce1ab466182b317651ace63081bf19591ab615582b917950e661cc83b5047a0ef411f86ad08522112356c3990e1a1ab45ab86b302de2da2359c399076a0ef421446ad87321ab438683b5077a05c42148ca88d5b05b4386469f87ba00aa34dc4770e99190e2ae850a873308fc11e828b081e190c39883b50786119c3a183c7047a0ef4120872708ee0b5431b80970ae60d5c1cc415587f60552321c6930aa6007c1e181828b0711dc46c434986b2160a189c313069118ee31d86430dfd1a4e1da83c308cd101e22b84550e610e2611f8243070e0e2436b84070f2119fe0b88b0c8cdb15cc07b809d0c2519a622b8dfa873339b41cc465b81560c1a325c64b0f5215cc3d6464b8ade15c43d3462b878e0ed411e8243060e18ac18246438c861eaa324c021047a004c1218307060a1344059464386ba1e92320c2410486395a31dc63b06c60da43d0463b8df60d6c37c462b8162135219ac3350c7511ee11f8243080f031c19041e789ca1cfa0dcc4c914b503fe07f834e812b271c35680951a1d033627381e703ca04bc06684070acd043e07a81350ae20cac23d86630cbe198435086071a8218ac08781b9038233a2317c455168918a606380ec8c4b23543e583371195188e3f283371285187630e833b066a204230ec9b70672201a088c0f506ce01bc0884613826a180e1ae89e8887b00bc01b8bae887710ec21e85668b530f842d445ff89ce37a22fcc58b0fb917d655589748bcb0ec4715409981323472191c4e5064517262b1850c8b5300dc71245a78cb633c22c5c92d03fa235a2bec8290fed15e64ec8b9089e7242c3e98339121d12e619c87dc89630f84714439d826a0d741ce44a188b20d9c5a2448f807a109c65442df9aae121a0f5c4ed03d5011613f804505bd0afe65b82bf175512060708e2e889700fc225446386022fba225c1671c2910d6164826487eb01ac225818284bf100c21442378b16015a0a9c31107ea08dc27a8493086a002412f86251a0a188c34286770cda054c25c445f9c920b24129800f0022387c133443589260fd41eb831109ea0b94320863f0af61a5c729441d81ea197c33086071a8226440c6820487e705c444c43cf8766118a19ec15902ae0ee430942e38c061a4a15fc18d1885096e53a817e8477139c2864235866e0e7a116c3b9078206cc50f4207840e04740ff88cc840f07e40fe890e80471b5436980228353021c0d441cf916204c20e4c3e308c606ae1dc83b1084d049e1df83b7084d048e1e183b508c5048628b804f081903ee273848e81f32e2c6248189177101961c78391050a129201dca3f14b200bc01d806516220f7c07d80f915de04840a385d50c3a048c56a822d0499048e01d802f028e17341c683910542276c151843107622be4008823b04a6172c144807100150486090812315aa0f9c1c683910546004431741239a3e2a7c03083df005e00ec11681270572399c58740f980ca2c441ef8a59005e00ec03180f90242058c545840302462b5411682ad024f369c334412387ce0a2421440f980c608e4091802f0076051c09385cd0baa2b542ba858b01f229cc01283e700ae09b42ca406582460192093c03b07c208b459d4123871e0e4401f8041039d019652c802f07160e44032812315de08e403182ad15aa0c0c53982d701f22c041368289050615e406d812115c60afc7174123805e0e341c88e670542276c1518b0f07720ec457c8011002a0f6c15c8d5102462b54571862904a60a24580800b06223832032ca5903562bbc68f8a9f00c2019456a82f715f208ec09341ab94b208e4031806515aa049e09380f90355049e017803b1a2a15f2091c03b0bae048c0a3406580760f841168123096100ee093820715aa08d401b83e104b628fc0328aef14b207240128063055a03e4334803b1b35048e0b68ac4807700ec01f802d06e22a2a032c1271a3e2a7c0c5812300ca2c3a0e4c12707ca072212dc20715aa28fc116c26d071e0e4413f8273001612945714207824e0fb452c81c9831e0624587814b153d06ae1818a72824f049c54f818914b1049e5888d1f15de049c52c818f00c62c3c22081c7006603e407d83df0356173434b814903922a2c6e2801506e2002c72e8b008393058c51f41ab9a3e2bbc11c85f10aea06ac0c08a8b007e28fa0d5c203041a06ac5574127824e002c0e483e30882119a0edc5910d3612f20e4cb0f031e2962093c40f004a2962092c3e308c9))) (q (ReplayFast.packedGroup 6 0x1bf43d1879500ce0a3c32f86351b661d5215fc3790d85072e1bc86fc830f0de437940d5800a0f1c1da83c3077a061c0e5879d057e1e6419c83f101aa1bdc08b8d6f0446135206ac7990f3e0d5c1208243026a035429187710f0a145424484550f3503563cc835701a90afe1bc836f0dee1e5c3c282bf0f3d072e00281870f3e072c3cc837906de1bdc3c28797057f0b4c3c886330f35072e00281870f3e0d5c1e383b507860ef415f83f1026e0c6c0e5875b1ade12d41fd86f706ea1e143cb873708b617121fdc1370ada0d5c1208243013a27f43cb85230b761dc218dc74f047a090c10c822309a21dc437b830b0e6e026c25742bf830e08f412182bf02f61d6a15fc19d1afa1d9c3cf856d0482090c0cf87710a46086c3cb86f701ee26cc0e08612830f007c1e1854b0a9a089410e875b030e1cdc0df81b7057d035606a879685bb1bd41be878e83b708fc120824319c60c4466c417b89a21be206ac79f026a15c4083823d04860354185809b015e179c2f040d58f3e144c25a85390d62199c1ce40b399820c4465c4067826e0df46f287b0808f0de437a402f847e090c23d81e7064e1b3c3b5833b06721d8c16a8768800b08f41218005036a00bc0f3847b0396011c2a5830a808f0f1c1da823d04861354185402f800a06d41e383b500ce13c4017870d1add00be002830100ce00641de802f02be0f1c0da8021036208f411f8241048602cc27c8c1718b22e4c62e8c5b18be011c1fd826f0daa0c4436c40b3878e06d401081b118d20b740f88766805f06d40098117004202cc18083c701aa06cc4ea802f041a28843cf84b702f607ec389417b988606245d540d59afe35e2047c6dd065a1e82033c005036a0f1c01083b507860ef4033808f036200bc3ce83f109ce35b4180850a805f0f1c0da802103660834101823f02f60c0406a81db063610e40178b9f03862dea21cc23f0482301c0e18c96863730e40e18be683b708f411f8c8b03862ffa06ac31101aa08f4120824303862dfc6018c09005e2fa20bdc3c7036a00840d9820d040608f4120824302f6076c1888ce517aa31440178ccc83b708f411f824119b62f1c65f8c4d005f018c156802f07c2062421c81db1a6d05ee11e823f048205ec1ef81c5192e2e7c61c8c8b00c616440c4843903b738cc30a417b8622071406ac23d0482090c64e8ba31876323c03182ad031210e40bd826f0bbe2212047c005047e090c0ed80d506020b740e2808e85bb08fc1218c81062231ea0edc067000a0f1c1da83c3047a0ef412083f101e20c040ed854d0f0a226c0e28c7d17360ab463a41db800a076c3ce83c3077a019c1da83c707e203c418081b50a16157400f83c30456060c6b2821683b7019c00281b506ae0f1c1da83c3077a045c1bc837506fa35bc25a81db01aa1e7c1f887990f2e15b46b685130ece14e435586071b72086c3b841db878e008410d81b281ab08fc12184630386023e62d831118bd019e00281b5078e00841da83c3077a03540e58d6f096a152c26a808f065a076c31087ab0f12086c31b846b0366116c03341db865a06d406a81cb03b60c6c16e8463847e090c5f9831117e10b7612080dd013a1c9a0edc1b501aa072c6b783c7076a152c26a8021036206cc10882dd013a076c37d42dd848609041e381b5004206cc29180d5039635bc2a584b506ae0b7437d87a10f5604cc4fe83a58ad61e9a16ec1b501aa072c6b783c7076a152c26a83c7036a00840d881b30422076e1c58bb507860ef4169847e8397008400986fe811f00140da8357078e00841208243011e06c40d985ff0a461e7c3cb821b0dee027409989fd0ad61e6a047c005047a023c62c8c750386118a047c005011e1bdc310811706ea1e643c28797026e0df43cf81cb1726070c5ba41cb85721712047c0d5036a00840098107013a02cc5f681f90e25019e6338c8903860c045fb4005847a090403382dd022e0e942f081cb03b6001463e8b9b011e31d2002c06705ba045c1d285e103b6026c1e183bd015e0ed41e383f10dee15a43ce850f039608f41218005172a31bc01784931356063c63984bb8a9a0492002c23f000a17cc1378b97011f0ab43c2400587ba169424984bb0d6e1a5c002808e8ad304cc1ab823d04820ce43cc836f06ee1e143cb879f01ee144c2b489f913fa113427c889a83b70b74033811706ae0e942f080af0396026c11e823f0482090c19381e70d9a076c37e86c30de207dc62c87279726317415686f483b7079c11f8243064e0f0c120872b0b4a1c9c6348b9318ba0f742498031049e076c35b818f0a5e13d4633812518c91c9e00c83bd043208940af872709f230640b084b08e57079c11e8c5918ea13e410c82250e4f1b8c3d88775026611f2366c23d0d9a09bc13b8b488d9b08fc11e8c6b04fa2d2a2f9c23d047e0904636826f18ed17860108013016611ec3ad43a5878e008400983a50396039c34181b08baf139c28543a5874a0c6c11f85a50622316c63d803709f22bd22d2c01f04861c9c5cc43a5863608fc1208243065e09bc63b8c79172e31ec1f084931b16164218dc23d047e090c637831118d50b766b78067878e00841da854b06020e9426a831b036206cc10682430482148c3ae820303ce1d6c2d2831105ba019c0f3875b062208fc2f08b9f16f603742eb45e183ce1d6c11f8d6d0d9a) (q (ReplayFast.packedGroup 6 0xda429d406795ba2b32017c4e703d1008630c8bd119920acc5dd401f86ba043a00cc56f0915004e0fc81ff0239003623b8334800b0e64010823d0026090c002800d08f60c1418389c5000a00340f382270c550036002802f0bd21e9c017800500ce021c2f4808f0f5600343af801f00f61bec03e8387078e00841208243003215ac06a8523069a1dcc0d985111afa1da426f867281ab00bc00280870bd2023c3d5856b003201ec37d8243047a0c1425a801f00fa0e1c31d87a101ee144c6b486b10d561844189866e810f019c0438005047a090c0578306810f00bc06a80870ebd035603e80d509b600bc002823d04860c1404384b50e3207ec3d3864b0032105431884fe81ab00bc04387a8805f01f403d8067000a0f1c1da823d04860cac01786fd060a0c1c04d80af023a135432087a30a3216f42fe8755078e008438f8d7f01661dac06289d503c502ce0f68a26805f01ec0338005078e008411e8241048600bc00686e90dde1bb46bf80fb0de206c40f6814f1846305c60e8c1f05c2306a017c02f000a090c11e8305096a0c1c04d80b306ba03dc0408d410cc2023c09a8d530f5d02ce1ae81350ada27f2047c005037100be03d80050166023c017856d0992290411540b3800a296a017c08f099200ba047c00d00cd00be25a807d00ce001411e824104860c1c0178523069e0d3404783a701e614441b48d7d0ec21ddc3b6819f017e137c391820903da27dc305402f80fa1e9424e844d005e1e1a047c09b096a09041218523069e0d341d380f30a2235f404085b90b82181c35885390ec21ddc6db876c80fb01ec0338005047a090412186f7060a0c1c25a809b015e1d6c0438799026a01f4264879f06d215b44fe87970a461dc41d3847d1afa067c3b3407d80f61bdc03380870f3204d41218005047a0c1c057809b060a0f1c1da879d09aa15c4320879701ee180a03dc067000a08f4121865a80cf0014033807b0bd21e6203dc00500fa192403d8087800a17a203ec00500fa01ec1bd862a80fb001407f83c7076a0f0c11e83bd048617a43d08305096a13243d587510a26086c31b877302ea03f410586070d560e943d087ab0a2614e4369878880cf001411e824307260c14043832d00ce192426480ff0dca023c1ad856d0a2612d41e383b507860ef4365821b0a721b2403e86d0810f0014121823d060a12d41e383b507860ef41f883390f3a192426480ff0f3e1e5c1ad856d0a261d3c10d85390e6e1dc403ec6ab02ea1aba03dc6df06661ea2033c32b065a1b8a023c3010a1d008e20a8d0a801b08f4121817a800b00140068693005d007e1188750803311dc3a84005808e00341c38005033a0d5c0108019003e08f400982430f120cac196878d004635f43b284df00ce14bc264837305ba0c2c3c38135013603dc3c5857313d1019e3c587890f1e15b40ce8d7d0eca08bc1ab869b00ce1e1c1bf8513015619bc6b786ab096a101c29a406786ae08f412082430a461dbc0cf8a0f0eb212d437c404785aa011a017c23d047e090c033802f01660acc06a8bb080cf08fc121807d03b60ab45e983111789011e0068067000a011c1bb819d0ef20cbc1c3836f0f1a1e1c3c78d7d0a261d9411784df05a61e2c3c1869b0ad6095c2ad86390d7e1d32023c00d06ee0dbc09182d300f61df43c0877f008e1dea03dc23d047e021c01780b3056601ec06ac311175902ce11e823f0482090c059402f85720aac0174087847e076c03e82ad04de2f1203ec23d047e090c6658311197901ee11e823f04862efc1378bb080cf0b541bb836f0246019c03d83310efa1e043bf845503b60a3c169877a80f71b8437286dd08aa076c14782d30dad019e0108019003e004c3bc83310045011e147845503b500be11f824104862ef41888bc8801b03540f3847b001a019c02380210032007c009802f0045019e11f873f0482090c190812b0aba0d54083806706fe11ec0108019003e004c01181e70f1a0cec16a877880cf0ddc23d80210032007c009802303ce00be3c483390f19003611f80d50e7e158c120824306420b34095855d06aa00bc11780b508f6079c193800506ae08cc11e807b0c96019c18d810702660dfc03e87a90f461e541ce828f0cbe10f4327800c80fb04cc083824104860d54119823d06721e843c987a701ee0a3c23a843d001a0d8432c821f0b8637043af407b81aa11ec03d82bf03ce072c19d82d5030d01ee1bb80d5000a021c11f8243064202d401781e706ae01ec16282d500f901ee16a807a858b04cc1178233047a0904147843d05aa003432a86391b660b1419d874a858b1ec431987ac810f08fc39f85630482090c19082cd025615741aa847b0dba1b5c370863306ee1b9203ec23f04860c8409582410e7e15741aa81e70f460cec3be407b847e1cfc2b18241059a079c3bd833b0f29003607b8657068e155c0438e07058a191403d807d00190c6e119823d04821b7c37186dd0dae0e242b8813501ee0a3c1ce843d0cbe193c2c4834700f601f404385811c0d019e11f873f0ac609041218321059a04ac2ae8355005e08bc26b847b03ce0d5c03386df0d861b8c36e86d7071215c41be828f0dca144c1a5867108f21b2a033c24303ce0f1c1da823d00ce0ce437d837d0446135408b830a80cf08fc39f85630482090c19082cd025615741aa81e70f52) (ReplayFast.packedGroup 6 0x9341498a0d142628644ef889f03d214640a685b91a8a2b0c4d04293855e0464008803b052a0bd40e2816115fe0c44149424d8022045c01d4119852e0abc008803b02320714149829505fe2b6c1f0803704de093430f859b0902291214bc119002200ec179812f071e0e4415180ed047236040e18a7114de29ac516831101c21f5a11cc1c314c104660da8011007604bc2b2814d03d20aa415782f3038606dc14b8a7114de299425481b105fa005c534823907c200dc535826f1c6a04620c6c18d0ba10abe0e181c514f10aa615182950aca04bc0a681e9054606dc15481b5038a2ad40d6820d154a0abc008803b05fe2b6c2d4826d04de054c57442af802200ec0c58d3b162d0aa6151809b004a071452f42a380220c0401d4295838a2c2a148c9ed156107060e08d84835317c40d44239871e0e4410fc40104d5020e097812d010505a60e18a7082a70e3c1c884a482330c442bf40eb8826105c43c4083956228f406c8a7080af05341d5402389b615bc011401181d6015c1c58011010605a2075c0570716004404189bf04460462041c057071600440a9897480af020c1118057044e03aa02bc22700220e3402b813f021324441ad890881070424008811910fa0894041813f10d904261c6801106ba25cc0838109044a020c09f890880ef04dc0fe807682d308944df4153827e242a08cc01107160e3408c8a0913fe0d8c44941198212225c1ad889082130d741b48a0281d700441c5838d06be270a041c01107160e34173405792e60d6c4bd402787820ecc233401180ae004408c8027051210da02bc38b07220b5c15482b1149e0a24013c01102120ac40a982c700220424158802707160e4416b828314a1009e0088109056228ac0a9801102120ac40058083005a05a4013816b04f2010411c80570b2634147278291149615d2041c01102120ac40058083052e0be452b81710052087c1888a548107004408482b114ae009c04d800b04f2010411c8357025e0e2c1c78565071a036c28380eb109a386c18484f5082a22841a38ab50b26020c68285750522393a0a9c15300230e341c88e6700220a8208cce61159d04261ab812f071604b41c68a3915da294c01281090136036c07581190f860d643e04255807e01041d14253925612dc494415382a629741588af282a70aec1578a5280230ec41dc838d0722276c15182b5002200541298d5104da095414a82bb14a2297c52a83d70512002c0a98a56852b0ad41ab8a5d0512009404d830884ab0ad41ab812d0606046412a8b0914ee2bf452e8ae70622042414a425586ae04b408c812f07160e3c15d8a5114ae291c52a831101d628ac12a8316856b0ad456c82bb149d0ad615a82b714b9095612a829487330d646a9407b8ad6115c03d4177899e13140bb439587c20e52051c0a301960c821afc9bd137e0d7c4e7439389ca142a1c4c57309190df6030870e86f701843804379809a04c21bbc423084205da08fc573023d0dce1b28d5286db17dc6dc40a3863e145c27481b08003000400480a284bb38dc12e4361826a12821a7c3650c5d0d2e2ed8154868f009c7204327880a1022002c005094d0c6e002849e862700142274307800a2aa2118c00515650816002860e83d700141d441e3800a126a054c00501510686002851a811700140454177800a0f2a085c6010bf61704304810b031208120a8c3150239050e0028d130892129a09ec2b3057230b203ec3f91a05018603e814300c20b8407f823107920edc1e283bf04321cbc09e81f303ea1b243a28223044a1bac3a387410a2a11dc2b581510e6a0e1c26f866f0cea197c2f78ac30e660b4c6df873a82a3139431481d10a1504f6170806100fa0864397814301fe08943a3874102a2145423b856b04661cd409cc4e509a2142a03ec14305c21ca40f68061027a04e460b81bd033e06fc5f1872f185201f410d821d0e721bac3a3830106c6308a0a1c2e10e5a050c0e5874503fe0546170874500c204e43a08127082a30920a1c3c9076e0f141df872d03421b22030c06101fe053c170813d02721cb43a081eb0342072c11187350d8e1d1409386eb026607fc2b7841515f61a9a079c3b7077e10a2030c0ff029e0b8409e81390e5a1ca46bc81e50d8e004c07f814f0e5a078c3978139027a07943a28d790d8e07ac39a86c102a204ec3a08127082a15bc61f8c65174e03cc0bb806102850b8609182e083c704f409c83bf0276078a170c13902762c9c0c582e102c605b457842e1827204ec5a081611661078e0f18a1f0256157410b42df89ca143216ec4f10d0108d609b8234858b147c34e42bf818603ba156c28308bd010e1c28042851f04d44f4425786c627f2121c1f1105d09062b689f0847f01bc29e423d8ada1272119c3871375087e13c836c84130cdc31641e782e211820d3c1330d6906960fe88388287050c0a081a7034a16120edc28f0bd906e62b581b8839704f409c81e483730b7c6de41a1827a04e46bc41878cfe2c1a0bdcb8502c62c7a091c3b7078a119a07fc0ff0e9208943ab8725076e0f1409c87050ea61194087c457164d040e2b584570a6d03fe392813f0e0903f62b5866880fb040c03e40fb86721402079c50308ba263206ac81308ae205a043c3f707aa068201ac035010d023e01a8085010f39c4126407d827a04ec295821680f7))))) (q (q (q (ReplayFast.packedGroup 6 0xc820a5c14b03910dfe294852506ed0a4e1f1846682970a4c35c40e9880603a2019c441029600ca07bc45701ed0de62b1850a81330264693436388020c92154c2a902310d4e2a483e9068f04bc232421588920852048c09104b50d16295884e81a700540694215842a365a1a1c0b91b050c9e5eb84f717b500060008268863b012c0ab42e785ce2c4c13f8a9a837b06f45fe431796d6334413f8cf0862b21b433588e88623020c0af42e7975a2edc13c8b2085cb217c59242af87720aba01ac035165e03745b542cb9702169a163cb771632037459242c196ee2c7a15eca8918150aae5bc8b8305562df215ac4470085038e0718234837b06f463342af878213ba069c01b01a50aa6109803a854f15140214245963e2e741398b9e809b01341224271911a19745b1827116cd0a8e5eb8a4917650a6e277812e81930324232403581c20364607400981b6267c01a861f0012166c1a34297811a096a064c30700fd00be4e381af019200ba14ac61d02390a4e2a2808a83d30c6c1a6402f805e07a41ff842485230c4c18f426b800a00ca133c329065a1f4212dc0890361096612c8bc50312312a12cc18b031e2e3212ac31b06a509261248942849b06f40e18c60849325241948946848b0c746cc40c5818a00ea0cbc477032d03de07b856b06c636f415e8d1a8473010c00082ca8097012c01d4203838225a44af845512d9073e0e3824e838321544f2845b13e906861f48549024a217450d80710355060610e89b0800300041bc416980020c9a0a1c001028504c60008b4c825f000421d41298002073a08cc00104b5041e00084a281db000454140e9800213aa049c0011769023e0008490811700042844089800212b2042c0010125020e000859880ff00040d040718002344a032c0010115015e0008088808700042b3403b800204c201bc0010956194a019c3070a1500b6000837904cd00960008445028500460a7807e80170eec1d984288003004401d8001001600cc51a400b800228f40168011007609140128a4509f2002c17a8042804b00dc000802d147a03a4012801100760bcc51d8ddb0c3e16bc124808e80670bf40008a3d01d200cc522400b800229140748a3b0926015a000c565005a01c4285812f01de05b4012801100760e2c1c7800101c203a44f684b100162b6c17f8a790582080a005c02d02da0094258801100760f7c6fa80ed001209540208e0b001604a403282ff14d50006038802d02da00a4012801100762c2c07483df0962052456985d505fe16b40418a71000237d2038c011007603a417e802d02da00942588ad3002200ec179802d02da00a401280e905460bf4258802515a201c453485971a2e0922038c44b090204a202bca35006e0462021c4b501d200cc51a80371bb6186c34286150be2187c5118a2d06160b64083849502d20464021883e80670f7c012801100760bfc1788a2d147600cc249808503020b941888a37083e0194005807109ea015c4e84181804a004401d838b071a191431f85af0d2e348414d84bc82cb03dc30941538766109a096c32b023903a61c5839104da0b5a016c12f07160e3c09685651466060404d80e9005a09b455889ed04ee14340a98ab8805b04bc0c0809b01d228cc008803b071e04b40e08ab102ca0964179802d10562af40a98344838304bc0c08a33025a070412c8ab0838300a401281c1156e08e42cb8d17049a38e455e424d80220bc401d42398052016420d8e2f02e2080e144800a83830094008803b07c2364455e82f311422b2c0b48aa6830304bc0968a6703022ac2076c02902c60d0a016c025001600b40768432830304bc077801100760bd455e8a33005200941c5838f071a0c0417f816515962adc13684930d6e0e5418a852f01620dfa0b4c3dd03810596097838b071e04b42b2850b0521020e07080828233009451a86b71489041e1c7838d146239a451d40a58bca0292076c3ef00b1023e1808a2c80b300a401f816300b100960768119154e023c56581c714ce023401281b5002200ec097856502ca07a40d883c1020e12ec564410781da023c56581c714ce004401d81b50aca0464553812f02ca07a40d6820305fe2adc0838a93179e29320b2c0ed004a023c56581c714ce06d4008803b022e100c097815b01de003a083c0ed011e2b2c0e38a6702322a9c0da812f0aca08340d6853303d20f040c0402581da023c56581c7004a2932047c0ed02322a9c0da8011007604bc1c78565071a0e44254808f001600b40a681e9035e06c400d80170a9608340b28a93020e0ebc1d883ed07d209ac1538ab715922ae455d82ab031609c455141078aca1434241408f81da046455381b5002200ec1f2808f0a96120a047c0ed071a0e3c08c8aa71cd22af41518a67025a04bc55880110076159417e8de9156e0f84008803b07160e34519825904fa023c083837e823306f4076811914cd003e0078dac823306fc008803b06022b2c076c29302d2093415180110076093417980ed023205840e1838f072208e46c08a6f062229aa076c24d023207b40fc812f071e159414a814d03d20a8c076881c852b093425a811903f2004401d812f07160e3c1c68391052603b42a5884b1092210442885130ada14e43558d4515862002149c2a3049b04640fd81ed025e0e2c1c78565071a0e44157809b0a16) (q (ReplayFast.packedGroup 6 0x147c0ac83e90a121f6c19487d709ca0d4a1f4c3e907621324232451f8c4a0e443e881ef024223720acc6470c4a056428dc5090a331f6c19482df0fad142619b83ab83de0c9611d88e082b30f94282865108521004021821502af019c13b825880470eac01183970a1210aa067c12102ae013c0ac80cf064910ae01e83fb08562baa284c3ab00460e5c16e84ad827e0a521cbcae1089a142465584ad0d662e940c4839718791426570858f089b22ec4568555085a32a2011c3ab08f6008c1048013089a047440384190a0f10b4281c16d16d1113609f82c288871f74209850284131274226847b085a110c46a87cb08fa235c45f84770411110e2218503089a037c3ef84130fb9140e0e28cf281bf07f406f843912522314280c4771531008e1d580230585110e0e28b6c8587110c00987f903f61f92011c3ab085a11ec1618013027e0474223847d10260b2c5818b0501aa04843fe854f101a11dc288802285870eac161849d893a2402161c3ab085a11ec161811d11aa1f2c46b8137001b003445f42c38a020e3c1618d73044e010c28f85030fbe1f6c3ee87b30fb2104c1ae8cee8a0707f421c892910f219b4492450187961f7c3ee845705950f2e21c845714c50eae1d583cb0a1e190c01e838a8797143c1bc82a7079513d63ed832907261f5a1e5c6430a9e0eac1e584f509ff0e4c24044f5881218941ff84d990220ca41c9880c87ff0cdc02989d31b26275a1e5c3ff075604fc1e54463880210a21e5c4630c86153c27a839111fa240c47f845719620d6c1e584d911f513d6321854f09ea1f843ed87dd08ae0ca465887d706b60da43ec84d90f6513d6198833707262462275c7d103de2372274c4e910a62032274c33103e6269226fc1f903da206440e8329103d0eae3218379098a143c1d582a70a9e12ba262c093098a133e26781f903da1f9a267c7c703de22a2257c3790a1e0a9c2078643095e024c24c83ef11aa236c46b87cb117e115c23b862c895f0de43218a63012604fc255c45b03de377222dc8e308ae239a1d5c3ab07ff0e4c20343ab8c860de428782a70a9e0eac285809309ca12ec24c8489095e2c9c22b80d506622732153c3b107c6119421483ff054d0eae2878643011610a41f383790126126428584e50a9e0eac25581f903da2c9c22d882489570eac1c883bb0612025c25583f504fa019a262c7e5114e12f60f989408977268c40381f3119512be46a83370f9512b6216829508fa32a21ddc8470c2d0eae1dd83aa88f727b457082950242004c0fd847a8613096c2c6808d06110eee13683ba8957335c0df8c72894f11dc2f540c987c6108406444a38a86022a250c50f05ee149a1d7c3af1b19111e08e8447023a231c0fb87ca893f1a3c0f989588937105c24d425791aa1f6c493892b10ea24842b5813304ad111e0ff8446893b232c0fe87d0893722b434c88bb0aaa3372199ce651a6d0af619982bd113a1fe215ec32f06761fc2159c8ad12d610544b442ab85560af415982b9180112561f4812f0a7e1192248c32d130d122e196823d0f6512264e98813065a272a240c9b7100e0cb44da447d823a11f44658415137111f620c8a90887b10f4505890d0826243a23dc1ed104511e600981ef11c9110e45d87bf0f8d073e6498bfb039e32d2083c561020d0ad622182b488d7148402144638c8e22b2230c32d11a1117e049831088bb1f5c3e78a7d0f990eae1d589e2889f1c44485444b928a22bc0fc87ec888f07d44014257813a095a1a9c3530a0d0cce4b187eb066625aa092c3b10249045608a818488830c1c54b429387620a4a212c8f5121e0cec3e943b187720ec421443bb8756109441d42ed85da189a0a9c3bb02a503ae07588a3083221da21ec8f513ce10544f243cf87820f3a186c30d06160dbc177443b8afa266216dc2db02390c8e4a48947065a1f92004c27d00110636018818c8197032c19144398026162a1fcc3671429034627680d086ab0fe445d41018202242a12ac35505ea0952139cc9916ae01046558c9116ae32641ed82730aed0c562d48c9083270cdc0298b5682030c54488401b803604040c9443796a20ae45ae443391c224ac46a8929009223ba212c33113f50eae1d58329066e20da1d5c3ab104d106e3e388bb116e25f4454415b8096056a204c6231291101e203840908361fd220fc51f0085106e20483311309105e58e817102c630ba204c40706520cdc3f844078fd6259c1968962880b35345a843fb9a4632a21fcc339116d0fc649e8ac313010b7616e8a951ba10fbe0b6816116710fb60418158825b2524096894687c305a400043dd8fda25c4196897487af306c0b58b508797240c47e836910d50f261ac836710e50f1e2b68cd2878b247c3f0832d12550f0e28e8496877b1f4c488890b10ae24221dbc8cd1192233c46a88bf0692234a1dacc3f03122e9a176c0cb05d90ece10b822a80af015c042830a87570cb44f042e185c21c221d4c2c7074b05b403343a382da2daa1cec2c1031e00d21cac395164e058c0c78b84872b2c7c0c78b5c872323f43e8832d11f10e3e46d87e103fa24c20f3cb6b19e2079c66f42c79646063c0c58b88805b08540b482c7042600b2173c271031e0b9a1c6c3ff09dd0b1e6cb817f0772290a160c2c7058101a603486a881d31a0c6b280e88717022c21442ed85da) (ReplayFast.packedGroup 6 0xa5429a402f8046000c21589ed05e601cc2168af68047000c092850f081e0554011862511aa235c1ab8aa108b22332011c155024a143c20783790c8600bc011800306ae05640ec87db012608da12fc7cf04af086c3d942378f9a1f744bf8aa10956087411387cf0f66067c20e41d9824a008c0018357005e05540ac850f081e0de432181ef012612bc47182271182219c23b8a1511c105661bc864309ea0cdc0f7809311c10556092850f005e008c001813f02aa0564408840f06ae204c550819788b220220acc05307de100c21483e30746063c592415586f2190c26c833703e6024c4d34125805e008c001812502aa056431288d506ae235c4bf86650d1a14942a588da82b3008c017812502aa000c0ac81970fb612d4294854b0fc1065e0f783250a9614020acc51b02ab13a429a412580060d5c20783e502aa049431288d50ca2235c0388aa10a82115c46d412582aa008c0ac8464805f008c092823b09ce00bc2854125897613ac0f681f9103100be011812511961f440f7802f11b9049609285350045049601181250c860de4285809309ca12ec26f8390824b008c001812502aa0e443e881ef02c7222c46e41558a6e008a092c4bb11161202011c023024a0a042874125804600f409282570c860e2a092c023007a13c4170806311961c2c3e888fd028a04dc092850f0b9232a411b823b0a1a021c1fb88dd060e19dc2188274824b00f432885110c86038e65686b30126071c04481b1011a2fe2031c03d15d6097c1fd402380c6008c071864306f204943ed832902061f5a092c3370662040c48c40e38046018c12b8519066e0cc416f89188047018c011864306f2143c071813f102214e4081c4e50085038e19b8331027e27242728de9024a0ffa011c0630006095c57b813f01c62044011853881c70cdc19880231391018e071839109ca142c071839109ca018c28640e381c604fc27f40e38006018c57b813f0902008e17980728007000c01180df85ba0b0c215844c8047000c011816302aa11ec29a801880a308342a94019896a006408e88d50f9611f446b8571026e08d419a86630ab2223a00cc4b5003201443ef81f102421f32028c4b503fa10e423c892909da103428b80991a4e04dc36d89c71312198433286950d1a040c235838e803301443ef87dd0fae00643e4405183fa10e4494871d123a04dc2b980bb1312197c33086651a8a1a543468103071e089c43c809d01c6014410e88c501be23cc23b83db08a205d40cb848d1452076413c80a682ab000c01181550501058e0018163055b1274009883303f6201a0b1c02300060554653842b02c508863e88137120215c4465803d096a178c42d824d044e120a0b1c8cb120200f425a816311f223f44658901055a23746d480991a4e23ec24189c706ba088443542ad8fa2069447e41638fa201dc47e4155895a2b82039cd1d02ba0c7c190840b1101000e1a9800300e622b40b1815507f5058e011850507ca000c03988ad12ce0d4c214840308022bac2038dc9099225944b6835b16b2058c61142758b96068c63085dd02622fe410d885a80e701cc001835309e2008c13a8b5707f632a43e888fd026e00fc11bcc21119635ac2e4850d0126139446e88f913ba378c22f8601002e16dc543824d01c900fe0148087007e08dc33e427580e6000c13a82df072109d60398003027e0b7c240407380060d4c011806387ca10a4201806300e61482137c2fb0a4d01ce0c7817a80c70f9421484010806194428883e90722232c47f8363081a149c04884c905f6240c22b81bc80070d4c2788275000605546538b57195209fc0148299017a32442ea8c99055a168464f8ba500c60ac4039415585be101a001c0230a0a0f9413a83530852100c200800315d6101c29382f7028f101413e826f16a5000e2008403114e22dc3e388b90ae60cdc6538b57184232640458029092a32ac1ed8ba5028e0aec2e680030bb219ec0aa427580460d4c12b8281070209d2140cba5031e062465580b7187909d6011835304ae35ac26684c904ea0a041da8ba71caa2ab213acb5916b609ec13a8b5116a60ab417b8b55163e0d34158818f0779095e2888257027e0fb2288c50507ca1944038858f092a32aa12bc3e50ca210a403884010a0a103c25a85110a460cc419b89190992372412b821b0a59148e25a852289d314ec11d850d09ca13a229dc23b0a1a139426f453986520cdc40643ed87da14821a9c02306a614de29a838107ca1414328853700860844204453787ca141432881a1008608541d4453587de05b40b78b6907ca097a290c3e50a0a194421480430806125459343ed87da274c22b84c913ad0fb619b84c901a90e0657b8d6b03cb08ec1f6402f87ca103c25a8651001610a447f8071080614440f28509005e1484481410382060e0228fc457059d0d4e1a980230a3e229c46a87cb11ae14ae09b89890cca1a3429284c911b5149646b86a3117d147e1a98023096a11942e48d6b098a14943ed851f0a531f742ce87b30323086c3e781910f9114960f78325099214060f78137047612ac47185011181040e2ab810288cb0f9428286510086119410845238fba142428fc4c90fc1142622b81031aae0b3a108c3e50852100c0058211099d119628283e50ca2010c24a82150aa508460f28211005d0d4e01181598c4a))) (q (ReplayFast.packedGroup 6 0xbc282800308460d1c0118421002e043c08f872100c5047e22b8b5d01b62ff4143826e821f14141a386c500c7018c00240d7805e132400b8003124e1f6c01785050046108421183471256115c5ae80db17fa0c04658871505f6001465282b503d232841a08920805f008c20780170c860de4285809309ca00bc3e587db0fba035c3f0822701c71ecc3e98367023e116454e40d78a3e1a2c34885fd0cce11746df8256805f142c2728017005e118446a402f8a16005c272864306f2024c011840f005e089c22780d7065a246c438845906ce0b3c6eb891681af103c49388e112321164167868b0bfa29f406ac21d11dd00be1bc86430126056406d80d70a16005c27284d70046103c1e2802f065a246c46f851f0d161a442fe866703ba36fc0cf8871043623aa017c0170a1613941e2800308461b1427084d70c860de404980230842103c49388e1123215ac22b822f070e147c34585fd03ba29f40ce88ef05a2244c23a8d0b0a26248442183451caa342412a8bfc8047005c45388b70f8e04dc01184cf09ce142c264802f1179008e00b80030046035428284c91172108c45e83471956037e22a88ae81ab229c059c64306f2038a011c017116e1f1c09b80031172229c03c84e51bd2032c45e800d1152142c25a8a87016601c4237802281671c04210842306fe0c6c45588b5033e0db406d8b46805f22e4452847700470d3c45740178702005c001802f07de008c24c407d93a6115c4eb402f88422bac017849880bb01fc1a38d2a8047000c210801709ce0174285802307dd01762108aeb005f175c011c4e700b9005e001802f0046143c2e48d6b098a2bdc059815d051612841ee832309920c0c22f8469002e01f454381bd1b960cb406f8455131502ce011823a80fb264c6a78cb302e22d72011c02f0046043c26784bd0fc9008e01184c9005e000c210810f0046035405980190a0a108c1a38b2700fa1fdc3fd84550fd901f6210801906f614142118347164e1084002807d056a252c4ab893b029e2cd460e814101b6171c5f183031a9901f62828423068e2c9c20782d102aa15cc4ad893f1306053c03e8ac282ab15cc2078455126a340c34886870512199c6a2840502f625bc6df818d033102ce2078323099205543fb87e70fe21f8c23b80b305c60e2206ac10f0046000c2828423093213241a380d482c702745f1410f804614140018421084600bc0e58121098613240028347021e05543fd87f70842287c41e8163164e11541ee4155826e0cb406f898b126e11dc1a78970821f108c1a384211326043c50f820f02c60352087c423068e05546a78b268047103c017864306f2142c262809309ae13941918023044e0f7408781810fee1f9c3f887b5026a0d9c6a986630bfa29f410e87e883030cb406f887f126e05d623b83f8821f0c8c4aa8499043a24e44ae8131029e02fe0cf8c16804705d401187f70ff61fc43f380bf081e1f8c24c810e80470e0c207832d198a037c4c589530ae608bc49b849908ee053c0118c2903be14c46d84175881e1fd44c98955132e261424c8cc5021e24e20accb5f037e071c5a382971655043e2b58477029e008c11985311851037e248899281ab2814593402f8702037c264813f005e000c211842101be14140ba810f068e035424c8b26821f07cc0ac89a9003213241a3810f135905d609f80df0a0a000c2108423039604842448175102215cc26184c904d60d1c06a8b27029a060403881eb1016066c3fe418183960dfc0aa417581be132401780e10006037c2828423068e072c210842304d60096012806682c7012c1b8415586e2005c11640df881e00bc32183790a16024c27281550912056440880df044e1edc09a880908b20d9c54e8d5281bf024c06a80de82b307cc4d3832d1349055604981ed03f2207c4108155044e1ee43ff847706c2206a0aac1ed012607e4410882508ae037e24c80de824b0bec68e40df88d22c9a017c02f09920e040178003084614141a380610842108c1358063804a0b1a02ec371143e012c254883c805f04fc32183790a1e103c285809309ae1394244802f1022200c40680bf00c608743fe805d1009018e2b980d500461ff2017c50f0a16139424484d70c860de4049840f005e0cb44d280b900c6273410e899b00ba26ba031c0b90ae60cb422b8023133500be272848909ae269c05c802f0302267402ec175094d00be05c848913ae15ac22b899d004711dc0a7848705c6077a00cc15d11020172006c2870a2d000e00680df001a000c00c88a7116e1f1c45683370046133c11d84e708ca142a011c8ad0f8e0cdc01e80230c860e2c287402396ae22b40118ca904fe0bf46484023807a1944214850505fa01c4200849504e50066006801908121f944a48943032614d40f9864306f2024c4a040198032003403185350bae133a00cc00d080e1394001850b099a0bcc039852708c62bda006c023005e00643e588d5026e232c08e800d11ad00660118125055a00bc5708019085a055422187de82ab04940118439005e2b8400c820914c611641034125804600bc00c8396805f008c09f8295085604741568419052a141a00cc023005e2b84092801911950496011802f15c2000c092801980320a02092cae106ae0ab448087d111fa15c409b8221073623e4331824302c500be011802f027e) (q (ReplayFast.packedGroup 6 0xf45d28189031e30f472a8caa805300a449681a511c500a60a28b5704da15cc014830f005e089c02c8045010e12d409b8c61049a2fe4512830105f60c0c4338ca7194632441b382471c0d00be2b98137007a00bc654803f009212dc0df81c711ce0d0c44a403f926200fc22b8c21195601cc052858d0d6500a62b981370052089c0228059096a018c1268087843a3842031c5e3144a237a02cccad0d66071c10e81ad17f101162b988e50cf621e2014c573026e00f40148045009332b4052848319560934512845a808b12dc0df81c711ce2d8448f402f839234aa014c0631261009646a89290fb6249c2b78025044e21d404e8133043a23bc014802f01a22462017c0f50266027405d85e301ca16cc0df85b1031229fa014cbf911aa238426e80b90d4a12d40d686b2804b249c46a8253125632b422b80a51955008e00b85790132008c09080a28047005c2bc81210046005c001802500fe00a411384c7005e1ecc279836108ea0b443ea402f802e01fc04c833910f20274279845906ce357c50b4029802e009403f8023005e02642bc80a500521f7c3f087cd08ae01243e7821b13de1eca014c3391262115c6598b5d01b62ff418082fb060632c40398c9506ca309c1fb8044804b008c00b8927004a089c263887509e611640378d5f1751009649389290ade1f6c25a892b0866029422b8b5d0436036c43a823f1215008e0178017013215e4001802500fe008c113802906721f343d9821d0f9e067c02c80871701016600b854d004e13cc0d7836718c500a63ef8879026e13cc1b38d531a86245a011c07f08d2008c4988457005201641e0826105d5009649487db11c200941138875013a04cc10e88ef033e03d40858894804b11a4012402f802e02642bc8003005e003405140b3925207f43ed40a381461f7c0f887cc814707f423c4099823a235419c87ca805f005c0178002810f11642794059996e071c0df8bfd0cf2319a017c02f00b2128c69240598af200bc0a5822702a60b1402e805909e60f2403f8459196e32c40e381bf050e2ff463382f5014501fe25c892c80b324a402c892680bb349c04c89d480b315bc162892111c2137402c846f13d6035202cc05908b2242a02cccb7043a06fc0988c66805f054c0e48d8f004a008c496893108ae32dc0df81c718ce2ff404681b3041a0b1a011c3390fba1f8425b8022805324b44988457196e06fc0e38c67052e2ff2012c92704a624ac011c457196d005e001826d09e2008c2e48d6b004a005c2628ca916ae0a6405e85cf193215ec0438c210476057200bc0250046005c01488d511ae1f2c295850e8053008c28784c900520094011850f096a005c11d802f00b214a43f0405988d202ca017c3ab0fb500a601280230a1e005c2648469077632aa012c023002e009446a87cb065a0b7c4684025802e008c01282df00f1009600b80230a1e1324012850f099212d411d82df095601641e287d70fb61f740c8848a804b008c28784cd0046143c25a85c9002e08ec16f83c508d200943ed87dd0f9a1f5c22b848b043604c43e7819f18cd0096011850f05be005c23483c5047600a4196891b08ae00945ae80db17fa177417d830318ce329464a8e071a6a0f4a014c0030046143c16f80170a1a11a4362830708620f1411d8717064a249c22b802516ba036c1ea8bfd0bba0c0c633828b192a068c0ae83d30d76309a012c4691965008e00b8003081e108c2108023004a00bc02e88d50e0e1f2c46b813700521414065807f08de1ef2065c0290f96235c46d8457084614141a38b6b01b200d438384f101ae0754066820105f6032c30281a919d9035e46385dd190a075c24c8c308053235c2b98029044e219410e88c902222332014c64306f2024c46b87cb09e209b446d845708d233d45b5803507be00a40a485d30d0a33d41ef84b11bfe334464282ff0611017601780250046005c02e84c90006005c0118025005e017425a840f01ae1414211834701661af406681c3036e032a066c5050d7a108c1a3855f019a12a41bb84450aa5032e210807102860dfc065818b17d60e9c61b40cb806a0e9c64240b3895600d40db85dd190901466428051074d017632183790126017410e8131036e0714643405d895611a4531402f804a008c00184210846005c5ab8029005e1c1c05985051a5601741a384c103c502ce2788cad07be05242e98685016614bc25f40b391ae236c031c45708d232aa017c0b30a0a34ac2a48346804b00bc01180030842108c00b802511aa1c1c3e588d7065a038446884e504d6032c6f483c1025e048446d8019118e06c422b8b4f03ae2cf2012c02f0046103c00b8025044e132432183790a16024c27280590fb6038c3ee4025805e008c0018423081e005c03184b50a0a0d1c01280d78fb61f743f084570a1208f428a825e804b108407080d70242009206bc4ab006a17740db8b4e804b038436280250009018e32183790a16024c27283c500b21f6c3ee851f0d221a2433386951b7e1ecc10d87cf0fa60d9407e405983de238419688de805f00bc2648003002e018c3ee80d7005e141401184210846103c278826d0fc20d1c22b8b5d021e0c3c0908019184e01642cb864d067d043e22b84b50fae1424245851504361f3a031c02f099200bc2828023000610842118017068e043c38d8062821f) (ReplayFast.packedGroup 6 0x11dc4624025804604dc19c800d00fe000c498845709e611a41b9834f16ba19842ab80db0d2a2ff403d801f816221e2009c00d0046000c00f8013044a1f7c27c81ab00fe15e457081c90fc2115c01284f306ca167467b82890f660dd416882a1004100963f0812703560f94213831308020c7c6e482d90fb2088c07b87b280270034011807f15be2b84001802509a6052c2798459050e0a240094025801a007c3ef840f004601fc2b9857915be2b840e487e108ae147c14382890d16145c00986a10f9a12d45b2401f881e0034011807f00060ce409b801f01c203740a584f308b22cbc16780b10d2221e433383671aa5007e011800d024e06ac00f807e804700342bc89290fb6008c01284f909f607dc07080dd165a23840928b70804b000c1128023124e0034494856f0fb6000c495845709e611a45c08b5d096a036c11f8bfd016221d2011c7db001a15e456f8ae100060894011401f8af22b7c5708003029613cc22c801e804706ac4938715125207244958457003e13e40fb80e1006a23840928b72803f06d45ae80db17fa12c464a83e70045003600181950006007c01f800d04ce00bc001801f007e0034012403f8fba1344196864306f2040c48d400d80060894006401784521eca006c26d081e007c00b8003036a211c2348289059e1a44333803f0fc236fc006403f81c212c45b1401f802e1f6c0708003044a249c485845908d22ca4111806f10e9005e00181950006005c00f8267004a00be09c87d6804b0cdc09c8390803f005c00188fd0fb60cc409c8918802f103c143828904da000c00b82d1003e1f743e987d508ea0d84006401f80060cb400f891b09a2139454b861708d2004a00fc32d026e000c00f8459059e1a443338d5306e60d9c01284e5152e11a42688012804b0f141148870803f04e42274017924e242c22c8223044a21d4234806f1751004e5ae8c9b192a32dc020869e801b088c3d94003802e003416180130f8e1fe43fb8415000600f40228ca88007003400987f70f8e005c3fc84150fea0b0c001826d0c4e007c57b807305d21fcc2fa8359195e0bcc17a82f1039d007e00b800d0c4e004c3e382c3000606ac012801f1aea01cc1f382e9007e17d200fc02f0be9004e00b800d0586004c00f843b07f622e200fc013002e0034161800304da007c5ab8ca907f60a6445d88a7116e173468280491c1a32641418314809315bc05d8def038e01da00fc013002e003416180030c4e0d5457b8073003e04dc19c807305d2263c0a689790732197c6a282d107e1007e4ca841516b6036c5fd82f905ea17d46498caf056e2e9a009c017001a0b0c009843b009222e2009c017001a0b0c001826d002601240068017003e047419c8948803f005c0068627000609b416180130356007c19c814b12f20144017cb270512101415c817a803f005c0068627000609b416180130356009400f85f5005e01466ba807307ce014201fc2d1007d00be2068955005e089c49c8883029e058a017c40d12aa054c49c821d029e14cc05f895c803f26546c78997096e353c65b4013881e22ec45388b7026e0ce401e848f1aea10046108c99034a161c1a5400d802e00bc08e801f0026204c20a881100060174223800d02420b6c281400d902600341f78d7507c6065c1d1400d888e00340a8405d802e00bc08e801f0026204c20a881100ba32a457b815100e60ba4407880908b20d646598d3b195d017600f80170092005c0d5802f0026204c00f800302a2052c4048459164e01cc144805185a20ba401fc2a11135004e00b802f023a007c009803f13a60ce401e804507f500fe00b802f023a007c20a8013000600fc6548af716b6054403980db17f60be4027828a807f007c00b8013007e012601e80459aea2baa01fc017003e004c0178151008a005c0a581ab007d011608e83390026275c0e4807d164e2d7403980db05d22ff417a835f196100fe10e8d97058d00be09f801e804b005c0a5402385f20a14148401f802e008c01285f9003e235401f822710ca1f2c46a811d0ae2087401788c8807f1f2c2fc838f023a00a44328457026e086c4648515078e0d94103402988ae04dc2b88369034e27cc1e3866509ee155c242401f802e009405980a30046000c01487df007e089c022812103861ecc3ef87d7009208742a581b70f9e2fd400f80950fb101263d984c7060201440db804880a302344ea404999060d9c3e94045844e028c02481c3036e071410e8c87008a304201fc38f08ae12dc01f80a5038606dc0288c0e807f33d41e7803f0386304201fc1b7190e14cc1068bdb03123152014c025002e008c0598029044e15cc01f40499a4e3474259805c807f07f443c821d11e600be0888206805302cc1c7845708d20f2c25a8241040d009601180170006009401487cb11ae04dc4668583117d00a601487df0ae200bc11387b3043a1f3c08887d2805f1f743ef87e108ae12dc65580a5195900a6014802f125a15c401f822710ee027c2da835d124636a453d891a807f24b409b803d125e284425b80fb10ee32b41ab835b09aa0d44491402f805200bc09082270ae600fc02484b500c6027403b887080c712d409b8bf90bc60c044388ca706ce241a024c227195a1acc0e3821d17f20116299800f01ce054c04482510f8900fe2b9891d10f202ec04e8dee805f)))) (q (q (ReplayFast.packedGroup 6 0x24cc4a7805b00220a744b0405d828e01740db860c80bf08541fa83e11b8d016e4b4887b12ce259402ac57302c90146001800907520ec407780c30d062b94593851d1aca08546cb83e1043a01360e08051031e091201fc37907ca1942019c0031aca1a0c18e8af7001210b2014c16102da04f458d400980061a0c07780c3001201dc00ccae50051002600180ef0186002400c85c91ad6117c57b401985120024211800301de03c40308019034200cc1bc80c9087e013200cc0030012018421180ef01861a0c572842101e20064060826d007e0b4402a8379015e096c0b68161166e2ccc59f81bb049d0156282804900ca0ad4026c0ad040900fe00180ef01861a0c5728b27003209b420283d902f60ae4018824b0c3e168c1688e5112a225bc0088934803300fc14480090846000c077842101e20184060851d1aca0134001801901de030c3418ae500b50126282804900c900660048423000603bc2108061018214740788d65003201360d0864306f2142c06484e1087e09541778d3b0609006607780c30d062b941ca400980061a0c6b280190512000c078851d001202bc341812d009a03bc0618ae506f602a40a58b2700be10140bd82b90a8e00c46d3404d83f607b44ac4009801200fe00186831aca006618e8af68013000c28e868302a60e340a581ab05a20ea410a8043011611fa003c01b0455000e0018007032a00640038009000600fc45b87c7117222ec1c18573009a22b420982351952197c3478219044a22ac45e88a5024211dc50e88b2809b002445b87c7026e22e42b983830032000c026868f043222ac11288bd114a048423b88b309b637f4560404d84da002445c8019000e000c0da8b571952104456383f31842013c64c403f8032001c03b402596ae32a4648827f0565008e3fb81ff133100660038003032a00243138007170e033c57b40158fd607fc4b5400d90b2061c1eb8437057205ac6134007801a0094207800900060dec003842d076200541f384290882100c01488b70f8e22e445e81370ae60e7c332868d01be0b3a00ac007004a000c0118019002a10b200cc009000622b445c88af0d5a0b2400c8a848047001c16b40158052100c00a80288033115411288bc800f000c011807d000d005624c84e7143e07342854007803209b4012840f0012000c011802f1aea0f3400a88bb116e1c0c3e388b3117220542b88055026e02ec26d86630cca029c350868d09fa0e24249847508e611c423b83ad04ba11b4003804102f22d0a00ac009004a008c026840f0806123c0d582d106e2005415286ad12f207fc3f64023801200942078029116e1f1c09b88b913121994346838908ee229200cc0230842009401f8287003100fe00184e5152e00242078029116e1f1c45c88bd026e2624332868d059e0e24168845508ea25ba011c025081e002401f814d0806123c14385170046106a01fc025081e0024014840d117622dc3e388a90ae204dc347863d00e900960048003004a101c09c82dc804b0a240048003004a00fc09c8406807f0094001803f00fa002400184d1072601e459384d106f2190c049807f0fee0f7422a82250ff501fe0f98955065a254a01fc0250012000c03f803f027201e203fc00300fb13441bc86430126126201fc26d0012000c0da8b27080a05ec15c8888804b00242168627170e00941438517004500960048627085a09b45c38003036a0a1c1768517004a01cc1748034804b093c2024023893e1fe40fa87e68013009400181950046002401f802480130094001819500460f9c01280090006154c268837900fa10a420082d70b2a0454166407d8512008a014c3ef15d5008e0018023000600a401780090aa500a600480030052105c03e82a3031e0c5a014c0030012009469583ef0aa604ec03e826d076201a40148b6b023610040bb864304721394000404d87ce35d2012c00300460092014c2250775009603f80091a56154c0128077000606d411282230432085408c8a2f0086021c014804d05ca063c0f3408785060eec0f3407f8012154c0b9802500ee000c112822304320fd4356810080f7063c193402991fe1f4447e8901120600a44354025885a0a240a5842d04da002400181b50aa6009403d83ef00fb154c0da8219030a1ab458a8cd1031e2eca03dca0719222bac58a407787f605bc281401f8582063c00f4035844a00d2012c371002a0092031c3d7192500d610c82230069012e021816909dd00d601a8015020a012a01ac15f0a5a0c42004c009006a003402d8003001200d4006802f074901760b3827704fa30aa02dcb2700a305840b6818f163500fe001803f07ca14142658346809311142248070808b04ec019403f86f20a2415340198a2e006201ac00d000600241638395005f086410a8e17145e010c0f082a8804b08640bf4023844a11a200fc03519f1005e2b5845700de0dac08985bf0b821a343588da3090d00360068468802711d40dc400d844a000a004c003001a008c03f801f001213cc00b836108ee1f22004c00d003e1f7c009802300fe2b7c00181b50fc2115c279846906ca2e0425a859d0f6602c400484fb16de304c02d83d1014100265c08cb316ba32c45fe841105fa002464a401f8046003403f8003067200fc498802508ae13cc234802f003e00d201fc4f3005e08a443c402f86c2) (q (ReplayFast.packedGroup 6 0x9c06f88b8804f00a40b6816106322cda010c4d1060201c422582110d5a0aac06e87e4803f00240018005076217a4007837b081e0b4c00f851d1aca03c406280e9094a0c0428584d7060e00f454683a10542007444d8147115d007e00182d300120ec42f4800f081e0d5c1d0836f0542226c4af88af12ee1fb449a897b12e6014c23b81b9163e2d445aa845300620cca00ec96d12ca25a44b0894f070a144c2b58475045e342a00bc7fb117a07cc4ad401392f222bc0fa8950802300ac001400f800600ac0018011001e143c00c80130006004407885e9001e011a009c0110006003c28684e509c6143c00485e90602152c009801705ce0b4c13140178fa2009c1ce801f1955004e00783810021003e001800f01e217a417f80030742003c07880030bd2045c6b280c501de030c57280090a3a000404d840f00262c9c0e988f511fe21ac00b8902801f00240018011001e006e1f380f307620c1c285801985fa17a2009c04d0775003e004800300160ec42f4840f0022004c28584e509ce00641d0801b0136045c007806701f2154c070827d0f76209c41880171069003e034803b0252034c443800e80370c2c042830c8033142c27384e5058e01a401d80d30305004e0048011000600fc2f4850507ca0c04214840100660b1c00e83a9073a1f42008c0030056004c07780c31aca0314078851d0022019c163855300120ea400c801d04fa09a421a80f9077e00e41024019815e0062008c003002603c42f482ff001200440098d650006031419e80f1000a2bdc16983f5005a006c1738901003223d427c81d100410046002801301e2000c2f4800905fe0fd400840138006004c015cd3b0bd1004e00280130752019c163855301c21f7c27d8ad70fa611643ee402791fe115c4814013800a004c03b8003074218841dd8bd919e20b5421e806f01d621aa00dc8450d5a23d2009c005000617a41d0862100360bfc17e801f004e2bdc10a802f0026084c115402787762e043ef401b800617a41b786210742001400482d3042a00b4154812b00262bdc1dd842504e223fc43588f7120618cc47d40138106056a008c89b087a2ab45d3400985aa000a002c00305aa10b2001c00301e202ac0018683000a004c0788d650012143c6b585490bba074405b83b2801300440028549000608942a280f101de030c28e8683002600246b280ad00360f0c1f0802717422112013c90111ba232c0f880588037009c00d83eb08ce0ee414d401b8f8a010a008c469000b000c4a6800301e2004c008850f0d06177415f8d6b1aca074428684e3000a085c00d400589920744115813b000a05f405440118012000c078809b002222dc45d88b910c215c44578367085e0a3c45e80f5043a22aa008c0410006147434180f10012026c0158225043a154c1638011006e24a443c892d11e6243c2b980f5021900ae02080030a3a1a0c07880090aa600ac1634041800603bc05a851d0d060024078809b1aca010445b88bb10c222a44598571026a137419583f5042a05941cf8a6d11690106001851d0d06010410e8a2f1b2e0abc0194041800603c400480130a3a08541fa8d6500820b441e183e1077634ac67881e714c610f418186ac8083000c07880090d06147407780c3009201044948879125a2454498813508ea115c1b48b448083004c0228040809307442f28107075e11fc2778032808b085409d8013000600240788497015e02a41dd822b170205f408383af060611fc021c04b05150106695807b059500ae0578011005600de02f81f111c100ae4948879125a24c4217890e80371324115401380260f8c028800301e2359415f8045157e048c02440138026014400180f10012359400d82bf01de031c168803f000203cc16680ab013600ac14e80a8805700ac47e88ff10d6015447d401b800603c4055801b05ad00ae020801d82ae154a00dc051081e0024136842108460a2401b8003057e03bc063821f00a21a0c00980f1001235940248d3f003a010c2708307013602bc054829f00360edc0158041916e22e44308055116900ae033825901f201040a2802a809301b4054403781fe1c6c1be871502ea1b9a009c0031aca016c009800100a200fc15f80f10276012401b82cc8093004c16b403780d602a2009c00301e2014402d80091aca108421182d1051233fc15f81730276103c10a804906f2142c1838255006e01940308227022e025c457890d120a242408489110776004a032c8c31216244c0ed892080c305cc09d809b060a02a41ab817d00c221bc434886310da0d24439406191da020414785b90aa215cc303820b11e1016e28e8002800f02bc05580070151014621681ab00b6014202fc32b03e2237a028c05100061a0c07780f10a3a10b41688153071a049c0d580af015602b410282a10b56107c1154051885a06ac028805b87fa0b4423f40518006054c341851d071a00ce10a80428033240446e81f111950046468811d06562352004c0330006359434180091ad6023c57b40098066000c3418061001203c4149801107ce00e411880af01560c0c17f86430a16153c2708307045605f400d4011800603c405580031aca002428e80ef01861a0c572803305260064028800b007e017c008400188020002008c0c301820184078809b015e02b4054824903620814146843500ba) (ReplayFast.packedGroup 3 0x3c00282c30016008c1118225002a105c15e812106de004c24f80170f6a28043f74005801200040078025000a0af4067800d00c609f44af4015801e013c06782bd1089002e00a88ac800b2d6c5a88b57163e09ec21b895e80030024001800500360002003c8ad04062c9a000c003000a002401f85e9004203c4180850b09ae190c07780c308be14746b28001018a007c005800f06f6103c0578a8d074202a4003809100d60b3400e81d3004e22e406f88bc804f074c1f7805d004d008600f80090006001401f83b10bd2003c20783a106de0b4c15080210a16190c02b84d709ca139c07684c5006a0074267801703a6))) (q (ReplayFast.packedGroup 2 0x160028d6500060314077851d00120004007800705a60c741328af7093622b445d832f1165001e0788003008e17a2002c0090002003c00185e905a600142878d6b0a1a07942a584e50702001c45e80ed117222bc22a8270800b0024000800f000a22b43e388af1176155419d859e800b000c2f480090002) (q (ReplayFast.packedGroup 1 0x1e00480050002003c00185e905fe03c400388ad11761f1c19d855519522da406c8c0c800f001400185e905fe03c4000800f15ee01dc15e82f100e5) (ReplayFast.packedGroup 0 0x880050002001c28780190005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22017 : (runProg 6 (evenMask 217) (s22017,get4 s22017 0) p22017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u72 Z1216 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1228 72) 88) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4960 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1416 u32 32),(R Z5809 u102 102),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u113 Z2623 113),Z7129,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3578⟩,⟨⟨Z406,(R Z5083 u86 86),Z406,Z406⟩,⟨Z1838,Z6256,Z1838,Z1838⟩,⟨Z2860,Z7622,Z2860,Z2860⟩,Z3810⟩,⟨⟨(R u79 Z658 79),(R Z5275 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z2181 106),(R Z6676 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3094,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z5395 u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2401,(R (R Z6896 u70 70) u108 108),Z2401,Z2401⟩,Z3323,Z4588⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4988 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1536 94),(R Z5870 u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2681,(R (R Z7338 u92 92) u108 108),Z2681,Z2681⟩,Z3642⟩,⟨⟨(R Z482 u42 42),Z5182,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1918 u102 102),Z6340,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2935,(R Z7665 u92 92),Z2935,Z2935⟩,Z3860⟩,⟨⟨(R u15 Z731 15),(R Z5303 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2237 u108 108),(R (R Z6721 u68 68) u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3154 127),(R Z4250 u84 84)⟩,⟨⟨Z1238,(R Z5497 u87 87),Z1238,Z1238⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z6974 u70 70) u92 92),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3378,Z4696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5030,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7432 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩,⟨⟨(R u79 Z539 79),(R (R Z5209 u84 84) u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1989,(R (R Z6475 u92 92) u108 108),Z1989,Z1989⟩,⟨Z2992,Z7742,Z2992,Z2992⟩,(R Z3911 u86 86)⟩,⟨⟨(R u18 Z878 18),(R Z5327 u86 86),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z2300,(R (R Z6781 u68 68) u92 92),Z2300,Z2300⟩,Z3209,(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z1298,(R Z5557 u102 102),Z1298,Z1298⟩,⟨(R u113 Z2534 113),(R (R Z7004 u70 70) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456,Z4916⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5057 u84 84) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨Z2778,(R (R Z7573 u92 92) u108 108),Z2778,Z2778⟩,Z3759⟩,⟨⟨Z585,(R Z5243 u84 84),Z585,Z585⟩,⟨(R Z2104 u42 42),(R Z6584 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),Z7794,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u18 Z972 18),(R Z5374 u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2357,(R (R Z6843 u68 68) u108 108),Z2357,Z2357⟩,(R u127 Z3255 127),Z4420⟩,⟨⟨Z1387,(R Z5755 u102 102),Z1387,Z1387⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7036 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3521,(R Z4936 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4970 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1470 u30 30),(R Z5813 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2634 113),Z7146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u65 Z434 65),Z5113,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 Z1856 104),(R Z6276 u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7632,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3827⟩,⟨⟨Z689,(R (R Z5280 u84 84) u102 102),Z689,Z689⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6684 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R (R Z3119 u92 92) u128 128),(R Z4214 u84 84)⟩,⟨⟨(R u18 Z1082 18),(R Z5406 u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6934 u70 70) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3327,(R Z4608 u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5013,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u94 Z1545 94),Z5930,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z7342 u92 92),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3651⟩,⟨⟨(R u106 Z489 106),(R (R Z5195 u84 84) u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1929,Z6412,Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R (R Z7679 u92 92) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩,⟨⟨(R u15 Z741 15),(R Z5308 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2247,(R (R Z6729 u68 68) u70 70),Z2247,Z2247⟩,(R u127 Z3165 127),(R Z4258 u86 86)⟩,⟨⟨(R Z1259 u17 17),(R Z5518 u120 120),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u49 Z2515 49),(R (R Z6980 u70 70) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3415,Z4716⟩⟩,⟨⟨⟨Z113,Z5042,Z113,Z113⟩,⟨(R Z1734 u42 42),(R Z6040 u70 70),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2744 113),Z7451,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩,⟨⟨(R u79 Z550 79),(R Z5223 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z2004 104),(R Z6488 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3003 106),Z7747,(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4060 u86 86)⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5336 u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2318,(R Z6808 u68 68),Z2318,Z2318⟩,(R u94 Z3221 94),(R Z4314 u87 87)⟩,⟨⟨(R Z1311 u30 30),Z5573,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2538 113),(R Z7010 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465,(R (R Z4922 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5061 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1815,Z6132,Z1815,Z1815⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z7577 u92 92),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3763⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),(R (R Z5249 u84 84) u102 102),(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨(R u106 Z2110 106),Z6600,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z7813,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4124 u84 84)⟩,⟨⟨Z979,(R (R Z5379 u86 86) u120 120),Z979,Z979⟩,⟨Z2364,(R (R Z6875 u68 68) u108 108),Z2364,Z2364⟩,(R u63 Z3265 63),Z4456⟩,⟨⟨(R (R Z1392 u92 92) u95 95),(R Z5760 u102 102),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2572 113),Z7076,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3536,(R Z4940 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4975,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1480 94),Z5853,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2658,(R Z7166 u108 108),Z2658,Z2658⟩,Z3613⟩,⟨⟨(R u65 Z446 65),(R Z5160 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1875,Z6300,Z1875,Z1875⟩,⟨Z2912,(R (R Z7647 u92 92) u108 108),Z2912,Z2912⟩,Z3831⟩,⟨⟨(R Z695 u30 30),(R (R Z5284 u84 84) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2191,Z6700,Z2191,Z2191⟩,Z3124,(R Z4230 u84 84)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R Z5411 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6941 u70 70) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3345,Z4628⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5018 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z7390 u108 108),Z2700,Z2700⟩,Z3670⟩,⟨⟨(R u106 Z504 106),(R (R Z5200 u84 84) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1933,Z6440,Z1933,Z1933⟩,⟨(R u113 Z2956 113),(R Z7683 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R Z5312 u84 84),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95)⟩,⟨Z2251,(R Z6764 u68 68),Z2251,Z2251⟩,Z3182,(R (R Z4280 u86 86) u102 102)⟩,⟨⟨Z1285,Z5528,Z1285,Z1285⟩,⟨(R u113 Z2526 113),(R Z6995 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3432,Z4732⟩⟩,⟨⟨⟨Z150,Z5046,Z150,Z150⟩,⟨(R u106 Z1753 106),(R Z6068 u70 70),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2757,Z7478,Z2757,Z2757⟩,Z3735⟩,⟨⟨(R u79 Z557 79),(R Z5229 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u72 Z2063 72) 104),Z6548,(R u104 (R u72 Z2063 72) 104),(R u104 (R u72 Z2063 72) 104)⟩,⟨(R u106 Z3007 106),(R Z7761 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4076⟩,⟨⟨Z924,(R (R Z5343 u86 86) u102 102),Z924,Z924⟩,⟨Z2344,(R (R Z6819 u68 68) u92 92),Z2344,Z2344⟩,(R u63 Z3232 63),(R Z4356 u87 87)⟩,⟨⟨(R u94 Z1333 94),Z5579,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u49 Z2543 49),(R Z7015 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3491,(R Z4927 u84 84)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5067 u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1821,(R Z6152 u108 108),Z1821,Z1821⟩,⟨(R u63 Z2808 63),Z7594,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3769⟩,⟨⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R Z5255 u84 84) u120 120),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u106 Z2167 106),Z6620,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3071,(R Z7846 u108 108),Z3071,Z3071⟩,Z4140⟩,⟨⟨(R u18 Z986 18),(R (R Z5384 u86 86) u102 102),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2378,(R Z6882 u68 68),Z2378,Z2378⟩,(R u63 Z3270 63),Z4492⟩,⟨⟨Z1398,Z5781,Z1398,Z1398⟩,⟨Z2594,Z7098,Z2594,Z2594⟩,Z3553,(R Z4946 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4981,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5858,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2667,Z7331,Z2667,Z2667⟩,Z3635⟩,⟨⟨(R u65 Z452 65),Z5170,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1894,Z6320,Z1894,Z1894⟩,⟨(R u49 Z2927 49),(R (R Z7655 u92 92) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z5299 u84 84),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z2212,(R (R Z6713 u68 68) u70 70),Z2212,Z2212⟩,(R u63 Z3140 63),(R Z4240 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5415 u86 86) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2475 u40 40),(R Z6965 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3357,Z4680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5024 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7425 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5205 u84 84) u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1943,(R Z6460 u92 92),Z1943,Z1943⟩,⟨(R Z2986 u42 42),Z7733,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5323 u86 86) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2261,(R (R Z6774 u68 68) u108 108),Z2261,Z2261⟩,(R Z3200 u30 30),(R Z4294 u86 86)⟩,⟨⟨Z1291,(R Z5548 u120 120),Z1291,Z1291⟩,⟨(R u113 Z2530 113),(R Z6999 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451,Z4908⟩⟩,⟨⟨⟨Z165,(R Z5051 u120 120),Z165,Z165⟩,⟨Z1783,(R Z6088 u70 70),Z1783,Z1783⟩,⟨Z2769,(R Z7568 u92 92),Z2769,Z2769⟩,Z3741⟩,⟨⟨Z579,(R Z5233 u84 84),Z579,Z579⟩,⟨Z2083,Z6564,Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z7774,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4098⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z5350 u86 86),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2350,(R (R Z6825 u68 68) u92 92),Z2350,Z2350⟩,(R u63 Z3241 63),(R Z4388 u102 102)⟩,⟨⟨Z1356,(R Z5584 u120 120),Z1356,Z1356⟩,⟨(R u49 Z2547 49),(R (R Z7029 u70 70) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3498,(R Z4932 u84 84)⟩⟩,⟨⟨⟨(R Z273 u8 8),(R Z5071 u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1828,Z6168,Z1828,Z1828⟩,⟨(R u63 Z2826 63),Z7599,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨(R u15 Z630 15),(R Z5271 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z2171 106),Z6660,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3087,Z7852,Z3087,Z3087⟩,Z4172⟩,⟨⟨(R Z1046 u17 17),(R (R Z5388 u86 86) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2387 106),(R Z6891 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3319,(R Z4556 u102 102)⟩,⟨⟨Z1408,(R Z5802 u102 102),Z1408,Z1408⟩,⟨(R u49 Z2609 49),(R (R Z7113 u92 92) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3572,(R Z4950 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4966,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1447,(R Z5810 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2624 113),Z7131,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨(R u1 Z414 1),(R Z5084 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 Z1845 104),Z6260,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2870,(R Z7623 u108 108),Z2870,Z2870⟩,Z3813⟩,⟨⟨(R u79 Z660 79),(R Z5276 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z2182 106),(R Z6677 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3096,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z5396 u86 86),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6899 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3324,(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4989,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5874 u68 68),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2687,(R Z7339 u92 92),Z2687,Z2687⟩,Z3644⟩,⟨⟨(R Z483 u42 42),(R Z5190 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1919 u102 102),Z6344,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z7673 u92 92) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩,⟨⟨(R u15 Z732 15),(R (R Z5304 u84 84) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2238 u108 108),(R (R Z6722 u68 68) u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3162 127),(R Z4252 u84 84)⟩,⟨⟨Z1239,Z5511,Z1239,Z1239⟩,⟨(R u49 Z2509 49),(R (R Z6976 u70 70) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3380,Z4704⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6024 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7433 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R u79 Z543 79),(R (R Z5218 u84 84) u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1990,(R (R Z6476 u92 92) u108 108),Z1990,Z1990⟩,⟨(R u106 Z2994 106),(R Z7743 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4052⟩,⟨⟨(R u18 Z879 18),(R Z5330 u86 86),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z2303,(R (R Z6788 u68 68) u108 108),Z2303,Z2303⟩,(R u94 Z3210 94),(R (R Z4304 u86 86) u120 120)⟩,⟨⟨(R u18 Z1302 18),(R Z5558 u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u113 Z2535 113),(R Z7006 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458,Z4917⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5058 u84 84) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1812,Z6112,Z1812,Z1812⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7574 u92 92),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3760⟩,⟨⟨Z587,(R (R Z5244 u84 84) u120 120),Z587,Z587⟩,⟨(R Z2105 u42 42),Z6588,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),Z7806,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4116⟩,⟨⟨(R u18 Z973 18),(R Z5376 u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2358,(R Z6846 u68 68),Z2358,Z2358⟩,(R u127 Z3257 127),Z4432⟩,⟨⟨(R (R Z1388 u92 92) u95 95),(R Z5757 u102 102),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2568 113),(R Z7056 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3524,(R (R Z4937 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4971,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1471 u30 30),(R (R Z5814 u102 102) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2635 113),Z7150,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R u65 Z437 65),Z5155,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6280,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7643 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3828⟩,⟨⟨(R Z692 u30 30),(R (R Z5281 u84 84) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6688 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128),(R Z4215 u84 84)⟩,⟨⟨(R u18 Z1083 18),(R Z5407 u86 86),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6936 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3328,(R (R Z4612 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5015,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5956 u68 68) u70 70),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2697 u84 84),Z7353,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3661⟩,⟨⟨(R u106 Z498 106),(R (R Z5196 u84 84) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1930,Z6416,Z1930,Z1930⟩,⟨(R u113 Z2952 113),(R (R Z7680 u92 92) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3873⟩,⟨⟨(R u79 Z747 79),(R Z5309 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2248,(R (R Z6736 u68 68) u92 92),Z2248,Z2248⟩,(R u127 Z3166 127),(R Z4260 u86 86)⟩,⟨⟨(R Z1260 u17 17),Z5519,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u49 Z2518 49),(R (R Z6981 u70 70) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417,Z4720⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5043,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1735,(R Z6052 u70 70),Z1735,Z1735⟩,⟨(R u113 Z2745 113),Z7459,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩,⟨⟨(R u79 Z551 79),(R Z5225 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z2009 104),(R Z6492 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3004,Z7757,Z3004,Z3004⟩,(R Z4064 u87 87)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z5337 u86 86) u120 120),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2319,(R Z6809 u68 68),Z2319,Z2319⟩,(R u94 Z3222 94),(R Z4332 u87 87)⟩,⟨⟨(R u94 Z1320 94),(R Z5574 u120 120),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2540 113),(R (R Z7011 u70 70) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3467,(R Z4923 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5063 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨(R (R Z2804 u86 86) u102 102),Z7588,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3764⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z5252 u84 84),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u106 Z2112 106),Z6608,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),Z7817,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4126 u86 86)⟩,⟨⟨Z980,(R Z5380 u86 86),Z980,Z980⟩,⟨Z2368,(R (R Z6876 u68 68) u108 108),Z2368,Z2368⟩,(R u63 Z3266 63),Z4464⟩,⟨⟨(R Z1393 u95 95),Z5766,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2573 113),(R Z7077 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3540,(R Z4942 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4976 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 Z1481 94),Z5855,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2664,Z7170,Z2664,Z2664⟩,Z3620⟩,⟨⟨(R u65 Z447 65),(R Z5161 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1885,(R Z6304 u92 92),Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R Z7649 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩,⟨⟨(R Z696 u30 30),(R Z5288 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2192,Z6704,Z2192,Z2192⟩,(R u63 Z3127 63),(R Z4232 u84 84)⟩,⟨⟨Z1141,(R (R Z5412 u86 86) u120 120),Z1141,Z1141⟩,⟨Z2454,(R (R Z6959 u70 70) u92 92),Z2454,Z2454⟩,Z3351,Z4636⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5019,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1659,(R (R Z5984 u68 68) u92 92),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z7411 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3677⟩,⟨⟨Z506,(R (R Z5202 u84 84) u86 86),Z506,Z506⟩,⟨Z1934,Z6444,Z1934,Z1934⟩,⟨(R u113 Z2958 113),(R Z7685 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨(R u15 Z759 15),(R (R Z5317 u86 86) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2252,(R Z6766 u68 68),Z2252,Z2252⟩,Z3194,(R Z4282 u86 86)⟩,⟨⟨Z1286,Z5530,Z1286,Z1286⟩,⟨(R u113 Z2527 113),(R (R Z6996 u70 70) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3433,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z161,Z5047,Z161,Z161⟩,⟨(R Z1761 u102 102),(R Z6072 u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2764,(R Z7481 u108 108),Z2764,Z2764⟩,Z3737⟩,⟨⟨Z562,(R Z5230 u84 84),Z562,Z562⟩,⟨(R u104 (R u72 Z2065 72) 104),(R Z6552 u108 108),(R u104 (R u72 Z2065 72) 104),(R u104 (R u72 Z2065 72) 104)⟩,⟨(R u106 Z3010 106),Z7764,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4086 u102 102)⟩,⟨⟨(R Z940 u17 17),(R Z5346 u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2345,(R (R Z6820 u68 68) u92 92),Z2345,Z2345⟩,(R u63 Z3234 63),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R (R Z1338 u82 82) u92 92),(R Z5581 u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u49 Z2544 49),(R Z7025 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3493,(R (R Z4928 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5068 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1822,Z6156,Z1822,Z1822⟩,⟨(R u63 Z2811 63),Z7595,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3773⟩,⟨⟨Z618,(R Z5256 u84 84),Z618,Z618⟩,⟨(R u106 Z2168 106),Z6624,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3082,(R Z7847 u108 108),Z3082,Z3082⟩,Z4152⟩,⟨⟨Z1023,(R (R Z5385 u86 86) u102 102),Z1023,Z1023⟩,⟨(R u106 Z2380 106),(R Z6883 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3272 63),Z4500⟩,⟨⟨Z1402,Z5784,Z1402,Z1402⟩,⟨(R u49 Z2595 49),Z7101,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3560,(R Z4947 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4982 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5860 u120 120),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2668,(R Z7333 u92 92),Z2668,Z2668⟩,Z3637⟩,⟨⟨Z459,Z5178,Z459,Z459⟩,⟨Z1896,Z6328,Z1896,Z1896⟩,⟨(R u49 Z2929 49),(R Z7658 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3848⟩,⟨⟨(R u15 Z726 15),(R (R Z5300 u84 84) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2214,(R (R Z6715 u68 68) u70 70),Z2214,Z2214⟩,(R u127 Z3151 127),(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R Z1154 u24 24),(R Z5425 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2477,(R Z6970 u70 70),Z2477,Z2477⟩,Z3359,(R Z4684 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5025 u102 102),Z88,Z88⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6008 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7428 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩,⟨⟨(R u15 Z519 15),(R (R Z5206 u84 84) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1944,(R Z6464 u92 92),Z1944,Z1944⟩,⟨(R Z2989 u42 42),(R Z7736 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2262,(R Z6776 u68 68),Z2262,Z2262⟩,(R Z3201 u30 30),(R Z4298 u86 86)⟩,⟨⟨Z1292,Z5549,Z1292,Z1292⟩,⟨(R u113 Z2531 113),(R Z7000 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452,Z4911⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5052,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1786,(R Z6092 u70 70),Z1786,Z1786⟩,⟨Z2773,(R Z7569 u92 92),Z2773,Z2773⟩,Z3746⟩,⟨⟨Z580,(R Z5234 u84 84),Z580,Z580⟩,⟨Z2095,Z6568,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z7775,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4100⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5351 u86 86),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2351,(R (R Z6826 u68 68) u92 92),Z2351,Z2351⟩,(R u63 Z3247 63),Z4400⟩,⟨⟨Z1363,Z5586,Z1363,Z1363⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7030 u70 70) u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3505,(R Z4933 u84 84)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5078 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1832,Z6236,Z1832,Z1832⟩,⟨(R u127 Z2846 127),Z7604,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3797⟩,⟨⟨(R u15 Z632 15),(R Z5272 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u106 Z2172 106),Z6664,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3091,Z4176⟩,⟨⟨(R Z1048 u17 17),(R (R Z5389 u86 86) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2390,(R Z6892 u70 70),Z2390,Z2390⟩,Z3320,Z4560⟩,⟨⟨Z1409,(R Z5803 u102 102),Z1409,Z1409⟩,⟨(R u49 Z2610 49),(R Z7115 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3574,(R Z4951 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1468 u30 30),(R (R Z5811 u102 102) u120 120),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2632 113),Z7135,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3581⟩,⟨⟨(R u1 Z415 1),(R Z5106 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1847,Z6264,Z1847,Z1847⟩,⟨(R Z2880 u40 40),(R Z7625 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3823⟩,⟨⟨Z669,(R (R Z5277 u84 84) u102 102),Z669,Z669⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6679 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3099,(R (R Z4194 u84 84) u87 87)⟩,⟨⟨(R Z1074 u86 86),(R Z5404 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6920 u70 70) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5882,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2694 u120 120),(R Z7340 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3647⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5193 u84 84) u86 86) u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1920 u102 102),Z6348,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7676 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩,⟨⟨(R u15 Z734 15),(R Z5305 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2240 u108 108),(R (R (R Z6726 u68 68) u70 70) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3163 127),(R (R Z4254 u86 86) u87 87)⟩,⟨⟨Z1241,Z5515,Z1241,Z1241⟩,⟨(R u49 Z2511 49),(R (R (R Z6977 u70 70) u92 92) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3412,Z4708⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5034,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1712,(R Z6028 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z7444,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩,⟨⟨(R u79 Z544 79),(R (R Z5220 u84 84) u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z2001 u40 40),(R Z6480 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2995,Z7744,Z2995,Z2995⟩,(R Z4054 u84 84)⟩,⟨⟨(R u18 Z882 18),(R (R Z5331 u86 86) u102 102),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z2304,(R Z6791 u68 68),Z2304,Z2304⟩,(R u94 Z3212 94),(R Z4306 u86 86)⟩,⟨⟨(R u18 Z1303 18),Z5564,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u113 Z2536 113),(R Z7007 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460,Z4920⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5059 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1813,Z6120,Z1813,Z1813⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7575 u92 92),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3761⟩,⟨⟨Z588,(R Z5245 u84 84),Z588,Z588⟩,⟨(R Z2107 u42 42),Z6592,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z7807,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4120⟩,⟨⟨(R u18 Z974 18),(R Z5377 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2362,(R (R Z6851 u68 68) u108 108),Z2362,Z2362⟩,(R u127 Z3258 127),(R Z4436 u102 102)⟩,⟨⟨(R (R Z1389 u92 92) u95 95),(R (R Z5758 u102 102) u120 120),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2569 113),Z7069,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3525,(R Z4938 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4973,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u94 Z1478 94),Z5826,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2636 113),(R Z7164 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u65 Z440 65),(R Z5157 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1871,Z6288,Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7644 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3829⟩,⟨⟨Z693,(R (R (R Z5282 u84 84) u102 102) u120 120),Z693,Z693⟩,⟨(R (R u106 Z2188 106) u108 108),Z6692,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z4216 u84 84)⟩,⟨⟨Z1086,(R Z5408 u86 86),Z1086,Z1086⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6937 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3331,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2698 u84 84) u120 120),Z7354,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3666⟩,⟨⟨(R u106 Z500 106),(R (R Z5198 u84 84) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1931,Z6420,Z1931,Z1931⟩,⟨(R u113 Z2953 113),(R (R Z7681 u92 92) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩,⟨⟨(R u79 Z750 79),(R (R Z5310 u84 84) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2249,(R Z6745 u68 68),Z2249,Z2249⟩,Z3175,(R Z4262 u86 86)⟩,⟨⟨Z1282,Z5520,Z1282,Z1282⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6992 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3418,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5044 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1736 u42 42),(R (R Z6056 u70 70) u92 92),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2753,Z7460,Z2753,Z2753⟩,Z3729⟩,⟨⟨(R u79 Z555 79),(R (R Z5226 u84 84) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2029 u71 71),Z6536,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u106 Z3005 106),Z7758,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4068⟩,⟨⟨Z917,(R Z5338 u86 86),Z917,Z917⟩,⟨Z2342,(R (R Z6813 u68 68) u108 108),Z2342,Z2342⟩,(R u94 Z3223 94),(R (R Z4336 u87 87) u102 102)⟩,⟨⟨(R u94 Z1321 94),Z5576,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2541,(R Z7012 u70 70),Z2541,Z2541⟩,Z3488,(R Z4924 u84 84)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5064 u84 84) u102 102),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1818,Z6140,Z1818,Z1818⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7589,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3765⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5253 u84 84),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u106 Z2113 106),(R Z6612 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R Z7835 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4132 u87 87)⟩,⟨⟨(R u18 Z984 18),(R Z5381 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2370 u42 42),(R (R Z6877 u68 68) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3267 63),Z4468⟩,⟨⟨Z1396,Z5775,Z1396,Z1396⟩,⟨(R u113 Z2575 113),(R Z7095 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3542,(R (R Z4943 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4977,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1482 94),Z5856,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2665,(R Z7295 u92 92),Z2665,Z2665⟩,Z3632⟩,⟨⟨(R u65 Z449 65),(R Z5163 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1886,Z6312,Z1886,Z1886⟩,⟨(R u49 Z2921 49),(R Z7650 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3841⟩,⟨⟨(R Z697 u30 30),(R Z5290 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2197,Z6708,Z2197,Z2197⟩,(R u63 Z3128 63),(R Z4238 u84 84)⟩,⟨⟨Z1142,(R Z5413 u86 86),Z1142,Z1142⟩,⟨Z2466,(R Z6961 u70 70),Z2466,Z2466⟩,Z3352,Z4644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5992 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z7417,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680⟩,⟨⟨Z512,(R (R Z5203 u84 84) u86 86),Z512,Z512⟩,⟨Z1941,Z6448,Z1941,Z1941⟩,⟨Z2965,(R Z7686 u92 92),Z2965,Z2965⟩,Z3880⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5318 u86 86) u87 87) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2259,(R (R Z6767 u68 68) u92 92),Z2259,Z2259⟩,Z3198,(R Z4290 u86 86)⟩,⟨⟨Z1288,Z5545,Z1288,Z1288⟩,⟨(R u113 Z2528 113),(R Z6997 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3434,(R Z4905 u86 86)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5049,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1765,(R Z6080 u70 70),Z1765,Z1765⟩,⟨Z2767,(R Z7482 u108 108),Z2767,Z2767⟩,Z3738⟩,⟨⟨Z565,(R Z5231 u84 84),Z565,Z565⟩,⟨(R u104 (R u72 Z2074 72) 104),Z6556,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z3013,Z7766,Z3013,Z3013⟩,(R Z4088 u102 102)⟩,⟨⟨(R Z941 u17 17),(R Z5348 u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2347,(R (R Z6821 u68 68) u92 92),Z2347,Z2347⟩,(R u63 Z3237 63),(R Z4364 u87 87)⟩,⟨⟨Z1341,Z5582,Z1341,Z1341⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7026 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3495,(R Z4929 u84 84)⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z5069 u84 84),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1826,Z6160,Z1826,Z1826⟩,⟨(R u63 Z2814 63),Z7596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩,⟨⟨(R u15 Z621 15),(R (R Z5268 u84 84) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z2169 106),Z6628,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3085,(R Z7848 u108 108),Z3085,Z3085⟩,(R Z4156 u102 102)⟩,⟨⟨Z1025,(R (R Z5386 u86 86) u102 102),Z1025,Z1025⟩,⟨(R u106 Z2381 106),(R Z6888 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3317,Z4508⟩,⟨⟨Z1403,(R Z5787 u120 120),Z1403,Z1403⟩,⟨(R u49 Z2597 49),(R Z7102 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3563,(R Z4948 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4985,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5864,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2670,(R Z7335 u92 92),Z2670,Z2670⟩,Z3639⟩,⟨⟨Z471,Z5179,Z471,Z471⟩,⟨Z1912,(R Z6332 u108 108),Z1912,Z1912⟩,⟨(R u49 Z2930 49),(R Z7661 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩,⟨⟨(R u15 Z728 15),(R Z5301 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2235,(R (R Z6716 u68 68) u70 70),Z2235,Z2235⟩,(R u127 Z3152 127),(R Z4247 u84 84)⟩,⟨⟨Z1235,(R Z5427 u87 87),Z1235,Z1235⟩,⟨(R Z2478 u40 40),(R (R Z6972 u70 70) u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3372,Z4688⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5027 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6012 u68 68) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7429 u92 92) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩,⟨⟨(R u15 Z524 15),(R (R Z5207 u84 84) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1948 u40 40),(R Z6472 u92 92),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2990 u42 42),Z7739,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5325 u86 86) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2264 u42 42),(R Z6777 u68 68),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3203 u30 30),(R Z4299 u86 86)⟩,⟨⟨(R u18 Z1296 18),(R Z5554 u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u113 Z2532 113),(R Z7001 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3454,(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5053,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1788,(R Z6096 u70 70),Z1788,Z1788⟩,⟨Z2774,(R Z7570 u92 92),Z2774,Z2774⟩,Z3756⟩,⟨⟨Z581,(R Z5237 u84 84),Z581,Z581⟩,⟨Z2096,Z6572,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z7788 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4104⟩,⟨⟨(R Z967 u84 84),(R Z5359 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2352,(R (R Z6827 u68 68) u92 92),Z2352,Z2352⟩,(R u127 Z3253 127),Z4404⟩,⟨⟨Z1364,Z5611,Z1364,Z1364⟩,⟨(R u49 Z2549 49),(R Z7032 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506,(R (R Z4934 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z5079 u86 86) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1833,Z6244,Z1833,Z1833⟩,⟨(R u127 Z2849 127),Z7611,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩,⟨⟨(R u15 Z634 15),(R Z5273 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z2179 106),Z6668,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3092,Z4184⟩,⟨⟨Z1069,(R Z5391 u86 86),Z1069,Z1069⟩,⟨(R u106 Z2393 106),(R Z6893 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3321,Z4572⟩,⟨⟨Z1410,(R Z5805 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2621 113),(R Z7116 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575,(R Z4952 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4969,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1469 u30 30),(R Z5812 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2633 113),Z7137,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u1 Z426 1),Z5109,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u104 Z1850 104),Z6272,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2881 u24 24),(R Z7626 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3826⟩,⟨⟨Z671,(R (R Z5279 u84 84) u102 102),Z671,Z671⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6680 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R (R Z3118 u108 108) u128 128),(R Z4198 u84 84)⟩,⟨⟨(R Z1075 u87 87),(R (R Z5405 u86 86) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6929 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3326,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5012 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5914,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7341 u92 92),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3649⟩,⟨⟨(R Z485 u42 42),(R (R Z5194 u84 84) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1923,(R Z6404 u92 92),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R (R Z7678 u92 92) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩,⟨⟨(R u15 Z737 15),(R (R Z5307 u84 84) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2241,(R (R Z6728 u68 68) u70 70),Z2241,Z2241⟩,(R u127 Z3164 127),(R (R Z4256 u86 86) u87 87)⟩,⟨⟨Z1242,Z5517,Z1242,Z1242⟩,⟨(R u49 Z2514 49),(R (R Z6979 u70 70) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3413,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5035,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1733 u42 42),(R Z6032 u70 70),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2743 113),Z7447,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R u79 Z545 79),(R Z5222 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z2002 u40 40),(R Z6484 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z2997 106),Z7746,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4058 u86 86)⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z5334 u86 86),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z2317,(R (R Z6806 u68 68) u92 92),Z2317,Z2317⟩,Z3220,(R Z4310 u86 86)⟩,⟨⟨(R u18 Z1308 18),Z5572,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u113 Z2537 113),(R Z7008 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462,(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5060 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1814,(R Z6124 u92 92),Z1814,Z1814⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z7576 u92 92),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3762⟩,⟨⟨Z590,(R Z5246 u84 84),Z590,Z590⟩,⟨(R Z2108 u42 42),Z6596,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),(R Z7810 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4122 u84 84)⟩,⟨⟨Z978,(R Z5378 u86 86),Z978,Z978⟩,⟨Z2363,(R Z6854 u68 68),Z2363,Z2363⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),Z4448⟩,⟨⟨(R (R Z1390 u92 92) u95 95),(R Z5759 u102 102),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2570 113),Z7073,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3528,(R Z4939 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4974,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1479 94),Z5833,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2647,(R Z7165 u108 108),Z2647,Z2647⟩,Z3596⟩,⟨⟨(R u65 Z441 65),(R Z5159 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1873,Z6292,Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7646 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R Z694 u30 30),(R (R Z5283 u84 84) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R u18 Z1095 18),(R Z5410 u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6940 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3341,(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5017,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5968 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z7389 u108 108),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3668⟩,⟨⟨(R u106 Z501 106),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1932,Z6436,Z1932,Z1932⟩,⟨(R u113 Z2955 113),(R Z7682 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩,⟨⟨(R u79 Z753 79),(R (R Z5311 u84 84) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2250,(R Z6746 u68 68),Z2250,Z2250⟩,Z3177,(R Z4266 u86 86)⟩,⟨⟨Z1283,Z5526,Z1283,Z1283⟩,⟨(R u113 Z2525 113),(R Z6993 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5045,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1737 u42 42),(R Z6064 u70 70),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2755,Z7477,Z2755,Z2755⟩,Z3733⟩,⟨⟨(R u79 Z556 79),(R Z5227 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z2061 104),Z6540,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3006,(R Z7760 u108 108),Z3006,Z3006⟩,Z4072⟩,⟨⟨Z922,(R Z5342 u86 86),Z922,Z922⟩,⟨Z2343,(R Z6816 u68 68),Z2343,Z2343⟩,(R Z3224 u128 128),(R Z4348 u87 87)⟩,⟨⟨Z1324,Z5577,Z1324,Z1324⟩,⟨(R u49 Z2542 49),(R Z7014 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3489,(R Z4925 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5065 u84 84),Z267,Z267⟩,⟨Z1820,Z6148,Z1820,Z1820⟩,⟨Z2806,Z7591,Z2806,Z2806⟩,Z3767⟩,⟨⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R Z5254 u84 84),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108)⟩,⟨Z2135,Z6616,Z2135,Z2135⟩,⟨Z3068,(R Z7843 u108 108),Z3068,Z3068⟩,Z4136⟩,⟨⟨(R u18 Z985 18),(R (R Z5382 u86 86) u102 102),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u106 Z2375 106),(R Z6881 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3269 63),(R Z4480 u102 102)⟩,⟨⟨Z1397,Z5777,Z1397,Z1397⟩,⟨(R Z2593 u82 82),Z7097,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3543,(R Z4944 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1499 u95 95),(R Z5857 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2666,(R Z7320 u92 92),Z2666,Z2666⟩,Z3633⟩,⟨⟨(R u65 Z450 65),(R Z5164 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1893,Z6316,Z1893,Z1893⟩,⟨(R u49 Z2926 49),(R Z7652 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3842⟩,⟨⟨(R u94 Z716 94),(R Z5298 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2198,Z6712,Z2198,Z2198⟩,(R u63 Z3136 63),(R Z4239 u84 84)⟩,⟨⟨(R Z1151 u24 24),(R Z5414 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2467,(R Z6962 u70 70),Z2467,Z2467⟩,Z3355,Z4676⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5023 u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5996 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),(R Z7418 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3682⟩,⟨⟨(R u15 Z517 15),(R (R Z5204 u84 84) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1942,(R Z6456 u92 92),Z1942,Z1942⟩,⟨Z2978,(R Z7687 u92 92),Z2978,Z2978⟩,Z3881⟩,⟨⟨(R u15 Z765 15),(R (R Z5321 u86 86) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2260,(R Z6769 u68 68),Z2260,Z2260⟩,(R Z3199 u30 30),(R Z4292 u86 86)⟩,⟨⟨(R u18 Z1290 18),Z5547,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u113 Z2529 113),(R Z6998 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3437,Z4907⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5050,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1770,(R (R Z6084 u70 70) u108 108),Z1770,Z1770⟩,⟨Z2768,Z7486,Z2768,Z2768⟩,Z3739⟩,⟨⟨Z574,(R (R Z5232 u84 84) u120 120),Z574,Z574⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6560,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z3018,Z7768,Z3018,Z3018⟩,Z4092⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5349 u86 86) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2348,(R (R (R Z6824 u68 68) u92 92) u108 108),Z2348,Z2348⟩,(R u63 Z3238 63),(R Z4366 u87 87)⟩,⟨⟨Z1343,Z5583,Z1343,Z1343⟩,⟨(R u49 Z2546 49),(R (R Z7028 u70 70) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3496,(R Z4931 u84 84)⟩⟩,⟨⟨⟨Z272,(R (R Z5070 u84 84) u120 120),Z272,Z272⟩,⟨Z1827,Z6164,Z1827,Z1827⟩,⟨(R u63 Z2815 63),Z7597,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3793⟩,⟨⟨(R u15 Z622 15),(R Z5269 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z2170 106),(R Z6656 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,Z7851,Z3086,Z3086⟩,Z4168⟩,⟨⟨Z1038,(R (R (R Z5387 u86 86) u102 102) u120 120),Z1038,Z1038⟩,⟨(R u106 Z2386 106),(R (R Z6889 u70 70) u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3318,Z4512⟩,⟨⟨Z1404,(R Z5790 u102 102),Z1404,Z1404⟩,⟨(R u49 Z2598 49),Z7105,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3566,(R (R Z4949 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4987,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1533 94),(R Z5869 u120 120),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2671,(R Z7337 u92 92),Z2671,Z2671⟩,Z3641⟩,⟨⟨(R Z481 u42 42),Z5181,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1917,Z6336,Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R (R Z7662 u92 92) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩,⟨⟨(R u15 Z729 15),(R Z5302 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z2236 u108 108),(R (R (R Z6719 u68 68) u70 70) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3153 127),(R Z4248 u84 84)⟩,⟨⟨Z1236,(R Z5429 u87 87),Z1236,Z1236⟩,⟨(R Z2479 u40 40),(R (R Z6973 u70 70) u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3375,Z4692⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5028 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6016 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7431 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩,⟨⟨(R u15 Z531 15),(R (R Z5208 u84 84) u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1977,(R (R Z6473 u92 92) u108 108),Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z7740,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3886⟩,⟨⟨(R u18 Z875 18),(R (R Z5326 u86 86) u87 87),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z2266 u42 42),(R Z6778 u68 68),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3208,(R Z4300 u86 86)⟩,⟨⟨(R u18 Z1297 18),(R Z5555 u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u113 Z2533 113),(R Z7003 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3455,Z4915⟩⟩,⟨⟨⟨Z194,(R Z5054 u120 120),Z194,Z194⟩,⟨Z1789,(R Z6100 u70 70),Z1789,Z1789⟩,⟨Z2776,(R Z7572 u92 92),Z2776,Z2776⟩,Z3758⟩,⟨⟨Z582,(R Z5241 u84 84),Z582,Z582⟩,⟨Z2102,Z6580,Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R Z7789 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4108⟩,⟨⟨(R Z969 u87 87),(R (R Z5373 u86 86) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2356,(R (R Z6828 u68 68) u92 92),Z2356,Z2356⟩,(R u127 Z3254 127),Z4408⟩,⟨⟨Z1366,Z5641,Z1366,Z1366⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7034 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3517,(R Z4935 u84 84)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5082 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1834,(R Z6248 u92 92),Z1834,Z1834⟩,⟨(R (R Z2855 u87 87) u120 120),Z7621,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3800⟩,⟨⟨(R u79 Z648 79),(R (R Z5274 u84 84) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z2180 106),Z6672,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3093,Z4188⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z5392 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2398 u102 102),(R Z6895 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3322,(R Z4580 u120 120)⟩,⟨⟨Z1414,(R Z5807 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2622 113),Z7128,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3577,(R Z4953 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22017 ok22017)
