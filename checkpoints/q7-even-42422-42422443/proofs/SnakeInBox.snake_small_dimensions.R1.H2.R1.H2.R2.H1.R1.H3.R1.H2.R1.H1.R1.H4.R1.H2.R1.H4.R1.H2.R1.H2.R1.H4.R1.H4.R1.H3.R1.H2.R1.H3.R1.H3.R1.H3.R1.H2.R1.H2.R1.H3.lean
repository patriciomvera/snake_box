import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s18982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 983056) (lf 90117) (lf 90117)) (node (lf 67623924949035) (lf 972886377069330440) (lf 67623924949035) (lf 67623924949035)) (lf 7852597349) (lf 3473729)) (node (node (lf 1155085) (lf 14630469696) (lf 1155085) (lf 1155085)) (node (lf 8486466154191170060422) (lf 882786897804951572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 3424633)) (node (node (lf 1777825) (lf 8265123242996786741326) (lf 1777825) (lf 1777825)) (node (lf 1071978770998050958) (lf 107763548586026) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315739) (lf 1135014318951071772)) (node (node (lf 8191210140627507527822) (lf 11946156082) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138003542139091) (lf 9003074065242245660740) (lf 138003542139091) (lf 138003542139091)) (lf 3162371) (lf 117660831105088))) (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (node (lf 16980091067) (lf 81373255860236) (lf 16980091067) (lf 16980091067)) (lf 7986798663) (lf 3342667)) (node (node (lf 1171471) (lf 13691125836) (lf 1171471) (lf 1171471)) (node (lf 118760746303684) (lf 120956212019220) (lf 118760746303684) (lf 118760746303684)) (lf 16577880243) (lf 10939293712)) (node (node (lf 8043618171440365453450) (lf 14765514760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7852417093) (lf 118759201898546) (lf 7852417093) (lf 7852417093)) (lf 139105067245789) (lf 13087752250)) (node (node (lf 1400995) (lf 14094426194) (lf 1400995) (lf 1400995)) (node (lf 123709890863261) (lf 990907380299087946) (lf 123709890863261) (lf 123709890863261)) (lf 3244301) (lf 1135017065582231587))) (node (node (node (lf 13221601413) (lf 7896125283639350624284) (lf 13221601413) (lf 13221601413)) (node (lf 614467) (lf 108861046964236) (lf 614467) (lf 614467)) (lf 7315742795) (lf 3391835)) (node (node (lf 5570453523) (lf 15033303136) (lf 5570453523) (lf 5570453523)) (node (lf 8634004080183119200394) (lf 120959835652132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16913440996) (lf 10939269136)) (node (node (lf 121506840682645) (lf 1098983321835044876) (lf 121506840682645) (lf 121506840682645)) (node (lf 119311441748167) (lf 134153036005436) (lf 119311441748167) (lf 119311441748167)) (lf 1056891) (lf 1335408)) (node (node (lf 10994736874783047434250) (lf 16375513151) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843297) (lf 16375513192) (lf 1843297) (lf 1843297)) (lf 3522847) (lf 981902379597906006))) (node (node (node (lf 1138699) (lf 12482723894) (lf 1138699) (lf 1138699)) (node (lf 1026930679425286276) (lf 882786895388770324) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13429788193594314408036) (lf 3178857)) (node (node (lf 85771907383428) (lf 1135030259721961536) (lf 85771907383428) (lf 85771907383428)) (node (lf 130305886822541) (lf 12616957990) (lf 130305886822541) (lf 130305886822541)) (lf 13872528070710259515496) (lf 878304192388087836)) (node (node (lf 221207) (lf 778276) (lf 221207) (lf 221207)) (node (lf 6510288969) (lf 13154189380) (lf 6510288969) (lf 6510288969)) (lf 1958111) (lf 900827140340645946)) (node (node (lf 63225878437907) (lf 1098959680723648520) (lf 63225878437907) (lf 63225878437907)) (lf 942115) (lf 3359023) (lf 138551552344176)))) (node (node (node (node (lf 155659) (lf 112155286831120) (lf 155659) (lf 155659)) (node (lf 9224227824150620029098) (lf 1802248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315693637) (lf 3178821)) (node (node (lf 42332338626565) (lf 16912449600) (lf 42332338626565) (lf 42332338626565)) (node (lf 57729259987013) (lf 115458653700116) (lf 57729259987013) (lf 57729259987013)) (lf 1657395039200723052) (lf 3219847)) (node (node (lf 6107144219) (lf 1135030259722158176) (lf 6107144219) (lf 6107144219)) (node (lf 5839151123) (lf 11409358890) (lf 5839151123) (lf 5839151123)) (lf 2072701) (lf 13086752814)) (node (node (lf 6509830173) (lf 1004413780731969604) (lf 6509830173) (lf 6509830173)) (node (lf 9224371956933029675210) (lf 13288407110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443) (lf 123158389325888))) (node (node (node (lf 7158066364012550996100) (lf 10469900316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564735) (lf 909804095509135372) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3457359)) (node (node (lf 3154239495) (lf 123159127523406) (lf 3154239495) (lf 3154239495)) (node (lf 50033081294923) (lf 311332) (lf 50033081294923) (lf 50033081294923)) (lf 9224480056519836713138) (lf 112163272884259)) (node (node (lf 33537319477269) (lf 1004384090159480844) (lf 33537319477269) (lf 33537319477269)) (node (lf 5973254165) (lf 990910677223407666) (lf 5973254165) (lf 5973254165)) (lf 141304224719069) (lf 13422362659)) (node (node (lf 1315106069256880132) (lf 14496292952) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1008927827197264028) (lf 14765670482) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3457297) (lf 981896882039767116))) (node (node (node (lf 1543577607) (lf 9298167905236374257692) (lf 1543577607) (lf 1543577607)) (node (lf 1663171) (lf 118756651761676) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 3375457)) (node (node (lf 14161191059) (lf 16912449648) (lf 14161191059) (lf 14161191059)) (node (lf 59928551710789) (lf 852004) (lf 59928551710789) (lf 59928551710789)) (lf 8121147479) (lf 117660831105040)) (node (node (lf 103914386137229) (lf 882810540257738772) (lf 103914386137229) (lf 103914386137229)) (node (lf 119311441649815) (lf 120958896373820) (lf 119311441649815) (lf 119311441649815)) (lf 115457138689183988937637950) (lf 16912769148)) (node (node (lf 1400973) (lf 134153237332072) (lf 1400973) (lf 1400973)) (node (lf 1585337444088922144) (lf 8707836095766389784658) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3260709) (lf 1135024766928781398))) (node (node (node (lf 2885902347) (lf 16912449590) (lf 2885902347) (lf 2885902347)) (node (lf 98531217821735768226848834) (lf 882786895388786708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13429788193594314358860) (lf 3309933)) (node (node (lf 5838921751) (lf 918844283200045128) (lf 5838921751) (lf 5838921751)) (node (lf 1062970472097464460) (lf 1098986069003108390) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8389615731) (lf 918823944650850332)) (node (node (lf 1319067) (lf 1564710) (lf 1319067) (lf 1319067)) (node (lf 12691900407449987498056) (lf 990907379896434756) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 8658067577) (lf 981891933633462330)) (node (node (lf 102266595197074) (lf 11408850952) (lf 102266595197074) (lf 102266595197074)) (lf 1990885) (lf 3162419) (lf 918820090991050768)))) (node (node (node (node (lf 1138821) (lf 138546787123216) (lf 1138821) (lf 1138821)) (node (lf 1548349) (lf 972892974139195400) (lf 1548349) (lf 1548349)) (lf 6778560549) (lf 3162439)) (node (node (lf 9887797112474035109892) (lf 119860189937736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 57729259986953) (lf 129752305074196) (lf 57729259986953) (lf 57729259986953)) (lf 7852679219) (lf 3539325)) (node (node (lf 10537361555) (lf 105013292728328) (lf 10537361555) (lf 10537361555)) (node (lf 133605361344659) (lf 1098999266766913578) (lf 133605361344659) (lf 133605361344659)) (lf 70926889558125) (lf 119859854393390)) (node (node (lf 1319069) (lf 14966882372) (lf 1319069) (lf 1319069)) (node (lf 9224371956382669815962) (lf 945864780378947654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707) (lf 13087211584))) (node (node (node (lf 2483101701) (lf 8264979100320919928860) (lf 2483101701) (lf 2483101701)) (node (lf 516143) (lf 6936777489418304241676) (lf 516143) (lf 516143)) (lf 66528037642313) (lf 3342675)) (node (node (lf 113259295359110) (lf 123159664394326) (lf 113259295359110) (lf 113259295359110)) (node (lf 99739700883462732043010058) (lf 12616957988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8389599349) (lf 89620666875920)) (node (node (lf 10478020867438799962124) (lf 909832137485139980) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1531287650886516756) (lf 9002893916859104002108) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 139104664527069) (lf 13690830915)) (node (node (lf 56628540203047) (lf 1827036) (lf 56628540203047) (lf 56628540203047)) (node (lf 794719) (lf 14765719640) (lf 794719) (lf 794719)) (lf 3293461) (lf 112163273244748))) (node (node (node (lf 13355835527) (lf 13422362670) (lf 13355835527) (lf 13355835527)) (node (lf 6778626117) (lf 134149814779916) (lf 6778626117) (lf 6778626117)) (lf 16040943787) (lf 3490145)) (node (node (lf 14161240211) (lf 102262634971194) (lf 14161240211) (lf 14161240211)) (node (lf 1495237412451287052) (lf 120960775290916) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986667575) (lf 13087146000)) (node (node (lf 6936696433977169445004) (lf 14966489108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9076798002144061472918) (lf 108864805060676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105567) (lf 113262784528438)) (node (node (lf 1941645) (lf 882782497342062600) (lf 1941645) (lf 1941645)) (node (lf 1153045214564942040) (lf 1098993765584797778) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211559) (lf 1135026965952036954))) (node (node (node (lf 11476770955) (lf 123157785346106) (lf 11476770955) (lf 11476770955)) (node (lf 118211393167559) (lf 93468420816916) (lf 118211393167559) (lf 118211393167559)) (lf 15906676941) (lf 3457393)) (node (node (lf 14429642899) (lf 9298122893429356281928) (lf 14429642899) (lf 14429642899)) (node (lf 61028197556295) (lf 14496235558) (lf 61028197556295) (lf 61028197556295)) (lf 8255332443) (lf 963877533110681628)) (node (node (lf 1826977) (lf 909832139498405930) (lf 1826977) (lf 1826977)) (node (lf 15101272265) (lf 990910678431367236) (lf 15101272265) (lf 15101272265)) (lf 8658034801) (lf 107214866874426)) (node (node (lf 30239992635415) (lf 120958896013320) (lf 30239992635415) (lf 30239992635415)) (lf 1990887) (lf 3359035) (lf 524304)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (node (lf 68723839311901) (lf 1098997064119549960) (lf 68723839311901) (lf 68723839311901)) (lf 7449944167) (lf 3342663)) (node (node (lf 10537246853) (lf 138551887888456) (lf 10537246853) (lf 10537246853)) (node (lf 57730333745161) (lf 945837292588253204) (lf 57730333745161) (lf 57730333745161)) (lf 16846332147) (lf 3441023)) (node (node (lf 12550627475) (lf 1564680) (lf 12550627475) (lf 12550627475)) (node (lf 1089990970752647314) (lf 8707709977384637136946) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 14020102025499227619388) (lf 138551552344110)) (node (node (lf 303139) (lf 13556768842) (lf 303139) (lf 303139)) (node (lf 139103053766861) (lf 14765604938) (lf 139103053766861) (lf 139103053766861)) (lf 3293449) (lf 963880284506996808))) (node (node (node (lf 4630618117) (lf 85769960554524) (lf 4630618117) (lf 4630618117)) (node (lf 1441222253865320480) (lf 107761535320076) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 13282196226605860044872) (lf 3424599)) (node (node (lf 1224996691971784712) (lf 123159932829786) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 120410416455883) (lf 107759119400996) (lf 120410416455883) (lf 120410416455883)) (lf 138554908754148) (lf 1597456)) (node (node (lf 103914386186381) (lf 14966423564) (lf 103914386186381) (lf 103914386186381)) (node (lf 103366625961301253300994070) (lf 118759872987196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9445872513900345000124) (lf 15033172003)) (node (node (lf 1400875) (lf 15838576703) (lf 1400875) (lf 1400875)) (node (lf 1843423) (lf 1802344) (lf 1843423) (lf 1843423)) (lf 3522845) (lf 1008919579315667022))) (node (node (node (lf 1188959098322862084) (lf 16912449582) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125907840311429) (lf 9002983962463372509196) (lf 125907840311429) (lf 125907840311429)) (lf 68727060930667) (lf 3195235)) (node (node (lf 1946329107) (lf 1135009369001230394) (lf 1946329107) (lf 1946329107)) (node (lf 130306960629963) (lf 846770192460890150) (lf 130306960629963) (lf 130306960629963)) (lf 66528440393817) (lf 107212853067804)) (node (node (lf 8117414155484147122316) (lf 107764957872164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973401673) (lf 990902981849858116) (lf 5973401673) (lf 5973401673)) (lf 2056415) (lf 13087146038)) (node (node (lf 11142328850567594852366) (lf 882786895388639240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1153045214564909216) (lf 9003074076237361938520) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195179) (lf 1135030262339436640))) (node (node (node (lf 11476885643) (lf 13422362688) (lf 11476885643) (lf 11476885643)) (node (lf 118211393151111) (lf 107762072190996) (lf 118211393151111) (lf 118211393151111)) (lf 7584211023) (lf 3178869)) (node (node (lf 1777815) (lf 1135017065582624840) (lf 1777815) (lf 1777815)) (node (lf 113813078204559) (lf 134148204068902) (lf 113813078204559) (lf 113813078204559)) (lf 16980599027) (lf 89620667564060)) (node (node (lf 1826971) (lf 1062954526829281322) (lf 1826971) (lf 1826971)) (node (lf 12765696389844703002650) (lf 1062970471492714564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8657969217) (lf 112163272884288)) (node (node (lf 11437512784544503480342) (lf 972885277557686280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990819) (lf 3350935) (lf 14362001424))))) (node (node (node (node (node (lf 155653) (lf 16912449552) (lf 155653) (lf 155653)) (node (lf 94905178124558541550665754) (lf 13556596744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047258181) (lf 3506497)) (node (node (lf 15944059559947) (lf 15033172032) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486466157489704943750) (lf 9002893894868871446548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407344877774) (lf 3449251)) (node (node (lf 118757994446996) (lf 8265123247394833252438) (lf 118757994446996) (lf 118757994446996)) (node (lf 1071978770998018190) (lf 7748542331546732412970) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846250203) (lf 1335342)) (node (node (lf 1318945) (lf 12616982588) (lf 1318945) (lf 1318945)) (node (lf 121510733439131) (lf 115462009143366) (lf 121510733439131) (lf 121510733439131)) (lf 3187075) (lf 119857706909760))) (node (node (node (lf 1597579) (lf 117658213859356) (lf 1597579) (lf 1597579)) (node (lf 139100906021021) (lf 7748299120674179547148) (lf 139100906021021) (lf 139100906021021)) (lf 7986798631) (lf 3391821)) (node (node (lf 3154255887) (lf 13691191372) (lf 3154255887) (lf 3154255887)) (node (lf 14497161414) (lf 1098999265290518548) (lf 14497161414) (lf 14497161414)) (lf 16846315731) (lf 107212852977692)) (node (node (lf 1286173) (lf 129755190755336) (lf 1286173) (lf 1286173)) (node (lf 5570600981) (lf 14765408306) (lf 5570600981) (lf 5570600981)) (lf 139105067180253) (lf 524323)) (node (node (lf 1466531) (lf 14093639762) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 9002983996548232970314) (lf 139103322218653) (lf 139103322218653)) (lf 3293453) (lf 1135017065582231619))) (node (node (node (lf 13221666949) (lf 8265060165114212745244) (lf 13221666949) (lf 13221666949)) (node (lf 680003) (lf 111060070252556) (lf 680003) (lf 680003)) (lf 7315742763) (lf 3473755)) (node (node (lf 10134659219) (lf 15033368672) (lf 10134659219) (lf 10134659219)) (node (lf 8634058123378647646346) (lf 14093533220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023543) (lf 13086752784)) (node (node (lf 103914654638221) (lf 1099000914021089292) (lf 103914654638221) (lf 103914654638221)) (node (lf 135804250415315) (lf 9002956967253887303740) (lf 135804250415315) (lf 135804250415315)) (lf 1007735) (lf 1597552)) (node (node (lf 10994736881380117200906) (lf 16376127604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1585337444088922200) (lf 134156257230956) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3178789) (lf 1008923977362178134))) (node (node (node (lf 1006739467) (lf 524342) (lf 1006739467) (lf 1006739467)) (node (lf 1026932878448541828) (lf 9932406804) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13429734148749317144652) (lf 3211625)) (node (node (lf 1237015) (lf 138546787516480) (lf 1237015) (lf 1237015)) (node (lf 1062970472097464516) (lf 1062952873400696870) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13872528070710259515480) (lf 89620667170844)) (node (node (lf 221199) (lf 1826852) (lf 221199) (lf 221199)) (node (lf 8120967257) (lf 129755526299716) (lf 8120967257) (lf 8120967257)) (lf 1958079) (lf 918841538850160698)) (node (node (lf 11289920815357227327522) (lf 107756703219720) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 106994141370981130044981282) (lf 3457327) (lf 138551552344184)))) (node (node (node (node (lf 548875) (lf 123151745286160) (lf 548875) (lf 548875)) (node (lf 9224227824150620029082) (lf 851976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315693605) (lf 3195205)) (node (node (lf 42333143965709) (lf 112163608428616) (lf 42333143965709) (lf 42333143965709)) (node (lf 40136939708425) (lf 118757188632596) (lf 40136939708425) (lf 40136939708425)) (lf 1657395039200723048) (lf 3375485)) (node (node (lf 3959644179) (lf 138546787582064) (lf 3959644179) (lf 3959644179)) (node (lf 7718264915) (lf 129753781469226) (lf 7718264915) (lf 7718264915)) (lf 68727732084845) (lf 112163272884270)) (node (node (lf 4362346513) (lf 13153894463) (lf 4362346513) (lf 4362346513)) (node (lf 8191345281055680184474) (lf 129755660517446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163) (lf 10939662400))) (node (node (node (lf 1089541) (lf 10469965852) (lf 1089541) (lf 1089541)) (node (lf 532543) (lf 9395535884) (lf 532543) (lf 532543)) (lf 66528037642343) (lf 3490127)) (node (node (lf 5301985295) (lf 13825343566) (lf 5301985295) (lf 5301985295)) (node (lf 58829979639883) (lf 846770192460890148) (lf 58829979639883) (lf 58829979639883)) (lf 2007157) (lf 112161125400643)) (node (node (lf 33537319477261) (lf 860280996711710732) (lf 33537319477261) (lf 33537319477261)) (node (lf 7852466197) (lf 1098999267303784498) (lf 7852466197) (lf 7852466197)) (lf 141304224719037) (lf 13423370312)) (node (node (lf 1315106069256880132) (lf 14967046232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1135030266232520860) (lf 14093713490) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490065) (lf 1008918477656555596))) (node (node (node (lf 2617319431) (lf 1134992876326813724) (lf 2617319431) (lf 2617319431)) (node (lf 1728707) (lf 14765096972) (lf 1728707) (lf 1728707)) (lf 15906726091) (lf 3408225)) (node (node (lf 12013723795) (lf 16912449656) (lf 12013723795) (lf 12013723795)) (node (lf 42336231399437) (lf 15838576676) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 119859854393360)) (node (node (lf 121506572181645) (lf 909832138022010900) (lf 121506572181645) (lf 121506572181645)) (node (lf 135804116164807) (lf 1098999267974873148) (lf 135804116164807) (lf 135804116164807)) (lf 2105595) (lf 10939269174)) (node (node (lf 1941675) (lf 1099008064269221996) (lf 1941675) (lf 1941675)) (node (lf 12987084341976450662432) (lf 9002984000946279481426) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3309861) (lf 1008926176385433690))) (node (node (node (lf 5033517067) (lf 12482773050) (lf 5033517067) (lf 5033517067)) (node (lf 98530627489893313900199942) (lf 9932423188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484331) (lf 3342701)) (node (node (lf 1237139) (lf 9298077857433082495048) (lf 1237139) (lf 1237139)) (node (lf 8707854107422429315212) (lf 13288128550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389615723) (lf 918841536836894748)) (node (node (lf 1319063) (lf 1826854) (lf 1319063) (lf 1319063)) (node (lf 123709622509769) (lf 945863680867319876) (lf 123709622509769) (lf 123709622509769)) (lf 8658067569) (lf 1008908582051905594)) (node (node (lf 133053390676130) (lf 846774590507466760) (lf 133053390676130) (lf 133053390676130)) (lf 1876163) (lf 3227955) (lf 1008892084880637968)))) (node (node (node (node (lf 1204357) (lf 1135017065582231568) (lf 1204357) (lf 1204357)) (node (lf 35738222026781) (lf 115455700910088) (lf 35738222026781) (lf 35738222026781)) (lf 16443613413) (lf 3211591)) (node (node (lf 9887797112474236461060) (lf 123158724870216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57730333745221) (lf 134150351650836) (lf 57730333745221) (lf 57730333745221)) (lf 7986896947) (lf 3359103)) (node (node (lf 10537361547) (lf 12818087944) (lf 10537361547) (lf 10537361547)) (node (lf 1089990970954113218) (lf 1098971775352242218) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 70926889558077) (lf 123158389325870)) (node (node (lf 15100813469) (lf 107764958167108) (lf 15100813469) (lf 15100813469)) (node (lf 123709890977997) (lf 972886378143219782) (lf 123709890977997) (lf 123709890977997)) (lf 3178761) (lf 138549404860480))) (node (node (node (lf 4630585349) (lf 837755300651417628) (lf 4630585349) (lf 4630585349)) (node (lf 1564859) (lf 97865930522636) (lf 1564859) (lf 1564859)) (lf 13282196226605860044900) (lf 3391829)) (node (node (lf 9346855575561) (lf 14362214486) (lf 9346855575561) (lf 9346855575561)) (node (lf 99740291179273090748661770) (lf 909834881834975268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121131109) (lf 107212852920336)) (node (node (lf 86322065875085) (lf 9395757068) (lf 86322065875085) (lf 86322065875085)) (node (lf 1761367) (lf 108864268189756) (lf 1761367) (lf 1761367)) (lf 139104664395965) (lf 13691805772)) (node (node (lf 56628540137479) (lf 1564776) (lf 56628540137479) (lf 56628540137479)) (node (lf 778331) (lf 14496366680) (lf 778331) (lf 778331)) (lf 3391773) (lf 1135019269370642508))) (node (node (node (lf 13355901063) (lf 13690830894) (lf 13355901063) (lf 13355901063)) (node (lf 97926681079912863791333380) (lf 990907376138338316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846250187) (lf 3514795)) (node (node (lf 14161436819) (lf 9298059835337991585850) (lf 14161436819) (lf 14161436819)) (node (lf 121509793849541) (lf 129749620686884) (lf 121509793849541) (lf 121509793849541)) (lf 16577880279) (lf 13087211536)) (node (node (lf 8117288054694580748428) (lf 1062954525352886292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9076798001593970114710) (lf 7969885260326791331908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535) (lf 117660831105078)) (node (node (lf 129754989936780) (lf 9395339272) (lf 129754989936780) (lf 129754989936780)) (node (lf 1013431976714764448) (lf 9003074072938827055186) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227943) (lf 123156241973344))) (node (node (node (lf 13624254603) (lf 12483166266) (lf 13624254603) (lf 13624254603)) (node (lf 113812943986823) (lf 103364025614356) (lf 113812943986823) (lf 113812943986823)) (lf 16980484301) (lf 3482023)) (node (node (lf 14429642887) (lf 8265123239698251857992) (lf 14429642887) (lf 14429642887)) (node (lf 12322920488879339945998) (lf 852006) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255332411) (lf 981891931620196380)) (node (node (lf 1269911) (lf 11409285162) (lf 1269911) (lf 1269911)) (node (lf 123159866687688) (lf 972885278631592004) (lf 123159866687688) (lf 123159866687688)) (lf 8658034785) (lf 1135014320964337722)) (node (node (lf 65424633258023) (lf 891820483057057800) (lf 65424633258023) (lf 65424633258023)) (lf 1990891) (lf 3506491) (lf 13422362640)))) (node (node (node (node (lf 1204359) (lf 10469507100) (lf 1204359) (lf 1204359)) (node (lf 1423205656265465914) (lf 134148204068872) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7986815079) (lf 3162443)) (node (node (lf 112710479093893) (lf 113263388508236) (lf 112710479093893) (lf 112710479093893)) (node (lf 119310502125765) (lf 9002956945263654748180) (lf 119310502125765) (lf 119310502125765)) (lf 16443662547) (lf 3473791)) (node (node (lf 14698111123) (lf 778248) (lf 14698111123) (lf 14698111123)) (node (lf 5973368901) (lf 107764085456946) (lf 5973368901) (lf 5973368901)) (lf 14020102025499227553852) (lf 1335350)) (node (node (lf 319523) (lf 14966931530) (lf 319523) (lf 319523)) (node (lf 121510733389981) (lf 13556842570) (lf 121510733389981) (lf 121510733389981)) (lf 3326217) (lf 981894683016511560))) (node (node (node (lf 2483200005) (lf 7527172387765978988572) (lf 2483200005) (lf 2483200005)) (node (lf 1597507) (lf 7748515293456293724172) (lf 1597507) (lf 1597507)) (lf 13282196226605860028488) (lf 3490135)) (node (node (lf 1204243) (lf 14630649946) (lf 1204243) (lf 1204243)) (node (lf 120410282221707) (lf 1062957271447273508) (lf 120410282221707) (lf 120410282221707)) (lf 16913441010) (lf 13086670864)) (node (node (lf 121506572230797) (lf 1004418175020449804) (lf 121506572230797) (lf 121506572230797)) (node (lf 103367511432038939215151126) (lf 14765490236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513899808129212) (lf 15033720928)) (node (node (lf 32438747488267) (lf 15839256684) (lf 32438747488267) (lf 32438747488267)) (node (lf 1827035) (lf 15839494252) (lf 1827035) (lf 1827035)) (lf 3359007) (lf 113262784806990))) (node (node (node (lf 9740205138888510980100) (lf 1135009369000722478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1026932878649893058) (lf 120955675148300) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 68727060930661) (lf 3228003)) (node (node (lf 1243008891726479364) (lf 918844280247222336) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 121509793849485) (lf 846774590507466790) (lf 121509793849485) (lf 121509793849485)) (lf 70926621122665) (lf 10940022812)) (node (node (lf 8117414157133615890572) (lf 111063492804644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8120901719) (lf 115461874925636) (lf 8120901719) (lf 8120901719)) (lf 2056383) (lf 138551552344118)) (node (node (lf 11142328850567594819598) (lf 9932275720) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 843877) (lf 1099008066215379052) (lf 843877) (lf 843877)) (lf 3244331) (lf 1135030264486920288))) (node (node (node (lf 13624369291) (lf 13690830912) (lf 13624369291) (lf 13624369291)) (node (lf 8486466157489772093634) (lf 7748515297854340235284) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7584210991) (lf 3277173)) (node (node (lf 1319061) (lf 8265069198701746569292) (lf 1319061) (lf 1319061)) (node (lf 131405532684431) (lf 6936777505910978658346) (lf 131405532684431) (lf 131405532684431)) (lf 16980599019) (lf 107212853608476)) (node (node (lf 1237135) (lf 1098983323848310826) (lf 1237135) (lf 1237135)) (node (lf 12765696389844702937114) (lf 1098999268511744068) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8657838145) (lf 113260637044800)) (node (node (lf 1531963) (lf 1098986069003108360) (lf 1531963) (lf 1531963)) (lf 8929278100447367282850) (lf 3375425) (lf 14630469648))))) (node (node (node (node (node (lf 90119) (lf 4295409680) (lf 90119) (lf 90119)) (node (lf 94905178124558541550600218) (lf 14093533192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047258149) (lf 3522881)) (node (node (lf 42332338626571) (lf 917568) (lf 42332338626571) (lf 42332338626571)) (node (lf 1646665) (lf 108861583835156) (lf 1646665) (lf 1646665)) (lf 62129856946281) (lf 3539321)) (node (node (lf 1269787) (lf 1135024762163953750) (lf 1269787) (lf 1269787)) (node (lf 1728595) (lf 118758665027626) (lf 1728595) (lf 1728595)) (lf 16846119099) (lf 13086670894)) (node (node (lf 2214830097) (lf 12819333180) (lf 2214830097) (lf 2214830097)) (node (lf 138003542139083) (lf 118760544075846) (lf 138003542139083) (lf 138003542139083)) (lf 3195139) (lf 119859854393408))) (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (node (lf 16980091037) (lf 9002677717688710758412) (lf 16980091037) (lf 16980091037)) (lf 6912794663) (lf 3359055)) (node (node (lf 5301739535) (lf 138552156323916) (lf 5301739535) (lf 5301739535)) (node (lf 14497161412) (lf 1098959680724336660) (lf 14497161412) (lf 14497161412)) (lf 16846315699) (lf 13086752803)) (node (node (lf 33537051025429) (lf 134153237331976) (lf 33537051025429) (lf 33537051025429)) (node (lf 7852417045) (lf 11946229810) (lf 7852417045) (lf 7852417045)) (lf 139105067049149) (lf 1335360)) (node (node (lf 160531180961796) (lf 14496235583) (lf 160531180961796) (lf 160531180961796)) (node (lf 139103053652125) (lf 1062970471895367754) (lf 139103053652125) (lf 139103053652125)) (lf 3326221) (lf 1135017070347386952))) (node (node (node (lf 107762072780933) (lf 918820093407363100) (lf 107762072780933) (lf 107762072780933)) (node (lf 1614019) (lf 990902978091761676) (lf 1614019) (lf 1614019)) (lf 7181262891) (lf 3490139)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (node (lf 8634058124478159274122) (lf 14496235556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147507) (lf 109964249595920)) (node (node (lf 121506840682637) (lf 105013292859412) (lf 121506840682637) (lf 121506840682637)) (node (lf 119311441748119) (lf 990910677894496316) (lf 119311441748119) (lf 119311441748119)) (lf 1007727) (lf 983075)) (node (node (lf 1053944578863022218) (lf 16375513183) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1585320401457315872) (lf 990910679370891346) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195173) (lf 117660831318102))) (node (node (node (lf 2885787659) (lf 13825065014) (lf 2885787659) (lf 2885787659)) (node (lf 1630279) (lf 945837291111481364) (lf 1630279) (lf 1630279)) (lf 13429788193594314408012) (lf 3178861)) (node (node (lf 3691175955) (lf 138546787582016) (lf 3691175955) (lf 3691175955)) (node (lf 990904631520952460) (lf 13153894438) (lf 990904631520952460) (lf 990904631520952460)) (lf 13872528070710259417176) (lf 107212853215260)) (node (node (lf 188431) (lf 12818645028) (lf 188431) (lf 188431)) (node (lf 8120901705) (lf 134153572876356) (lf 8120901705) (lf 8120901705)) (lf 9445859000902036996286) (lf 927848738104918074)) (node (node (lf 11289920813158002606098) (lf 294920) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1892581) (lf 3506479) (lf 10469212176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7516717072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9224227824150619963546) (lf 15838576648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852564549) (lf 3293509)) (node (node (lf 9887797105876965343236) (lf 113263120072776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 57730333745223) (lf 14765162516) (lf 57730333745223) (lf 57730333745223)) (lf 7986913395) (lf 3391869)) (node (node (lf 6107127827) (lf 105013293342740) (lf 6107127827) (lf 6107127827)) (node (lf 63227757748243) (lf 134151828045866) (lf 63227757748243) (lf 63227757748243)) (lf 68727732084797) (lf 113262784528430)) (node (node (lf 6509830161) (lf 13154902084) (lf 6509830161) (lf 6509830161)) (node (lf 9224371956933029675162) (lf 134153707094086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935) (lf 13087146048))) (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (node (lf 516155) (lf 9395552268) (lf 516155) (lf 516155)) (lf 62129454243913) (lf 3539279)) (node (node (lf 13892706443) (lf 138552290541646) (lf 13892706443) (lf 13892706443)) (node (lf 50033081278475) (lf 846774590507466788) (lf 50033081278475) (lf 50033081278475)) (lf 68727597867123) (lf 117660831105059)) (node (node (lf 33537050976269) (lf 860285394758287372) (lf 33537050976269) (lf 33537050976269)) (node (lf 7852302357) (lf 107764756545596) (lf 7852302357) (lf 7852302357)) (lf 141304224653533) (lf 13690830883)) (node (node (lf 1315106069256880132) (lf 1802431) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1135028616763637916) (lf 129756465823826) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522833) (lf 1008918479804039244))) (node (node (node (lf 4764803079) (lf 12482723886) (lf 4764803079) (lf 4764803079)) (node (lf 1613893) (lf 9396092940) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 3440993)) (node (node (lf 14161207443) (lf 1135017065582231606) (lf 14161207443) (lf 14161207443)) (node (lf 59928551710733) (lf 16375513124) (lf 59928551710733) (lf 59928551710733)) (lf 7986896983) (lf 123156241842192)) (node (node (lf 121508719730837) (lf 12819005460) (lf 121508719730837) (lf 121508719730837)) (node (lf 8191327264458147414166) (lf 1098981670956892220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105591) (lf 13086752822)) (node (node (lf 1548429) (lf 666609712007053320) (lf 1548429) (lf 1548429)) (node (lf 141302345474265) (lf 1062970472432238674) (lf 141302345474265) (lf 141302345474265)) (lf 3326245) (lf 119859854573658))) (node (node (node (lf 9597722763) (lf 109963645616186) (lf 9597722763) (lf 9597722763)) (node (lf 98531217785703672605851654) (lf 945837291111497748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726093) (lf 3285391)) (node (node (lf 1237127) (lf 8265105225299742343240) (lf 1237127) (lf 1237127)) (node (lf 1062970472097415308) (lf 13556596774) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8389615707) (lf 927831143905607708)) (node (node (lf 1319055) (lf 882810541734133802) (lf 1319055) (lf 1319055)) (node (lf 15101272279) (lf 8707809066472044118084) (lf 15101272279) (lf 15101272279)) (lf 8658067553) (lf 1008913531397734458)) (node (node (lf 133052920774802) (lf 11945787400) (lf 133052920774802) (lf 133052920774802)) (lf 1876131) (lf 3326259) (lf 442384)))) (node (node (node (node (lf 1335429) (lf 10469359644) (lf 1335429) (lf 1335429)) (node (lf 68723839311931) (lf 1098993765584617480) (lf 68723839311931) (lf 68723839311931)) (lf 15906676933) (lf 3227975)) (node (node (lf 10537246859) (lf 13422690376) (lf 10537246859) (lf 10537246859)) (node (lf 48933166948361) (lf 7969939277134040809492) (lf 48933166948361) (lf 48933166948361)) (lf 7718199347) (lf 3383707)) (node (node (lf 12550643867) (lf 105015977410568) (lf 12550643867) (lf 12550643867)) (node (lf 981902380672499858) (lf 103366038880306) (lf 981902380672499858) (lf 981902380672499858)) (lf 70926889492541) (lf 13087146030)) (node (node (lf 1843361) (lf 13288333382) (lf 1843361) (lf 1843361)) (node (lf 139103322218715) (lf 115462277578826) (lf 139103322218715) (lf 139103322218715)) (lf 3211529) (lf 138551552344128))) (node (node (node (lf 1409392645) (lf 918820090991345692) (lf 1409392645) (lf 1409392645)) (node (lf 11806492703664705601568) (lf 103363488743436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13282160193960349040712) (lf 3424597)) (node (node (lf 18143082815497) (lf 14362280022) (lf 18143082815497) (lf 18143082815497)) (node (lf 99740291233316286277107722) (lf 13153894436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13724936103172250681444) (lf 13086605328)) (node (node (lf 103914386186389) (lf 12818939916) (lf 103914386186389) (lf 103914386186389)) (node (lf 65426781003847) (lf 111063291478076) (lf 65426781003847) (lf 65426781003847)) (lf 139104127525053) (lf 13825761358)) (node (node (lf 10847144907794593103878) (lf 852063) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 778327) (lf 129756868477016) (lf 778327) (lf 778327)) (lf 3473693) (lf 981897981551394894))) (node (node (node (lf 108861718642823) (lf 15033172014) (lf 108861718642823) (lf 108861718642823)) (node (lf 112713432342661) (lf 9002956940865608237068) (lf 112713432342661) (lf 112713432342661)) (lf 15772246187) (lf 3539297)) (node (node (lf 7748434236364146507923) (lf 9298167921729048674362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130305886871749) (lf 134148204068900) (lf 130305886871749) (lf 130305886871749)) (lf 16577781975) (lf 138549404860432)) (node (node (lf 8117414157133615939732) (lf 1098983322371915796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1777753) (lf 111063828348996) (lf 1777753) (lf 1777753)) (lf 2056439) (lf 119859854393398)) (node (node (lf 25841409253391) (lf 120955674394632) (lf 25841409253391) (lf 25841409253391)) (node (lf 9445746397716005191840) (lf 1098999269853921368) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326247) (lf 123158389456992))) (node (node (node (lf 11476787339) (lf 12483231802) (lf 11476787339) (lf 11476787339)) (node (lf 127008023060679) (lf 990895282047123476) (lf 127008023060679) (lf 127008023060679)) (lf 1135037413930598604) (lf 3506545)) (node (node (lf 1237141) (lf 1008916275747618888) (lf 1237141) (lf 1237141)) (node (lf 12322920488879339913230) (lf 16375513126) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255266875) (lf 1008895937198424092)) (node (node (lf 1269903) (lf 945860936517435434) (lf 1269903) (lf 1269903)) (node (lf 1794139) (lf 8707836088069808390212) (lf 1794139) (lf 1794139)) (lf 8658034753) (lf 109964249595968)) (node (node (lf 65424633258007) (lf 13153894408) (lf 65424633258007) (lf 65424633258007)) (lf 1925315) (lf 3244349) (lf 13690830864)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (node (lf 1423205656064114716) (lf 666609713080860684) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 7047274567) (lf 3244363)) (node (node (lf 13758603405) (lf 117661435084876) (lf 13758603405) (lf 13758603405)) (node (lf 118760746303684) (lf 972858890352525332) (lf 118760746303684) (lf 118760746303684)) (lf 16443662515) (lf 3506559)) (node (node (lf 14698111115) (lf 1826824) (lf 14698111115) (lf 14698111115)) (node (lf 7852466259) (lf 111062620389426) (lf 7852466259) (lf 7852466259)) (lf 14020102025498824900668) (lf 12483584058)) (node (node (lf 352291) (lf 1062960575552520266) (lf 352291) (lf 352291)) (node (lf 139103053766813) (lf 129755928952906) (lf 139103053766813) (lf 139103053766813)) (lf 3178765) (lf 1008916280780783688))) (node (node (node (lf 4630814725) (lf 9298059818845317169180) (lf 4630814725) (lf 4630814725)) (node (lf 565315) (lf 990899679556829196) (lf 565315) (lf 565315)) (lf 1925227) (lf 3293529)) (node (node (lf 3422724115) (lf 14630715482) (lf 3422724115) (lf 3422724115)) (node (lf 8634058124478226456770) (lf 1098986069003108388) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16443654372) (lf 102265520603152)) (node (node (lf 121508719730843) (lf 120959097995276) (lf 121508719730843) (lf 121508719730843)) (node (lf 103367511432038939215052822) (lf 12617318460) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9335178535360133824700) (lf 15033172035)) (node (node (lf 58827831894059) (lf 15838576735) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827031) (lf 16376365172) (lf 1827031) (lf 1827031)) (lf 3473695) (lf 1135020366734786638))) (node (node (node (lf 1188989884648439812) (lf 1135017065582231598) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 918844288368394372) (lf 1062970467734618124) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129722662989) (lf 3309923)) (node (node (lf 10537312403) (lf 1135017065582231616) (lf 10537312403) (lf 10537312403)) (node (lf 130306960629957) (lf 882808885621522470) (lf 130306960629957) (lf 130306960629957)) (lf 66528306077785) (lf 13087506460)) (node (node (lf 270359) (lf 516132) (lf 270359) (lf 270359)) (node (lf 66526963769431) (lf 118760409858116) (lf 66526963769431) (lf 66526963769431)) (lf 2023663) (lf 102265520652346)) (node (node (lf 32439284424723) (lf 945837291111350280) (lf 32439284424723) (lf 32439284424723)) (node (lf 876645) (lf 1099008059235991656) (lf 876645) (lf 876645)) (lf 3309867) (lf 13087211632))) (node (node (node (lf 13624500363) (lf 13825065024) (lf 13624500363) (lf 13624500363)) (node (lf 7896134315035445444742) (lf 7969876226739257507860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449731119) (lf 3252619)) (node (node (lf 14563942549) (lf 8265123241897275113548) (lf 14563942549) (lf 14563942549)) (node (lf 1071978770998051014) (lf 103365502009386) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980599003) (lf 107212853674012)) (node (node (lf 1564823) (lf 882810542271004722) (lf 1564823) (lf 1564823)) (node (lf 104576584825607806998102042) (lf 1062957271447568452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249050849) (lf 113262784528448)) (node (node (lf 33539064487979) (lf 13288128520) (lf 33539064487979) (lf 33539064487979)) (lf 1876069) (lf 3408193) (lf 15033171984))))) (node (node (node (node (node (lf 155655) (lf 109955995140112) (lf 155655) (lf 155655)) (node (lf 7010609527555859234970) (lf 14496235528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7852630117) (lf 3547567)) (node (node (lf 15944059559941) (lf 983104) (lf 15944059559941) (lf 15944059559941)) (node (lf 48933166964805) (lf 111060607123476) (lf 48933166964805) (lf 48933166964805)) (lf 70926084186217) (lf 3187075)) (node (node (lf 3959660571) (lf 123153356292192) (lf 3959660571) (lf 3959660571)) (node (lf 6107619411) (lf 14765342762) (lf 6107619411) (lf 6107619411)) (lf 9298289549712696230074) (lf 107214866432046)) (node (node (lf 4362346525) (lf 1098983325056270396) (lf 4362346525) (lf 4362346525)) (node (lf 121510733373595) (lf 14765572166) (lf 121510733373595) (lf 121510733373595)) (lf 3219847) (lf 123156241842240))) (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 138551150198940) (lf 882782497342259212) (lf 138551150198940) (lf 138551150198940)) (lf 16040911047) (lf 3408207)) (node (node (lf 3154239499) (lf 119860592590926) (lf 3154239499) (lf 3154239499)) (node (lf 1663051) (lf 103358119854116) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 10939293760)) (node (node (lf 33537051025421) (lf 860268902083624972) (lf 33537051025421) (lf 33537051025421)) (node (lf 7852466245) (lf 129754318340146) (lf 7852466245) (lf 7852466245)) (lf 141304224719085) (lf 548928)) (node (node (lf 160535408844834) (lf 14497079384) (lf 160535408844834) (lf 160535408844834)) (node (lf 1135030266232520908) (lf 118761349382226) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3375377) (lf 963882483530252364))) (node (node (node (lf 1006706695) (lf 918820093944234012) (lf 1006706695) (lf 1006706695)) (node (lf 1630403) (lf 115458116829196) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3318163)) (node (node (lf 12013707411) (lf 983152) (lf 12013707411) (lf 12013707411)) (node (lf 1679437) (lf 1802276) (lf 1679437) (lf 1679437)) (lf 8121147495) (lf 112163272884240)) (node (node (lf 121508719763613) (lf 860280997248581652) (lf 121508719763613) (lf 121508719763613)) (node (lf 135804250415303) (lf 9002983988851651575868) (lf 135804250415303) (lf 135804250415303)) (lf 974959) (lf 983107)) (node (node (lf 1548459) (lf 1062964973599031378) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450662432) (lf 972892975212986450) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3227941) (lf 117660831383638))) (node (node (node (lf 5033271307) (lf 917558) (lf 5033271307) (lf 5033271307)) (node (lf 47834058006599) (lf 1098959680723779604) (lf 47834058006599) (lf 47834058006599)) (lf 13429788191944845590604) (lf 3244397)) (node (node (lf 5838659603) (lf 8265060189303468556360) (lf 5838659603) (lf 5838659603)) (node (lf 1062962225558880396) (lf 945863679390810150) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056315) (lf 900827138327379996)) (node (node (lf 86441664369572614215221262) (lf 129755190755364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 66526963769417) (lf 7969939303522319876164) (lf 66526963769417) (lf 66526963769417)) (lf 2105473) (lf 963877535123947578)) (node (node (lf 11289920815357025861650) (lf 846770192460890120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1925349) (lf 3522863) (lf 85766202163216)))) (node (node (node (node (lf 1106053) (lf 8053587984) (lf 1106053) (lf 1106053)) (node (lf 9224227823600260169882) (lf 16375513096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852564517) (lf 3342661)) (node (node (lf 9887797112474236461066) (lf 117661166649416) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 48933166964745) (lf 9932963860) (lf 48933166964745) (lf 48933166964745)) (lf 7852679251) (lf 3416479)) (node (node (lf 6107389979) (lf 107764958093380) (lf 6107389979) (lf 6107389979)) (node (lf 102158438020456222074355730) (lf 990910676686536746) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727732019261) (lf 117660831105070)) (node (node (lf 6510092321) (lf 13154115652) (lf 6510092321) (lf 6510092321)) (node (lf 9224371956933029609626) (lf 7969939304621831503942) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3482023) (lf 10939727936))) (node (node (node (lf 1409359877) (lf 918820090991263772) (lf 1409359877) (lf 1409359877)) (node (lf 516151) (lf 93467883945996) (lf 516151) (lf 516151)) (lf 66528037642341) (lf 3162451)) (node (node (lf 13892706439) (lf 119861129461846) (lf 13892706439) (lf 13892706439)) (node (lf 99740291233317385855918146) (lf 11945787428) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8121131123) (lf 119859854393379)) (node (node (lf 10478020867438799962132) (lf 882810539720867852) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1531272257321074708) (lf 990899682778054716) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 141304224522429) (lf 13691543628)) (node (node (lf 30239724199943) (lf 1802335) (lf 30239724199943) (lf 30239724199943)) (node (lf 1135030266232406172) (lf 134154512400466) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3277077) (lf 112163273179212))) (node (node (node (lf 4765048839) (lf 524334) (lf 4765048839) (lf 4765048839)) (node (lf 5167980613) (lf 129751768203276) (lf 5167980613) (lf 5167980613)) (lf 16040943819) (lf 3473761)) (node (node (lf 12013756563) (lf 1008908577555349562) (lf 12013756563) (lf 12013756563)) (node (lf 59928551661581) (lf 1098993765584617508) (lf 59928551661581) (lf 59928551661581)) (lf 7986896951) (lf 10939662352)) (node (node (lf 121508719730829) (lf 9932890132) (lf 121508719730829) (lf 121508719730829)) (node (lf 9076798002144061571222) (lf 7453376426261984362564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105583) (lf 112163272884278)) (node (node (lf 1941693) (lf 76968229961736) (lf 1941693) (lf 1941693)) (node (lf 123709890961569) (lf 1098999269451268178) (lf 123709890961569) (lf 123709890961569)) (lf 3162407) (lf 119859854639194))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (node (lf 98531217821732469624815622) (lf 1098959680723795988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484325) (lf 3375473)) (node (node (lf 1761431) (lf 963880279473832008) (lf 1761431) (lf 1761431)) (node (lf 1695823) (lf 14093533222) (lf 1695823) (lf 1695823)) (lf 8389615675) (lf 927848736091652124)) (node (node (lf 1564833) (lf 1004410480452206634) (lf 1564833) (lf 1564833)) (node (lf 14564384969) (lf 9002956971651933814852) (lf 14564384969) (lf 14564384969)) (lf 8658067521) (lf 102265521045562)) (node (node (lf 1089973376418857106) (lf 12616957960) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925351) (lf 3522871) (lf 12482723856)))) (node (node (node (node (lf 1597573) (lf 10469425180) (lf 1597573) (lf 1597573)) (node (lf 68723570860061) (lf 118754235842568) (lf 68723570860061) (lf 68723570860061)) (lf 16443547845) (lf 3293511)) (node (node (lf 112710479093899) (lf 13422755912) (lf 112710479093899) (lf 112710479093899)) (node (lf 57729259970569) (lf 990907376675209236) (lf 57729259970569) (lf 57729259970569)) (lf 16577896691) (lf 3408255)) (node (node (lf 14698127515) (lf 111063492804616) (lf 14698127515) (lf 14698127515)) (node (lf 1089988771729391762) (lf 846774593460338738) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727329366077) (lf 13087211566)) (node (node (lf 1335331) (lf 13557555274) (lf 1335331) (lf 1335331)) (node (lf 123709890977949) (lf 118760812511306) (lf 123709890977949) (lf 123709890977949)) (lf 3227913) (lf 918844288233209928))) (node (node (node (lf 2483134469) (lf 1008892084880932892) (lf 2483134469) (lf 2483134469)) (node (lf 11806492703664705601568) (lf 7453367388276404027404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13282196222757368004680) (lf 3408215)) (node (node (lf 1224996691971784716) (lf 138552827412566) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 99740291233317385788735498) (lf 945863679390810148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 138554908754148) (lf 1335312)) (node (node (lf 121506572230805) (lf 9396019212) (lf 121506572230805) (lf 121506572230805)) (node (lf 103367511432038939215151174) (lf 115461338054716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513900345131196) (lf 14631067738)) (node (node (lf 10847144912192639614982) (lf 1826920) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 778319) (lf 134154915053656) (lf 778319) (lf 778319)) (lf 3490077) (lf 1008919577168183374))) (node (node (node (lf 40133315338245) (lf 983086) (lf 40133315338245) (lf 40133315338245)) (node (lf 125907571875973) (lf 990910674673270796) (lf 125907571875973) (lf 125907571875973)) (lf 1941613) (lf 3162467)) (node (node (lf 1220629) (lf 1135009369001164858) (lf 1220629) (lf 1220629)) (node (lf 112713566560397) (lf 1099008059235991588) (lf 112713566560397) (lf 112713566560397)) (lf 135805928259798) (lf 138551552344080)) (node (node (lf 8117414157133615939724) (lf 105015977410596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6510288983) (lf 7748542345840383574084) (lf 6510288983) (lf 6510288983)) (lf 2056431) (lf 123158389325878)) (node (node (lf 61026049810471) (lf 81366276538376) (lf 61026049810471) (lf 61026049810471)) (node (lf 1153045214564941984) (lf 1098997064119681112) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162411) (lf 123158389522528))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (node (lf 118210990497927) (lf 9002857866071852417044) (lf 118210990497927) (lf 118210990497927)) (lf 1957999) (lf 3539313)) (node (node (lf 14563860629) (lf 9298167929425630068808) (lf 14563860629) (lf 14563860629)) (node (lf 131405532717255) (lf 1098993765584617510) (lf 131405532717255) (lf 131405532717255)) (lf 8255135803) (lf 1008913529384468508)) (node (node (lf 1564827) (lf 120959098241066) (lf 1564827) (lf 1564827)) (node (lf 50033349713947) (lf 9002983993249698086980) (lf 50033349713947) (lf 50033349713947)) (lf 8657969249) (lf 112161125400640)) (node (node (lf 65424633159703) (lf 945863679390810120) (lf 65424633159703) (lf 65424633159703)) (lf 1990851) (lf 3277117) (lf 13825064976)))) (node (node (node (node (lf 1204363) (lf 112160655638556) (lf 1204363) (lf 1204363)) (node (lf 12685107357) (lf 7231790286609372577804) (lf 12685107357) (lf 12685107357)) (lf 7047274535) (lf 3293515)) (node (node (lf 918820095354028164) (lf 123158993305676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 13490503876) (lf 9002983966861419020308) (lf 13490503876) (lf 13490503876)) (lf 16577880275) (lf 3539327)) (node (node (lf 14698373275) (lf 115461539381256) (lf 14698373275) (lf 14698373275)) (node (lf 5973368853) (lf 990902980641898546) (lf 5973368853) (lf 5973368853)) (lf 139105067245805) (lf 12482797626)) (node (node (lf 417827) (lf 1098989372571549770) (lf 417827) (lf 417827)) (node (lf 139103322218701) (lf 134153975529546) (lf 139103322218701) (lf 139103322218701)) (lf 3195149) (lf 109964249989192))) (node (node (node (lf 10000375941) (lf 7600977378459460927516) (lf 10000375941) (lf 10000375941)) (node (lf 581699) (lf 9002893890470824935436) (lf 581699) (lf 581699)) (lf 8255283307) (lf 3359067)) (node (node (lf 5570207763) (lf 138553095848026) (lf 5570207763) (lf 5570207763)) (node (lf 8043708269824413548682) (lf 13556596772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 138554908754148) (lf 107214866432016)) (node (node (lf 88521223348365) (lf 1062954524816015372) (lf 88521223348365) (lf 88521223348365)) (node (lf 103367511432038389123694614) (lf 129754989428796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872510601273245884) (lf 15033983072)) (node (node (lf 10994736881380318601250) (lf 15839518828) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1827023) (lf 15838576744) (lf 1827023) (lf 1827023)) (lf 3490079) (lf 1135020368882270286))) (node (node (node (lf 1188989885118226436) (lf 1135024762163740718) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8412634141899923931268) (lf 1098955282677825548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727060930637) (lf 3342691)) (node (node (lf 10537312389) (lf 123152819290176) (lf 10537312389) (lf 10537312389)) (node (lf 121509793800333) (lf 909830483788398630) (lf 121509793800333) (lf 121509793800333)) (lf 113643749955258445950943320) (lf 107212853133340)) (node (node (lf 270351) (lf 1564708) (lf 270351) (lf 270351)) (node (lf 66526426882121) (lf 14765555780) (lf 66526426882121) (lf 66526426882121)) (lf 2023615) (lf 107214866481210)) (node (node (lf 63225878470707) (lf 120956211331080) (lf 63225878470707) (lf 63225878470707)) (lf 942187) (lf 3326251) (lf 138549404860528))) (node (node (node (lf 7453250302387237781643) (lf 14362001472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486430125394151096454) (lf 990899680093700116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943823) (lf 3375481)) (node (node (lf 1777813) (lf 112158240014412) (lf 1777813) (lf 1777813)) (node (lf 999912930287337614) (lf 846770195413827626) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980598971) (lf 1134996726765027356)) (node (node (lf 1564815) (lf 12819251250) (lf 1564815) (lf 1564815)) (node (lf 121510733439179) (lf 1098986069003403332) (lf 121510733439179) (lf 121510733439179)) (lf 17249042656) (lf 117658683621440)) (node (node (lf 32439015923739) (lf 945864778902454280) (lf 32439015923739) (lf 32439015923739)) (lf 7315726437) (lf 3440961) (lf 917520))))))
set_option maxRecDepth 524288 in
private def p18982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196632c83e28caf195c1f145c18cbe0f8a2dfc65d07c5059e2df81668b7b16f40b345bb8b82059a2c4c5bb02cd00362c4800c8b0b161400645818b020032635c0430c21080e1168202840b08b4102437d87660df21bcc3b306f10cde1da833686770ed419d433f876a0cfa19cc3b506710cf61da833c85eb0edc17a42b184820ac215ac24105690abe12082ae87870ec41e143c587620f12331c2450cc50f1e0c783c696df08cc5b74c5f8772317a2d7c2450b5d31461de8c5098af08cc62b4c5d8496317262dc18d188d30762bd8c1c8bc311142f04c37849230da613c249184d306e20581ac983308b460d4bed847e30625f5c04117d52f9e1ce8bec943b092450e425f848a097a1c4c3bb0711096e122825a858b092416242bf84920afa15ec24905790bfe1df82fe85fb0efc17e4303877e0c0a189c24b0625083e119820e841308cc10442078466081a260c1a1098107a60d181e883db068c0f6431584960c52140c24705010d4e1de835286a30ef41a8434f877a0d3a0f5c1a303d507be0d181ee838b06840e24283848e0a0a13fc24704fd09ee123827a84fb091c13e42c184920b02161c24905850c661258318869b0ef41a643d587720f521c8c3bb07210e361dd838c87170eec1c5438f87760e3a5b3c24917cd0f4e1dc83d287a30ee41e843d787720f5a573c24b18b52a560218bfc94f70d541b88c61118518ee329863a94df04540a84a6994d229ba331c4150cc50f1e1d8857b078d29b6536831d06560c9c53d4a7d84263182536ca6d064a0c8453e4a6d952a0cb45b3431784960c5a534ca6914da0cb45734a69864a0c845344c69830e084c633c107025d31961928b6896d70cb41928b6a82bb15cc1da8c63060e18fc32086950d1e192431b85d302ba0cea2dcc6070b7131860c78c6098c7043c27b830706f12dbe27f820887970ec41e54b43877a0ee41b94b3183120ec42b985d309be277e32686818d061a024eac9f113be04b44ea4a8395062ddc18f8b6e95ef2a8c5bd8323179d0c5e253831695d3044c04a815084eb0ef426a827506a129be5378af706462ba253bca7716860c8c598431781a60c5a630c3b10af60f1c60f82368b5f01042d7420b8466082a62fc371032a0f522efc5f90bbd098e169826298bb032418c4c5b87760ef418941e5833e079262cc24b01920c5a62bc4ff0415315612583168b33191c2cc458d8146076a249c423092607cc1f181b70b1a197a106c23304192e4e11984ff04192dce08a815696a7067403281c294bb29745b9829116a5297614b828b172529165228a3d05922972629c56b0a313146077834e980709042228c030bc1313e1658b78989b05a40b98102989708cc24c849d041117860ce806b038516c632385b08bb714cc25d450787de0fc428345d386c60f1a2d4c18d0aee0ec423d8231014607ec324864f0d2a19cc2dd85e10d2616a43388c4903b602dc05c8489091606e420f804b00ca00b422183ff038617742ed86470cfa162432d85d3001a0f8c0db80e5099e059c2a4810509ce0832624c47b0462028c0ec42358ade08d2623c3b10aee0f22622c0310351310e203851708cd31062058443033a01940d681c1187f175c2e145e98d0e17a261ecc3d16c610345e14c3d880e10245b2460b8b2a182a60ec22b183930ee019825298732d741678a48986f045c08982be986b17ec619c6950bc116ce325868f0b65113e2278482986330c45b18c2916a930c661882cb0592293a618cb9d059e290a617c163016d30b627e839d0a7530ae084837a98530b341648a38984f01cc1614c25873a089429e4c2394962eec1678b5e98430ec40c78c1d0792307e30186518ca6194260ec18f0471306e27b810f0405056e24b84bc82b305640b4815a98230f8c6088466835710140d54c19884a013c13746898b8a16563448594982f048c1ba85090759305630685c6982700fc0a5809e982319943438656834f06640d341ad833200dc0d64c0f8882118a333c44308c5183633e86668b1718342c5861b8b9606a2304c61b0d0e1822606c61b0d0e170a5f5c3f707d216be16f82628a7f103c0d644698b9219b42d743d987720f62232c2490a7d0f7623483dd08c914fe22a807d0581030e06280c303010976122825c8a7b14f42a5853e8bab068c5f54301877e0c022c6c58d0ba9185e32386169817152424586930d2a19ba604c6870c35184612282628b07160c30846618c221a1c3304bfd848a2ff22ebc6870bad30162218c04980f03bc0c0466385ba098a2c3c5870cc5184e2c3861284c309141304c058cca119a601c2b30c3e1772600c4670c361a1c3324bff8ad6122a2e8c6890ba12ff620b826297f7031c070461f8b16187a2e7c6870b9d2fe62f58bf78cfa176a5fac0c901c12fce3278bf18ce616a2078c0f101e600a25f7c0ed01d600a25f6c4fd022e0e322c8c0a3017108de11582368b1f11ec2bb83b3014606341e486490c9e16442c7863f0b5219c41bd80b7059a1222260c075038912ee26083e909752fae063849d03d92fa60b5817302ad2f9e089811705852f962a98551026e05040c04be382da05d40ab4a0185120a5c1498a00835306640d44bdf8f521e9e18387a6943b01045ef49d7807e03824e6cbe1139a00b40188a1c939b2f844eb803713992f8601780350076273a5efc2d704c5) (ReplayFast.packedGroup 6 0x27410f8b7299bb02740a84cdb818e07a2665c0ef06a12a0e1e58a830a312cc62b68b309967092c124838a85770aec08e838e91970ae44654c7981d2134434e48cb8a96153c1c781750601231e08483788c3f0bd4179841d0c3e0ad2461c10b040522f62ad853a914701043314887822e0e5c0ab487587ce0fcc25e48578c721932400ca9117860cb41928b63175a01045f5825d05db0dac189405790ae21d4465805710020bb4443818b0102108c461857b19162fc432783c890eb231c443856f05da015c04e88a3010220040c58cd910ad015e02b88c6905706440ab405785da015c21188c31996221a33bc6410c95015e46588c7110e0bb465988c300ae228c22f88870ade20040c5885708f6122433b87458c0a08e202bc19300ae0e845b98875042a2cea176c8c70e8a0bb2098c237026216dc3014747814a02da3a2c8870af20204400882b030a215c64585a797e2180411c42ed918e221c2bc82ed114620ac02b88010116061442b8c8b1962169c22b8c3309f33124266c1b903a50bb626688cb105611cc463885700ae0bb44618745110d0bb62be839f0a7a0bb429d841709f212f23a2c801030a015c3a3874518f2084c43a85a918b51336443882b099a020445e44cd9002061464b86030b56133245ec801030a325c30186511902230c2fe867b0b6e17e42b7821900ae28d404588a3117a2cea66cc45f1961335e077835299ab044408980288b7b2fc42de4cd38c82189a668c66f0911333e08a8b92999b105c25e4ccb8aee1a0a2c7c10f09ee163a664c54d0aaa14ea663c5a50cd533160e281d29967231c4008857110e063402b87470e8a316c63c85a91965330e269856499830aa465fc47d05e512862508564997b11f40ec4cbb886e32e62c385c4996f124432b4cb58c0619441e5461f8c3e16fa659c21510e932c6051847b0d35325e10c8234899b133405b4c8b814602da640c56d0791301e20b826094f70ef460348b58ade146e11b851b112f19ec2fe43e381be0374014405790020f8c11280571146231c10888cb0ad6117c443818b19151336051885680af32041f18057084715f464b40579002015c0c5888680af0f8c64083a10326231c465856b0422221c63f83d30c0219c42fd8c330c0616ac10f887509de08ac16381230e8e1d1453d836d112e22d41da885708f632942c88c490b1a122432d805700ca06f4211845b099a02442d285c09907063c63c4c6398c61222640c8c3042220040c68c8087c7231c400882b030a08444438c850c0616ac2db83e31146022c61743e39906230c1f18caf8afa0e7c656c19507ad320e641882a993b010412e416382c632822ecc4f705520dea267c0ab05e90f8e465882b110e089c4008857118e07ec108847b014632142fd8c3303b6076430086710c0616ac0c3856f04561d1c3a28c9d194a122c2c8845908b62d4c20f804b0bb2175c5fb85d10b860f8c0db81a709d2133c4b0865a995714141c84ca989a203a419e4c7788f231da653c0a505ea0a442454ca581463282651c03f013d328611b8c7d016d327e23d8c9d990a31bc24445b98b721a4264dc16d02f6040a598cb31079130be61781309933105412d4c9783260e8c1eb4c9583260e841eb48bd872622f408484ed06f204bc19285189927045c1c74c9188f20bca647c32516b5323608484ed06f5322e11b85fd0c0219ec33884890a8a146a19fc31d067d32262058c1b190f30542334c85830e31fa641c2110312320663c888698ff15e411b4c7d8b56180a63dc57b046d31e62bd8237183e0f2263bc0a505e531d60e781cd05d931ce338848a8b6704c42d983c898e311e413382f498df181433b4c6d832a0dc41ec4c6398560f2a627c10909da0c1c1bc4c3b879230ae3288674984313b41bc4c0385962ad2598c51b150719ec325469f98b62fcc05c45df8bbe170234ec1670cbd1a6e05b84890b5a19da34cc0a501711a5606984a703dd1a3e007801b01c116a611985a882bb13240ae44938336124a346c36316611a1e5368a828ba715cc2e946838456308233ec3b318c519ce1668c4e8ca701ac60142638492098a2c6c2310b1908d611582348c8f08f461d4645876630aa29fc03b0a7d181e20781a8835706640d541a58332069211cc22b0471076611881d8837f06740df41c3833a070a0e0c19d03810ade12082b68b23062c2c843c987620f22134c23f04d109be11f826e83f308bc0fc41b7833606da0dac19b0369076e11881da8567090415941e7833e079a0f1c19f03c5094e11e825284d708fc135426d847e09b2187c243061d0dee1d9837a85e70edc17945bb8c0e16ea302c6070c0917be30385ee8bcf181c2f345ad8c0e16b20b3c65302cd16de32985b68c57194c31545f98ca619122d5c6530b5517362fc85cc8b4b17e42d2459b8bf2166a2f6c5f90bd90036323800c8c7b191c31e45a38c8e168a338c6730ce118a633986288bc719cc2f146358d0618d231cc6830c7119ee347868c8c831a3c32046338d1e18ca311c68f0c45196e34a865a8b131a542c4463f8d2a18fa312c6950c4917c634a85f08cdb19b433d45f78cda17da30ec67d0c3917d633e85f48b4319f42d046578d0e195a2c0c6870b0118be343862e8a931a6c2a446978d3e1522349c6970a91197e34e85488cbb1a642a4465b8d2615221f1c65b07c5)) (q (ReplayFast.packedGroup 6 0x272e20a8c6a87ab0ea41ea8150938f004c18a43bf87760efc03e84550589267e169899e934314241d5499f87760efc15f82bd00220f9c308498580320b124bfc0ab197925f64ef83c292f716842cb4979928608e24bbc57718b625d6615848a928731cc300405f99ee017a49dc32d0646250c49d849b15cd25b6064831487ab0ee41dd8535074d058e2be83a307a904c604581850ad608640b1813092ab141408f820c8a3715bc276851a92970ec425885d313be138a49ec0cd18a9186e2d1861a84b3010c12c89da921b13f41c44259864a283a12bc455058500ae0208043005600440078417082a096412b893d064a283c0078011005624f4486832514a124360078011005624f41928acd001e0044015893d064a2f0c0078011005624f4192894b07fa0f940d485cb0b3224344aa82911a95255601581a90b8630240078b9f05662e34177827e921b00ac1fe81a90b8e18342e585990b62170c3178583064a0c7c1f383e50022003c16182c105de24bc4aa83bb06ea02fc5de89c3176e2e341c3828105f20ccc1a4830f03020f7c1e780db0246022c48683ae92ab0f9c00882c105860eec05f8325063e0f94015800f01b60164091812d009625a45de8bb7171a2d041c3838505020be417b8349068e06042b283cf0a5e0eba4a5cbdd15aa297c4a58a1a92a7019c166808c9297306c2e585b10b86066405f802b04862be4025858100ca2c4c01581c7169a04b406d493d951e24f44ed493f820203e40c0493d87fa288449e8a9307ce0ff41f28a63127e2a1a4a4c3a7022e0eba4a0c117072124fe16182c10352170c2c182ef125e0c7454283bb05020be44a68a8d15160e1c1a48101030124f65488a63059a110403381a90b86172c2e38c090b46183415a809108ce0dd40918509075a2a320dac41f009606d2159c06708820aca497c41d05220134136492d883e339a21bc41d052210da159c2cd056524ae22181a9187e2d4a493c06708820b3460082b28beb06a410e85f50b8d243e1118cea90c300dc01889d0909b03040f3886103511c7e2ba82371ac2138a0efc1df0e3e2132430c5e90b8521360e6892e8e3f077c0e6871f124d1d16164893e8e3f0cb449e85db128110f60c38130847b1044114c03d0351077e4c2895f134205bc0bb8229125e24b44938151007a10440d485c30b9617342d880bd047a25a46ad81f3089a1d140fe892b12d2066c11981df0426213c0d881af0b82160421e80610389113605e80da8453257c4d0844d129226844be80bd0076243c4b4819b046608a40e4896d03fa1c7c426886b10c207540f881af19fe170c2c087ef00d235624a3c00903cd1136226897e921b1424233444d921a251c191832d089a104401e895512a606a42e3860d12951136226897b12ea25dc4b8c4131a19254e4e589c712f2126c4a98d4892971104164894a92ab25546a28d4910ea267a4aac97b12ea25dc4b8849b1a66254e1f384bc9297119c28481c9097625ea4a3c411007a251c6a2844d1a92252c4a9843d07ce0fcc16481a90b8e183462184671a322552486c411007a25a4119822903fa06a4426886b10c2170c2e581d503e2175c2d88d63121a07443f789530316110c0e180690b79358e0fe823310c225a40f980bd0e8b0ca4196823310d6036c02b81290e89358630286849a670b6c6994d5f83ce17b42e047458aea138c3a286849abb15d411c44b987ce12e26adc23310c2218c10988169ab3062c2de4d498466352234dc45f0d353496025805c934308cc66d894d131a349419189a09aaf004c00f809e889b08cc2268d489aab17340d54993982a118a2eec5dd0b46346a4b2c49b18a9177e22285df0bc125664b28405080625624b2c993082225926a9c3ef08e9354606085809a9f104c25b83f308e920b6209882c9a9b0dfc1894d4b809a017225cc3f30971352603881c49a8f01940464d379a6e17022c5c58b04a535161198d4388aa01f40e24d41806206aa69fc4430cad34f622282b29a77004c3084cbb880a32ec0d549c9881e272269cc019013d34de2e681a89a6b019c2e585a3012109a620e82689a670dfc6134d3180d6111415a4d2f80ce0242696c4170b5d34ae2e4866d096934a617086109a4f126c25b4d2584661a52691c44b08e9348602086109a3f18342304d139a26023268ec21310ed331e66380909a3701940484d198a1212fa68bc1fd1a2b110c5a94d138b42171a688c14b13ad343e29884ba9a1b126c416c531097d206640d8819042a20b2685c41505ba096a137c291083a01341374d0989363172683c47b0911341611684ef0cb533760b6817519b9340e43c821510d934062bc8ca183163282252c6050d2d128625284a099ff00ec0d24cfd88f6122a65fc0ab197d33ee077810299c706340528ce3079533e602e8cf78d1206a2541c56d15050f560c983d499eb06341e541f989a203a40fc4cf38ce215222dac6710b692cc62768b30974b13242714a4582220542339ca450ce62d641678ba4819b0344066818098a713b46294cf1846604540c04cef822a0832667c223199d31ee0c78c7a99db045462b4ceb8746064c5b94ce9831631242bc8c330bf608e266cc1850ad6022c66c4cd18cb63342617c1850b5616dc6174bf397e602da2dec5bd016d339e02581b699cb06246404ce385e63386314864e99bf) (ReplayFast.packedGroup 6 0x36f21bec09d0742064c1be857d121e0894239853b02ae13ec0898cc486fb0dc41b6809d0742064c1eb85670a96337c6e28877042231d40e782e9054e015c45f880306fa222442dc18b046d0df630186010bf219c442f837d10b6234c44388d6917f045c6b3815318b2037c1f4826090bf2414478885f110f10c467e437d917e13dc087830706f921de02b837111922264443819307ae159c1b68431111221dc42c88b7117e08ac23d8cfd076a132427b8cf29b8b0e8425d805709622ef26e1c18b0af2329c11b4dbd8ae2370a2d3c5a7016d35fe01d81a908d311a406d4d5f89360c4a69ec43109c92b3e5678b7e99db0e846b24cb5844a11cc29e4c938086097215ec453057931be2b88dc496fb15d40c78c1d06ce32d2467c24716f920c641888ce987715dc2b688e293ef10444fb48e18ae6238246fc57111bd133e23e84ce97b313f46494bd3844633b247ac19f1abd23be47688f506ae23ba5bec42707f523b61b188ec96270e0c0904287850e2d441468b60850f0a1c1498b8895371a1c536832906362a6a51dc32514752b3e5e883231549299e5898acf14cd2c4e190832d14c92b565d58b830522281252ec57716262972569c5771876122249ec93d1b81285663f893d98de318a2b1c06b1a7915862b185611279069634481a4881b103456a49f78812100c56949e1880a102c2088b7c93bb2b2c1648abe93b327dc4ec89dd064227824fbc9f7065a0c8c50a49f793f60c944fb4acf86462b3a55ecab714c20c9455e4bc9868227ca476c35b11d92e0666b837291d323a41b188e693d335fc4f44b7593de2cf414b8b2c889f0bdc2274b6d97922dd45c0831d16d92f265e4831b064e2f4a5e4cbd906422f22253c4a71b792bae026804b15d5250e2bc89431909371e06683149b8b35dc21889749b8710c42454a97952e0c8453f4dc18af208e22c5c4110b15318e2bc848891b315dc63148d5883e32ea424cc6f18fd0a761238245053920c64248215043220c2424c8d504262122425c4ed118d20ce4258215043220ca425c84b042623622d9c18d0b652a0e2588363150516ce04585b291c315d44704dbf888e11d26dec0d3063136ee40182190fc909e613c80549b732d745da82c9172d36de00a8021013d34e60078d3891c315a44704db580f211426d9c575046d233e41b88cf042e23826d8c45f17b536be43f886b0cfa22026d6cda31109237e2b9857511bd2e165038b8505222eca228c451038936ae5038b5d052e2eca6d4c42704f5369e5438a91059229e26d2c40b00bd252e444894b10c5205640a821910b1368e414821310e501be037806d0301368600780110161367e028827e9b3b0a7c152836f0505332e1b78cca929706244a54d9b8342068c3c18a170eb936661548b9c9b2f18ac3014d9592aa0ea211ac187043208d46b08d889b270fc41f984829b230edc2ec84f71b15363e30b826e9857067c6154d8d876a313c2768d8b8c821a4a69fc4811a7d36262b484b109c5361e08b83189b0b045c0a94d83896214624bec0b103011f9e0c487e6811f25f404745b98bb2334c660412f89da042428c85b9025d14762b484b10a39324e1ce8c929b0315cc1e54d7f96120a5c580433b81d20cea6bec38f1af135ee4e98a4d052e28e22c2c5950b0935e662e8c509aef15dc1e54a5d8aee0f0a4fcca5d13f135d64f28ab5052e2b2202fc03100bd35ce08f81190631347e18c834e8b1700f42c5461b9a3e171a000c0370c360002630c2df04b9024e2b98092942f047c1074a01910a3184460494b8996252a4fcca17140227e21a4c05306920a02323c2c90c8d35c616682f28ab30db4665409386ce15641e5408f89961392000c0930002023a305c60b0c8d35be24880bd03cd044633f84e281ab044406a4cf7806233da615c2431855213624a884c8bbf09042ef4d6b89a635aa4a5c5691295327e2bc8c9e994b062c652415d86ba05726adc0cf1ab534ee0c68d3a998302ac66045d9821e1762645c18b1915174e1d885d290c300f44304c97830e325a443c193110d14fe0cc853e97cf0eec5f34c01880630020e0c065088607026b6c37f058535ae1fc83f701e200a413b83508187030c0704229880608a26b4c49d0979252e1b1894a99c30f2467082f49acf045c1c64d6583260f4a6b1c42704fd27f6028818093e727cc4fe8d6305222d824fec9fd13e927ce6b289fd13e535965a88d63852e0a2c5c449fd94160a244fe4cf799ee01626adc17902ee12840f74d598426209a6a4c2131045351622a807d074a0e741614ca788f2029430186010b5618ac3388ca7017134fe23f83fa91970e4c15c88cb07ae05a40b6838f0aae0c0269dc0a317e6316a341c57b0d0534ce052847905e901ee03d8387058534a623c89769a330d5c33e86770789343618a83e91a75079624881e499ff105c69045519a5a1542675c2dd07a9185e30b85ca92a303fc4a84cbd8062012c67c4c738082098261fc19d07fe34fa615c0c1092a357a600c2970c8d2f7609189a096a7132c32d4b4d893a20b25a1c28516850f1e0c7857b0472307c1e343d5877205c40bc83bb07a92c4e615848895f307f42f04ae789be1a0432e426d809e10941364a5f8082105469445518082198c2a8455993be13922a8c5590aa20ee41dd82df074e0ea40a7853685c30b8454a49d185ba))) (q (q (ReplayFast.packedGroup 6 0x3a600e80810f1a1b0c38480e91a761e2200ec6c306c21e5400e8789088a0bac1cf83a30ee90bae22283610f2a00743c486c305d61de404584230dc90bae175836108e61e52222c01d0f12292c074c3610f2a38ac3c283b30e121b0c051823107461b940c2810901d216f200ec78d0d861c242228d3b0d860d843ca824b003a1e145f383990ee90076361878d031a1c2423d8ad3003a316c1b0897707fe249c3248c330b1a107c62484430c7e1e54352823b0ebe0b1c1d28c110dca13c4322475f86ea1c243c686c318b619246198c4903720f041b087950ef20ea42c78ccf0ebd1dd63bc808b0dc911163c682eb08ae1dd200ec6c3031a1e342bb870908f6028c1b087950d4a009c00e80230476005c5698c5b12ee3384324864f07fe107461986250c7e2fc46248c910172019422282cd005a30446fd8467074a0e6433286e50f0a09bc6c0477d8492092c6eb467786aa2a6a27cc18d016d0d861b086e50efa1e4427c839b0ef2117c3c644f98f0a19dc3c4856d0d8606341e4864f17e219242f88c330e12028c3be84f9080e145c1d88361189e08c411d878d08f6117c22c8d3b189202e432d858d005a012c2498c1906191e463c8877c89f319dc3c4856d0e121b0c051818d0792193c5f884f917e7020405b44f98cee1e242b68c4f0d8606341e4864b0cf61464108864918661c243be845709f21e323c8c4570cee1e242b6870905d602043c886c28efb1df43c6479181461e060c68bf307911df633b87890eeb1c2423d8e290d851d361d0809d05c919de1b086e506fa1de465987850a12091c124824b0f1a37bc22f8d990efa37643c0830717590d861b081850d850d866c687910ad2313c66c87750e1208c471083610f1238b434b81070cee16ec074ce1d0f0203a43a64e2d87660edc3c288cb0ef936361b087891b1a1e043cdc0ef0f3536363c885690eea1c241188e21049609243af8cab1b1a1e1270ec0e30f35313e124824b09de38721b0c7750f2215a471087090462092412583b103120d841e586490ca2197c6828e1c8eeb1c24123824908ee11f417e877c86c30d841ae87751c3e1e0233bc70901461b0a1abc1890ada0d5c6278677079533663bc878d0e1233643614e2b872a2432175c24504920bac33987789c530634569479b848e092c1b6834c8d930924125876119561e6a362c57307860d9c1ae86c51c3e1b22713ce270fae15dc3ee4e278ae215cc3ea490d8492092c4864e2588f22362711c0ef06993886265874c99670e5c6594c6f86ce31ba70fc247049603bc1b7834c9c3b1d7c2768cab0f092dc65e28b7106422f5270dc09d05d532ce08b8cb29c33128c1894e17993a324c0a94e1588be2b4a709c19119e1384610c88189a3b347440c4d8583223612541c2151505383e29685230ac9383610f8a6e95672d745db832d151528de5498323175d267616782cb133928a651b8a2900722aca51bc037007a28da223c447089215924bec06f12f92aee238846d07f52ae60a58d6493ef126c18c49e193c227dc55d83ff157137ce6f98a4c9c1706541ec494783fa251c0e1402b84ba00ac12d4d8189e2231a309c18d1b0117761bf84a6861b177468a426f809a090c2c18581061a09ba184c04d083a090c01683ff033a019422186590b7e184c006830904dd0e1622983850585382620b84be9c0f126c702c37f063137ae5a5832d165d34f6264835f1a79345e0c2808b1961330e1098c8491e30a1412d469b85be31aa0f2cdeb1a2d06ce2f4819b092202f432b858103660792321c3bd198517662b5869a85e70fa423a415f855213dc08785d906f6190c0af862905e518ce2b885ff0c021a0433888f109c90cc61e583310c66192a701c0a51a010dee1e4867706f5380623d89758aee25d44824dff87020c4a6facdf514a137f624f88a49bf71de43bb80289bf30b1c1228def186137de20281a69807300c55f4df596ca0b3c5e14df396c20b3c5df49978596265a206c403081937c65da8b97059a29226f7c3f507d611d26f6c3e5050137ae2eb85c3183500d601a812d0121264e2058993183537a622184669bcf10546914dc985ae372265cc4051a8232e421b4c1f920a307c6e04de5822e064c1cb81548c6f190431b4ddb8afa0e541e8411d823a376a6f1c0ef1b67064408148978a32225c6d94de185363772105c11f0a0a082a6efc6910c0a08da6eec41704b5376e08d8028887b022c21e4dd985fa0bfc2ae817b06a5375e27e83909957047c65545038a02140c1fd4dd5808609826e9c34106fe35b41f983129ba3086445a4dcf80720ac430482529b9b00dc30342b7876e0ecc0358445056d372e2be83d09b93010404f4d9f85f2367a479c5cd1835185e1d983b107360e8447942698c2e09a2158c3b707660ac26e2c01b18a90abe1db83b308820aba134c3b7076a09a2158c0670561042e026826a80d3175c03481c30216160265ac3a5196936a622082b490af18642e68d40867b35dc42b833c99fb350c180425780fa095a1e9c19507a533ce44c849f8962015a24cc4a3093e159224bc499092e159263ac4790911243e1b58271054524162bb8cf491e3151c24548d7843210f2188c3110721234e13d8da9117f10a42b24887989a054a43bc2e905ca217e20a82608acf0dc41e9454b831628521bec19307420df41e944fb88f6) (ReplayFast.packedGroup 6 0x4143df88cb0e321f846ec87c10fa211ec18487c8820b021407387e1010a039c36b83b7021202140738d37045a11e432f862b014a1e6c3e48c710f4a03a61b8829c81cf04242b4821709de039a044c08501d213bc04487b281d3021408480890f6615a410b80e7896214643488605192e0072044c089010a1f1a044c1230dc902160ae824b17ce03a41e286eb0df602140848245049e10c45b04085878a092c0ae8be70dce1acc36c8e2b0dee06341ac81090ae60f2c3278bf10c9203a437583b10d461df4082822d0476387c3788589017202dc02480850112039c21bc58500b90f160ae80e91c560d641e286610f590f160ae8e2b1c4e0074109815d0efa0414715873f0b661ae2184cd8b0cf90b8e122824908e6386a0aec15d0afa32b40ae815f06121ebc184815d08461bec18482e3021200741098575021e007421e86d0861304242b8815d02be108c17184f7076608b4123824904960c2437586df078a197c6c885f90dde19f46ec86f0878b091c124847708f20bf4377430986120072185ca3911ae291a184c1090ae205740af842305c613dc1fb8023048a005c12481870426027c1858c310a6a20b4184860318fd0c2610984f7048a092c184430b8d8e216c30185f90eea231a184c5b70bf231a446380d7064a29da175c4791b210b8e0ae81090f9a15c421186f302be1ea4083801d0d96084c21e415f848a09241cf82ea82bb042412382490496389c0af87d50f9a05743e282e30e2a11f46ec87ba85c71d6426584f7076208b432d86490ba60634368415f82be0b1c7138509045a04241ac823b05c61abc3e5845d07621c44365847b031a2414700864911b210ac217865b09e613d460842e39c4e08b408483b309ee0c246c0879f0cbe17e418587570766389c3cf81091b02197c31d835906f61f0c1718e1f1c4e0424122879d08622b9c1908b6085c70ecc3cf8d810cbe17e432d866f118e0b1c5fc87b9048a0924171845718e90dee183833a8617091c124824b1bb219f43e143099c4e0c2427b83b3045a042435d84cb0616196c32486c4861711ec35a4309821e13dc116818d1a3204241ac89050c9218fc0c683b3058e14241bd837906160c2435683c50996196c23d870e878b0d64482864f0ce2192411d83c50cb612244bb84c7088210bc608430986b2241432a8649031a091c1258309078a196c261835301c616ec0518704878b11ec382430986b2241432484cb0cb611e423d82470492092c6ec870c82bf389c116810902be1eb43d786a50f521b1c1d884f7086e316a0afc109048e0924125815f078a0c243ea87cd02ba37643e2430982be0f14713822d02120d6418483b309ee19146c0879f0a921a4c33886411b7a19f43ce87c306de191a322c4f70766389c116810906b2091c12483c30ca2191466c865e8c8b132c382858f0d750c26116810906b20914123824904961f2c388845d0d960ec41e180a31c0211ec0c68d3b0c92193c5698c330cb62fc416682cf03b213cc05c8b4f06122d5a0afce2706b20914322847902be1f2c38886cb031a338c69d8ad3010230a2330ca7d003919163e685b90e2911762658754886f19245a9874e82bf057c11681091b0236421e2ce27045a04241ac87b90f761ed41d884f70ea20f0c26586510cbe11ec38641098e2e1b4c21b81090fae0d640c683c50c9e19c400e857b1a0e1f7221bc6d30fba04243eb86450f9e1ec438b897708ba15dc1ac818d078a193c5f88245048e092469d80a3059e0b3405c8ce3169e24bc33084368f9f04243eb824504921f7471387e30c9e19c438b86d31a761f3c68347e382121f5c3ee8359120a1b4a3e7c45701020b9a37eca93064229e2084c3f70046091400b824904962de408487b10f9e1f8c21186fd0da6027c0458c31148e28e441688d7864229423e7c3f707d6142425b824b021237bc12287b10fba117c5b687c716f2008c00b809f1966052c400410996f20b1c5ef83930f9e0e7c3f184ed048a0924369818502120b9c22b8dd1003904265bc82c717be0e4c3e78109073e1f8c633808111ae00725bcc24504922de417181d105c92de601180170f622de421186fd013e1b4c0458a4a96f30fdc1f584b70f621f74122824b0fc637bc22f8bcd16f20c845ed4d8d814202da36cc0a30db13066124824b0cb634142768c188ea7132c3a94ae79b02313c1ac879f08622b9a6c0c4cb0ead319e2b585690fb91f061da83b30f81308610b8c66821b04346104d3789961d6a36fc4cb0dbd347623c8a148f1312543c44cd988ee0bf2627c2310e2530663e58cab0ed92a7e2bc848a8f3f11ec389435986aa0a741ac478d832a2a7a1acc78d06b20d6c3cf47c7849237e23c6c3550f1a0d5414e879906ca1f1a5fcc6f7074a1eb25efc6fd07421ec254fc57d07b12a6e0458d3a8f2b1d9c65587c08f2313b42b785188f1b091c1258e228f1303043c2c1fd03ce2fe42f04779822a081a3bace2b0f360e7c5ef475f8332102c2208d368e57384468e4709858e1b960118017013d191e122824713f2191a361c58b1589191e14e872a8813102432346a588f61c2a322c47b0e2d182e305805c888b2a7c1918bca86c3155429b40e98732243200ec3610f2a091412480e9003a0bae23982e2803b0bac3c4801d06c21e5401180170846027a175c01d01021e343848d3b0d85)) (q (ReplayFast.packedGroup 6 0x65c57f89e7083e101401885bf0cb200342e881dd19cd0d6638183890f261f7c36a847b0af2062c1ac43898e4a0e240c586b687131c942b78239078a0e2435b43c58e060e8e23d874087130d4c3a0437b88f60d4a1acc23906a7180433886030b561c0c0d08c630612322a183c4e709da13bc6cd41f783ee059a101c203060e0812185c4590cad0c2622b808103a50c1e0de849283e708bc0d181a1162a2bf457081ff03e308040f881f30d390bc637a82130ed50bae36086bd04261ac2013c18b0af2009a171c18b1b810a761d08be284a3094437686ff0dc6117c133c18b1a390946045818504a211e40528e030bb21e4a128c7bd02621dea125c6370cf909260d181a104422dba073c11f01cd091e0a580731945091629f803b08d108ee53686870cee1112116c8930d0621e2107c1cd02a905a614389f882bf328c67d415d864e0c745b44109842e2222074c189030e061440540e783460684282820e81130e441c584fd075d02162bc8978804f329c6e0401d89a20dea00bc01d002d008e019860a803b0914123829e802f022400e8017010a04241ac823b0046009c3b186a90f5a1b1c11186130e1616a43d74027803a0e94171402380461acc04486f702120d64309864d0d02007404286e109fe15cc00b86eb0dbe091c125864708e62e04110854d004e14da011c089002e021408482470492092c07387630f2e32ac1d4802301de1d3c1a984cb0a9a007400b80850ec613fc04487ad021208b429c84ab0d1a10c43d7402381120d64125837300462f12073c08906b2039c1b9864681cf0074122824908e60b9c123824b01de0d4c2aa854d003a0fac0e681c901ce05a429b40e78112021408483590eda1d843b886bf05d61c1a044c79b003a057c00b80230f5e022407487968113042412584311755008e00b87a704a1007600e824b049202143b98cab0fa202243e48307053a1f6c07382470046099c5c14089803a0a743cd87da803b00741fb83eb096e0424258815d13820224073830905e215a41db879b061613b428c868b0cb613243a9430b81ce0214185826700450c2e124824b0f290c261238b8c82bb04242588569053a039c1db80850492092c3b68c4f1b0232ac3e584ed0a321a2c60c847d0e25007608484b10ad20a7407383b707ee0fac25b8359048e092400e8c4f1b02362433f8b9f171a0bc460c401d803a005c10c873302ba1b7214ec29d00390bae2188e0084a3005c042824904961d8c65587a881cf0fdc1f584b706b2091412580e716ca2ebc5db832301fe1bf2073c2510212091c12484b10966039c3df87db05fa1c6436b87e108ee34ec0c6892715a509461288245048e27ca128c79b00470fdc1f584b7010a042412580e90f4a008c3cc83070d91039e122824904962d541908b94811309245cf40278956138a00bc0170e85008e2588bae802f005c01383f7048a092461881cb105a09141248023180602245cf82cb16c9022601b80850212092412584b30352170c2eb808906420b2c5ca4089848a09245aa85e11601008e122824b0615005e0428027011202041638023002e027c0e483a3199e1db435f8d3b0e0d0226163810907ee0fac25b8def011212c422f8bc281130fdc1f584b7004e0b1c04282470492092c3b98cab075a1f443e3814f029602243df82fd0aae072467740898492092c1548b9f150e0c945ca4027858e04241fb83eb048a092407384b71bde19cc04481c9039a02143b983f7004e094408a81ed040d094612482450e1219ca0b4cd6916dd039e0738251039e072c5c98169003a333c22b82eb0afa0f5a175c29d0f3e1bdc0c3893c853b0d641e3425181ce0b1c12282490ce6008c00b81c9199e027a073c90d010a1da412880e7048a09241258ba116d20b245e640e7810a24343b4824704960c1c3b380e71992335a128c3f7004e074414e81ef04a10a76122824904962e845b482cb14a50946042824504920c1c3b3829d163e2d645608a2904a2213214ec2470492092c1548dd90ec908b604280e784421c82044c4b11b610216084808501ce02241fb83eb096e12c41228b6504922e7c16383eb07ea0b2423a8bc281130bac073829d011204241ac8cb30f521d3c26583b30ad213bc1168d890cfe196c35287ae85d70a740ae808981121b7214ec29d0112042407382eb0ded0a7614e87330212039c1fb83eb010a12dc0fd802700460fd41228249049612c457b81ef038a2cac58881fd16960524172429d853a042407382eb0f590a761cd810901ce0a74175c01d09de063c541429d81ce0424277822d0f960ecc3ea8d810ad20d643cf865d0d0236220aec24504921d32082c22d0ae20baa073c08501121c0407381091a6e08b41ac810519661f6c1d8857302ba1efc1e186490cb611f438c415d810a02243808249049625042ab824705f90416042875b01121c04084815d0fb61f4414e8719020a0ecc0738d37045a0d6432f863b06f61e6c3e4415d810a1f441d980890e02039c0848d37045a15cc184815d0c910c262b983590785039e124824b09ce13dc4a087d081130074084808501ce02243ed818906b215cc1e586550c0a084c63d415d8cb61c64082c47b0fc1022608480850112039c0ae8105053b15c43f0415d8492092c27384f70fa20e4c1c44105821208b4042808901ce34dc12382490496) (q (ReplayFast.packedGroup 6 0x1c74277810f0e6e0e6c15c82e908ae152a087c70304620ecc08781f70e35039e2848021044e1b6c0fd80e70ca6323439b42498a120e8c3a04203850227ca0fbc1f70d2d07762b5845f1a0d065e15c839905d1041e2bc802104221c0c0458ca48173350401880858b96166402e404f804208443a080850d6e01a4641804e80d306342bb86250c920f22027c741009e1adc3bd8085031a1c0c23d8c771a6602e46608ad30e060f1415582ad0482028c0cb8c5b062234ec6948649005a01341ff841d0c7e119c608866509e201a4137837881731adc3a0804f0ef631dc04287030aee11ec1c485e50cea3124683848b07fe02e41668d3a817334c46048c04809f0214010821103ba02143a08249031a15dc381804f1962028c23d84890cea16ac05c802d0cde30cc315802104222cc446c8e1507b61dea027c77b0e06028c027831108f633943248c3303b6012c2f8818d0aee1944091845b07620084108823119c208fc183865f07c6041c101404f8ef61c0c051847b031a385412885e503b6312422c845b0aee0ec4027862d0b5a02e405b804b0d4e0c22027c703014611ec0c68e1504a217940ed8c4908b2116c2bb83b118ee34cc120804f07d60c2469d43eb8e060c360518310861317cc01082110e0608c40cb802d061a346c277859d0cbe01a41014251831a19446404249810a00841088c82810b1c0c3a0847b0042084404286b70146092412887b70f0e1f642bc854b0316216c6e1845f0611094612487030d6e028c3a08085004208441f586ed0dc609442bc818b10b6370c184c6030b5618ac63b83091a650fae12487410d6e0df41d1c70308f6008410887490e4a1cbc22f854a8493021401083a30492089437643a38042089437a42498e061adc0518741010a11ec010821107461b8c2bc854b1a02216c22b80810c0618ac63b82a7059a1ba41cf82e8810b1adc38180a30e8211ec0108211010a142439289430af2152c680885b07fe022c04386030bf616ac61985911892076c0258de90cd2166402e8dc30e6902160428123044e0082042c12307d60fd4124808487eb008411086d487d71adc2848123010b021439a43e38ef61d74124808487b732fc267897f051e34c4310859b1a950e8e1128020810b1c0c23e83b70db606143a48021042208c4113872503f6039c2b78c970e6e180c2fd85fd09da146c2fc862b1866196c33d8519080e3234267897f08421234042437b83e2040a1acc05313f90d4e05780288623063434f4309817202dc026802d00ce01744bd809085e308940ac42eb88760f6c21c424b805e017211ec427117d0076125801c802f005c55d4205802e140a08ec017023907fe00b8cd483eb005c69f41f3802e0f8a0f8c01717dd03c600b80f08053005c01441d5802e0fea0dec1950acd06ee05e849111e9068e0c58238833b11ec54f41898ae234f20b3c2cb1b9d058e0c78c1e8237128c6ff40e588221032039c0731b91038e16a8de68153046c18840a78af630ea042c19d0bbd008601083590846029c381873b0d6e02143a040a78f160d643608021014e058c3c380a906c61e3a053c6c106aa02a4053878681530634381847b0146068448288d90c9e115c5f88bf303a5029e010842306b1021623d80a6804b11ec04240218db61adc01080a90e82061463f837b0e0500860c2870301460d64010857d034606845b782050f1603940e88db7073e14ec66484e709fa1d2c3c7878307661c0c23d823107f200942b884cb18f21a743bf80e306da347a072c3590e0606840e9845708e61ddc68b85710f1d02a60d181a106b22dbc38e82130e4900860548021034606841ac8b6f0f0e06243c5870301ca074c0408d3b05d50396381847b08ae2b4a055c47b127902a60d181a106b22dbc01082f10e0602ac109876f08f602a2055c021034606841ac8b6f0e061be423d82f101530bac053c353183900861f5802119061d2a010c3eb034606841ac8b6f0042320c3ae40218e060e8c0d180a915b6029c10081ff0e0606f41f58189076208c401081db07ea17942f1816703ea1522010c3eb03121c0c051802108ae2b4c36740218e06029c0558aa706b2142401081a103a62b8c20580e508ce19943358c090b9a158c11e8adf1b922b72072c1a103a60b1c6db40a9814e1c0c0dd83eb0312075c0ea81f103e60c2463d860303462ab438181af03120ec41ac8231032e059c07283f708ae11cc0e88a31006e2c5c4f584051a8233dc2e180a90d5616021fbc1a3155a2c6420581a103a602042bd89eb194233da0f9c18907621e2c2bb81f283e31c0c0ea81d7076208c40ff83f503e106260c781890dc50fd62bd85770f150fae37a83eb0e061e1c36687d3014634021f5c359034202040e984730f56022c3664309834606841ac8b6f190608163ae81070dc502a62bd8ca1011602a20eecc830d8102a60c787030df211ec50a40a787d6029c3c386f50e061b343e98c49186a330a053c3eb0e06068405386c10dc61e2c05181850aee31242f28c330b5619bc05b83091a0d029e38181a1031e029c35886f9014611ec62485e5186616ac33780b70612318a053c7030426041c63d85fb186617c4102854509ea13cc0ec80a30152029c35081dc87d7068c0d0835916de1c0c3b586bd0ede0f1662485e50713194462d41dd83422aac0d18afb15b2) (ReplayFast.packedGroup 6 0xa9407f8045053e0a140e7802108de11ac291852d0152114c11e855d09ae0ee432141f581ea0602054c3d5039e00840e581d108de11cc1df865907520bec17b81f504e602a408e83fa8cc3050409b81808cb3148c1df823d0905190e534839113b216dc05cc04b017108162a88d23040914e64ec8391052e122227ec18b015505ae0b58bb116be0c9c5de416b839e07440b580ff02b105ae27e80ff0396073c0e883e30412015c29c83710c8620640b584d48a73190c40c872b1296174227ec0ff039e19641f186610afa0db427e85388cc30dcc5e4822c8cb303fc1aa81cb039e115c1f1820906e2190c329cdad08b229741e3864788f6213a27ec4fd1c3105ae4ea864702d60a5c550812d14b50396072840f080a2dfa323c9f1165e0a5c5a445d18ba2220a322ca57161e2b445ea83c7165237340fe85c90bee086a104c955094e08220aecb7102ba2dec18d8bce8413082410384a31ae5190e6f58a7488a715542ae84528c77055c08981f28c1731442aa855d0abe114a24cc98d0932269a1edc14502760f6a1c8cacf16d62a641908a80840b08141c844458066012c305443d887a111451d8a3e8c6f05d40bf84b68243051c00c801b024100260428181001202b40144075810a060403a80288c3733cc6fa407980ea01e213cc3dd182a0d6204dca73165a0c8c59b40978136025c0f84139975a0c8c54840f382720eba057c0f3015e09e2309cdbb0fe1181603b82c28be7068c63e8c8a857b33bc4aa82bc8bcb01bc04f458590620d8c2c245e3801e0a02183c30700ad161641985848bbf0c2411e84d683df006400d8b130109048609080848197032c0f745d983ea0bf22e9c8df120d17464388215118916162c288d1042e23922dfc58b12bd11f63408188828f051c140420b88fa071c10545b99a0622622dbca67157916ce2d98bd1063e2a922d9c31d06562a62280c941195614040f745a988be23122c4c87b103e0864452416b82d628f22c2c833107105ae0968a7e828f141c11e414382e605aa09cc147027a0602067c14302720602065c0cb019d15ee44983c710f1159e6b683f31c0915966c983a28ac70dfc18a455187ca354a2a5cba7176e0c9454545438a8a22d229dc5711a2d0e161c2830880031014000427582de054200bcd6b04ea005a29ac6c316b90bce1f982f282d705ac0a8452f881637a2292c04118c1091e16d824681531404054450386fe0b4c1f382c3003e0fa418c43e1876a31e2137c3e104dd13fe0c888868443107c1104379858e0de227ccc39176913de01081f3084913d65cc8a4b05962d7a273c569112d139645c88a910aa16e443844e3909e21ac44085b910f9033e067818088b3220c6ac88708213042443540f181e20d3a1f1caf708b231941f144d5903a21e410c889889a328245af82971771114e2298308899f145c507438187020e9a263c1870471130e30d81a8896f08f423b44b3808621da19dc2410ebd083608e838a8233083408c833b0411128614f823d1b39126614989b280a7014c0778282892f0f941f884b68927227c1e3887a891f236c1e388e6891b010c42f448996ca323c53c447f8ae2139223ec505142d11de042828088d3007c0584235899608d221dc525087511761b78de288b30f8c1968af688a7190c26a81d4888f0fa4189444586460cb452a40cd819a315221eca1f144a0c84511443b8a5e0c2221cc23d04fd0e3e08e838e884b06440a8442181ee03f40c0437988ca30c219cc1450276060219bc5270745058632686490c7218fc19b83390a8605841bc440d882e349a1fdc07f00510d7e1af805686770cec0f643f9974e2c845828b390f122e5a1fbc205071d0d7e476836706be22c21fac175186e2d9c23f830287d7030c099818087c72a5c551407980f2060215fc2c1057e114c1c643598816069a042c08506b108f6042823c87b702144be43d5810a111a1e2c0851c250efe0428e0e877b021449f43bb810a371a037c08500dd0ee604284988747021424b4389810a234a061c08501850cee04284a08623021467840cd810a0332184c0850ac906060428180832f089408b839d105505e62b48d82801302141ac827e80070024001808c82e3306c01b8d1281b7109432b408592c6021418489b101b605c407f8b4304a2162c16383d5137d05c6042830901b603fc49d892881b70c244a8808501ae247406d81971321036e0b88939137e0b1c0188c1b0b9616c42d181790246024400480da82f30b1c4d883b9077605e44cf83ab0a123224220899a82f30b1c4d883b90776268460d85c70c1a102c6f48c8912de11041df898882e3035c4d883b902e205e41dd83a7075208940a8419799d626c2042c91d136215444db81971322258c01e8297010a3502184c3091355079e24a81e68613015c1dc83bd060f0d8c1ad88b0857300c465d42ad891e30fa155c3f109790946167858a849300c46924221807632ea0fbc64f17e213e20cbc04b12d5043e12e825b001e0f9413f4107813a0562073c4d10675013e35b80e70e06028c027802104221d2411282210e4a1b6c38e818b0e8211ec2bc8c85020e180c2fd86050e5e30cc239858d039a043c0cb8736821f13dc08740e78d6e092402782c70e06028c177802104221d04392847b0ad6062c63f86030bf618142fc8c3318921634073821f013a))))) (q (q (q (ReplayFast.packedGroup 6 0x10565d682c91729097e6f6825e87f3138c5d843eb884e113a1a2c291148103361a280cc836f107c0db41f5826a07d21f0c899112a117c44543d58a9e155c29b43d186ca08d21e1c1751b6a33f21d6c0c91a21084e26a8c5704250e364ee8ab48717277c23f4353882e3752155c3e505550c0e2a988bc85e7101420083ff15ad0bc6442868311810b562188632851b1a0c46e4259851a0a6412c89fe857f156c29b42bd978e2f5c1928a9c853b0f1c2724273812a0d4a138c2710bb109564348ca9116d08f615f838a845f1fc41e387fc8233003c00d8118803b073c00e420986362992103ca8b16ba0c8c5d34107820e220a00ec01d08e612ec00b401d808a005c54a8209040e10540e58d4f0a3e149c0ad84bd0936312c1e88c4d18a20e3422b8307003908262988d4e840f005c0228d4f039610546b48b6f03a22a5429882f106aa115c1b886531675081623282bc83ff00fc1f54193845e0f820b5c4d318b90466139830281cb0dbc628401d803a1a0c072818b0ff9041e0c687f0820b06343f3407f8116322a00bc04f008a07440e7801700fe064c08282d505ba0a74676810717d2055c021887703fe0a6c02a4105808a105412d801700fe073c0e880451396050c25b407f823211cc02282dd0396073c03f804502320b7416a810503a212ca08cc10519320112082c017008a041416e81bc820b005c1b88105002e06541798045082a013c63586110026313467d8c55040a0eb41e941058f1a005a071c291170d005e0228415039e072c00b825b05ba11cc1308043020e01fa00bc1cf039607440b5801702b2041403fcb3b02120824244401781fe011420a804f023211b412a816b039e074400b855d0aae0f0c15188cf08a612a200bc045082a013c08c825501ea03ec0b581050afe038c0e581cf03a2081c5f180dd078a055c03f80171ab608f418383f8840f072c0e780e1018e031410383d480ff044c03f43d5967616145d8411982d604142bf81cb039e074402284151b7e11d428d81590232042459d4119889208cc08c416b820a01144e882dd039e07441d78949084904160e781d1020a11cc022816b139605641aa845707aa124c1e3881b03d3213c3f88a9b110905ae0e7810508e614240e581d1008a14b46268b9302b2105422b8611002607a402b83d506c619145a241058a4601144e8846b08e60a140e581cf03a2115c29c83550536198c008801306de05ac02b810508dd05ae6778d94820b124c0f4865302a20e740b582c3003a062c17f810488df2ac44f78b4108de2b8229cc04513a211cc0e581cf03a2115c02b88df09fa31345c9842507aa36b4341887b109e206c68b87f08a5b11cc28dc9cb0089120618082ff09020a0227ecb39167a13745a044e3977a13745dc44d788622ee225bc19506e2040a250ca6315860c945664489977a2ea41928a8c88e321bc6a4887e803b21ac4408863003a21fa11ec96d022e08f2237c40f197911a65028ac3170632e45d54453818e038407d8cdf03d10f0e02180c901f603fc13080e10546055c1e1811704ee25b2181c0ad0605104e24883fb9a56069a1fbca79151e0a5c4ed40b180a202c2082c7ed0fee1fbc3ff87f5020a1fea1e1c0210c7613fa0fbc1f707850f5602b8855104e230444f853b0ff9030e34780c308d203821dfc1930742337a1c2c3cd07090eae26e84b48723025404c80288707025404c8353832207cc1bd433789c621ea109c86d10f2084c40e423d98b225b41f883f682a305d40b68150820b132c08241098e56042440c41ef88f6197a0c1c2f7053d05ae3bc80e5110a213c3f8886b1102163c44140ad815a0d4a0b0cbc116ca0a5c50740e5878e23040558854808b011425d80450a4e039429881cf082611ac152802102c2126c09083d11762182c4774161808a104c25e40e5808a12ec1aa80450826074423985310a4e058425e815b093632b45c089ad082612f4293853101c905861b880450a6226b40228413053e12f4293853108e60d540e880e5866e159417b84f5092501160728045024336ac08dc36500ad0116022845710a222543f984fd10f1040608d8637096e0e0c1dd40e5839e011407f816b01ca05840e5836d079a040429c89f316ea082408d863700ae060c0f78c950726048440c81df025a25320f7c55105e609ec2b08d4d0601060e21183951b5a0eec21889b282c303fc02281cb039e05846798643041216e45a0416181ca011422b84730846222c02b889510a21fcc29d881c81cb074407f89cd008a0d540b581cb039e0dcc2bd8b751aea27a44f980e503520d042e585a302c2060c163843d072227640328035052e29e20c1c1ef075d05862398493049e1222054c661020501160e781d1054a0114054817703a902a602282a506e20a7c1328355050a05ac0e581cf03a2115c054823d073603fc1b78cdd0c860c1410483bb030605842e888c51172146c4414161814e0f1c1e5887f02c2220211ec2a506e207be4a481d581fe1092054c04502d60e741528285039e074407f810106de291418a8642808b0a941b88355050a05ac07f8045131a02a416385be8153077c4c683a90926190c1bf8996808b05ac0e781cb008a0ebc1d5847108da25541d582a501fe0a14010857f0c860a941b78101053e046c0f78383047a12841de81d505f60ee2022c1d102d6) (ReplayFast.packedGroup 6 0x51e01a814689b700d42ef40cb806a032a067c035019d10ee01a843a88ef00d423b4439806a10e2042c03501090ef601a83bc877700d41dd406f806a01ba1d1c03507450e2601a8388896700d453d4309806a0c220c0c0350301126601a84b288a7117c44443b9806a364c1dc40b7831611e405280b705c5024e6378431012511160c2818710110bb640a884e84a30c9c1948a92807700ec2fa4203850a080a119c81710c608644344231872606f20f7c23103dd073e666829e806b094401a8417039e31cc6ee8261002208cc4d682dd0bb60ae60e9887503890a46018829911a909464e189b31232015c176829112be0ae44b4804b04a210c426d8d4119ee170c2e7892d06aa22145be81a3118217fc1b68639195222ca15cc969083e269c14c84dd05710bb64b4895f197a094620289c883bf102c65e41cf803a0a144b489191366257c4dd83ff1979015616982ec806b01540ef8035131a244419689250bb6248202ac1df006a01540e7892280ab077c4898055131a094407f849883bf01544c68959006a26cc4b482970096073c0ef8967059e008a0efc29704a226ea01ac0451366263402a80810466074c6a18453080625a401a80ff0932162c2228912806b100c0ef82971802162c3078957128a256c2d280670069077e48989151222245c09684a880ab24d402a81de89c30d044b244c78af2131a17fc0ad05fd07560c881d509ee021415144078532092a16bc6230bf906ee28b8407092207f42218d6f05ae17ac332867917ee118425a846b0856002c0dd4473868211ca266c37f04ad11ce2b1801f1ba510a62bb81f6882728e40968b2c85af175c2f48491128d036e11f80da805f0b5c531802f13c9076e23d81da87b32e240bb82c707b22a545478de117722ecc5fe80131c0e0c7c5d543d982ee0b1c5e083d9151e2e245dc8c6b1926140c14d8bab063a2eca1ecc177058e0c941958b8917722ecc5d5829b0a06096a176c5030c220044009856685c301dc05682c082ef05dc5cd82c916c22ee45648b9b058e34b402089b317820bb45d9852517d60a1414d82e1151e052c07b42e194162e2402680310332090429f85c30b060724584806b0b020b841998bed15e50bb65dc8d2d17820b1c176832b151d0bb60a58d571a2102f605e84910f09057e077806f02bd07fe6f282ec819b0514066833882ef05dc52641a180aa07fa084c2430211063e14d810e81d711cc22340d581d60352082c18f020904e6167813880eb068403a43ab881e104a1a2c40107550c0e0218bf484ff0d3c1a6842904fd0b8605d80bf18aa2eaa16bc0310076276a13bc2771592100c55a4277880a10445b0427386ea36a2109cd550c4105fe4e98345149905f65c78a1105222f1a0bbc2cd173505be0ba8b67090104260cf8d5080ab07344d6814b00aa26341098109064e03fc4d341098ab608cc2a9898703a214dc084405581fe05bc2a983d9134e05f42af8055069e0c1a02ac1770192275c027817d02fe00fc270827307d2015413b8c5882ef154c0b783d9134e156c0bb855f007e098412e835f07d20b5c16f8d7c84270b840e680ff06a626344af84110baa25a40bb8499197a248448a814b04250b8626682e11a5a12ec0e68302899b0a144b4898d12be104407f89a7063632f448f83ad1241078627981e111850e0e0278382857b16cc15e44c18322013c10f8e0d15d202640f844a5981e019c6634475950a0c945c64451806e351a223c0450843007464c422b8af208ac26584a505c5058e0b187e881fb020426640919836172c2d185c3181200dc2208067056a3224048837517b9001e0038d7e81ef03f407b85e487ab105c6394249881e31120d2c1a504910f162028291053b0134227429580ca2fdc2d0860d1a2a024410b8de885270a5450d89fb0526286214ac29d052a0a5c5eb429d96fe0a645bb427588861104581415b90ae24ba078c4bd02b6126c0784141808a014e029801d09c9014e0298141082e13820a0c14100a6105c11284490c220044112827502b214a40e9829d09790cde0a18db2853b12741d18bd308a105060298225152a02741d285d517a6031e1748d4303a5014e112853d196a0cdc63583e70086324c09b8141053a074c010805302f605fc2608bd3018e01d407f82a280a7089429e8cb5066e31ac1f28c93026e0a740e98d4507aa0c0415f817d0842014c15142bf8a7a19845f282be866f089414e8cb5184a0d840e9814307aa054429e8d450602138c22383550372108c1e28337045e0bc41e38ce910a9111e1128143196a108c1a88447060e152a223c47506a2111a271ccb5021e0a6c6d9429d844a32d461284e107ce309c64e853d02960f5428d851f06aa0dbc6128cb5084607242498ccf053a138a28fc2250a7a052c0108099012a05141bd451b85fa0c0414d8c9a81ab037406a44e588e632621b0c54d06c1138e441886b020e220468c887e84eb05dc13a44e1813a026430844d38aea1382261c40b098512de12d825d07ca178a259c0cd030112a601b8d35035908262548329041112a655b831f14c10ab612182ac88eb0a8c12d446f85aa0b8a154c2a918ed11b62b5845f18e902de49e86030b5618ac6b880b688d7110c0e1446590920672229c99d0e8a24c21fdc40f07f5113e0188cf888930e940ac442780962aa2049c5470125)) (q (ReplayFast.packedGroup 6 0x542de4133802a197208ac0150b75042e00a85488193005434b4051802a196a014c0f501f6068200ac10b132a00a4028898f002a04cc020829b180d00a648d8029026626a44b089b5052e03244a783231346126c2c582c7135e11cc4168999027a26f2064c02901fe26a2028c9a9005300a41948050805300a4028c9af002a04cc696898e805304544a78015019200a40a9813f13ad00a600a804f019200fc085806d005201444ca4153802a054c0b981a082a704cc24d84b318b104f620486090279045618d89a28217246c4da810b131e054c0ba86188217042c099841718e60052085c285002a010409984171236042c52f8bfd143a18544de82c702b6266200ac937002a04544de82cf12c226d40bb858a822b04540b389a2822b26bc08a89b482cf26bc0998b4d130200541d983b50182125418786310b9a26d41148960822b00542018133126e04544cc816702ef0a5c48d411585b2112c6b6801f1c0d005649b8015050a263c0bb89af1a160b4c08a89bc82ef04cc4c7841711e200560bb8937131e063c4d78015058e0b4c4cc82b10c42173416e81f0802b04cc20b894f17fa07446ee8013002a26a418f89a3093601544fb8965133209c40f68ddb081907b609983b707620ebc47d8531059a26f20c7c18f135207b44d741f183e226f20f6c13303a2185c169839b074a0a6c20683a1076e0ecc1da83b11202376448141d18266246c6f0896103a226d20c7c94f126e04cc1d983b1135e0c7c4d1805512e210344cc89bd17b20e9421182cd11f905de4c7891b136a26bc0998a95058e010c20b89d104c626f44cc82af0c4205d62e68d4112c1056e30e82ae80df027c07a80fb00dd042e1db83b5021504ce0998175138a26f449b89af02b6263c193832d1352253c01f814b01ee246c12382c712c226641578c0d0491056e4e28133126e26bc02082df04ba25844da815b02ee253a0adc3b7065626a414d891b02b626520bbc133126e26bc4e28177075a268a0bbc321063a0c944c789a9129e010416f814b01ed04ce4d789c502ea26f40f689a302ee26a44b08205131e0b3c196894f019204cc4cc8563068226540c7858a840b07b44d18055026626620bbc17703da268c02a8115822a26620f6c321131e04544cc89af03da0c744d441f1983625820f6c2d303d904561db811512c107b64da802b12362584142829b03a335041348994831f0a244da417583a224dc4e281d102ea26bc00e8c9912c237342e181cb02ee263c6048583064225cc4d489a3056e2664239899502a6246a0bbc327131d05d6163893712c237342e18c090562266416c89ae82a70edc1da804d051609aa09ec2c9055d04ce1db8115856623cc31041019a1a0c4a05dc177177d00260998009072e37940e68d8480130404099800906e20db4211837d024604540a9804502ea0c541898d5f0176007c1f98c3d058604f44458d7f071905d60ba8423097505d61be800906da0dc4099810102a6045461e89d90b6e32f4534416f9586162c5ad41539bba09740158013062a051e2508a0517560f145c1411593e604544e3825c822b27cc0158ad4820300241b8837d03220db408a847707ca096c2118497008a30f40a98397079a02140a383f1020204cc091813d13b229a410f8e0d039216dc3bc8cbd03da058405d8244827b2a4c1fb8cf2822b0644004837102a60f341b68423072e04540a3837d001e09740b783c3027604f402281d282df13dc13d8389022a141a0a9c00906e20db41be819102a6063c70b825d04b605d40898117001e0f9c161848082a704cc004836d084606440b781531b0a05d41dd84bb07c505be004819107ae153c1b6813308460df40b7808500a2045c1dd81f106022d9c25c83e283e300240b7805106da0644042811707760dc4099842304f6125c1f1416f80120dc41b6837d04fa0a041f7816f0322083c099c0ff001101e6007801906f5002600480791b661174076838309fe0e5c0c8827f084612ec00e828502460af417984a1026632f4227800714d504ce50789db0656281a03cc13300f107561718d971a6505ae0c8804f15d20dea03cc079157205aa0bec18b0b4d05ae0278079013202540f88db280f30cdc004801d03a606440b580f500f105ae00483d3026e0752099c14d07a502a60c8804f0706025404c808502660dea004cd65072e02a4077800902d502a60be80a906fa08146498503050d08160be80a903220e5c13f837d189a048412e825b1bba00ac1f2847704b22e441478a1282fb02a402b835b111d02a6054817d03220e5c13f842306fa33cc25d8bcb005608ea054c17d08460df40c8804f01ba037c0a5814d192603d405480ad19e612ec4458b7714b22d1c16585b9040a2e8a0bec37d02fa146e649812082fb06441cb827f06fa3134090825b00560f9423b817c8a07064402780f501ba037c09b84e3015a13de042827c84ff25b464d83ba82d70d44711816b1bc50026077804f032236cc05480dd01be04dc02880ad001209fc1f88c5c89e7099415144e58816321c0d4415f8fe621e444a8e03111900d601a815e83ab00d40ea40cd806a033207bc03501ed01e601a807883eb00d40fa40a9806a02a2080c03502010e1601a838481e700d407944e3806a1982061c03501850f6e01a83da867300d419c4075806a01d2004c0350011) (q (ReplayFast.packedGroup 6 0x4de0d98ae4826b2ad40fd853f006e172c2d8832516b61a542268b1a825b020422b821103a501a60348c7681eb2acc07a8b65065629e205dc0a3034605f405d85fa823b00c40d241198996134c6b08d5c82272bac02e40cf819e0ce429e4035832a0db401a411180520cda081c5410a8a122a075c0290605005e00b80eb097503f60cc819f155d03d61288ab281df2d8457281b513e9037e07f8dca81bb220c06f887f01ba221206fc8830a120dc402b84bb093e0d6c5db40dd8a12243c43e80a508f2243c43e836b19da0f4c63680ef015a0e4c2a6834f04ca0c1417a8cd301a501d603a82a2819706541b68cfa810b27bc59e82991671017e04282fb0505011e125804700bd031e60d8d41177d02ee61980fd03b102b61b685590a9a382a054c88b113e1fd442983670146063a04cc0291b6501e61b6878c80ef00244414075801a0a7a035c1ed176101160278078805f00a40c8810302d602640a14029809e037406f80f50052138c05681371a2201dc07f8009032200bc0e98075008a0e941cd857f01960d34151835f170a15ea022c029026e037c0c880dd01ea01dc688800901fe138c02780ad005e074c03a82a3192605a41bc88e902e900be687801680530114223804500ee03d407f80dd01be00240c8804f00d600a405482a3193a27840b4802f028214f41a8887511160d7c1708db880d72dcc5f1815703a6044c03582b9057d01ae08984bb038a0f9c1f98c6b00d60572022c0770322011466f809d018d01de0c8804f029a052409a8111023a02140f980770176011417440bb801203fc0a68149009e044409a8191023a02140f98077025a08440918a951396089408c8dfd1be202ec26e849f1212320c472412d85ca13d409082a511d2123a08ec225008a12ec07f82a3023633cc0178bc307fe2f0208dc11b170900be25d802e82332f0c5cf8acd0072294208bc885042a21ca01cc2cd0071036e0cd80da811315e40444091859a0242088c0fb03e9043e22f8543142903de1b782a481e708dc63f85d281c7061c0c587e481ab13640a9402f99e600ba061cda10185034e44088891096206a068c0f501f60602019c03310c2278c0168a26819b062c05f40cb87720c6205fc56f1bbe1e4205ec4190836056a023c047009204f2022c01d091a011204fc10501d220da04ac4c509d212b42b48051022102262ba856f121501ce50480e3177101ae0688d86801b01045fe800c805f283c5c68011853a2b32006c0ff002234841f38c2714be00340e6802f094e07240448a8d16762ee45de8b0703762c8a017c489001b004464e800d06e20ea2006c14f029600442d783e7184e0ff45f588a300822ff464e800f005e072402983a703fe12840cc81a90b86172c2e6800d100201ac1928bab08d22e545c18275095e090420e85c080d72a3c5448a71150a1074156400d9526283c5c68baf009a090c05f8325001a2e7c0358b0c8023004403985af07da0f9c1f28beb114601045fe800f012a027c1cb839d039205ec05e8381029e02840a5808106aa15fc065848305fe034c04482f1045e124c21485a881970bf418483db0686371205ec14f02f60e741cb814b01020d544a0855705fa0f6c00d85010112015c47082f1092605cc229409f8082004404a806d00e6052c2d783e707fa2ff464e8285001e0b0402a82ef005e12840d485c30b06027c05e8475064a09b457a40bd97562e0c4978a04813f2a3c4ed892f150902560088073029e2fac0a281c912aa0ce406580cd0b5e0fb406a80ed0721022659f8b2716162a445e180bd173901ce00885af07da2fac0208c9d1a72027c0398d57023a01b404a849906e2022204ac3cf01120dbc62a40118082004407b801118d60fb41f4800f193a272c04a80f318b20ccc5dd8a0917722e1c5638d8f06b103ce08b8d67047a155c08c81f2802307340108c9d0082003c07980111a72355c106838f0aaa128c6658c548023073408b801081e70734007807307ea00460c88154801f0a6c64c8011001e2eb414d802a80230a6c1a084b6801f04b414d802b04b60f9412e800f05020d045618de105363274015810f05de096c1f2825d001e0a041a08baf068e0d240088c93139a291c0fb8b951b3e0bdc2448385087603ca0fbc2b30c421734109853f153104b614d825b07ca09740078281068200ac6f08baf053600ac12d83e504ba003c1408341166e0a6c0158c9304b60f9412e800f05020d04544829b193a00ac12d83e504ba003c14083411586145c00883e707fa115c523812d007607ec66241f18a9e0c020f7c0a102f907b65d4831d177900f65108a79059e2a4201cc40b095100ce01c8033007a273a0e8cbbb0a2e2ef20a0c1411991062629085290611058e0e88841108e20d40c4884306ba058c4224189906a211c0e88841105e0d6c0e88841108e15d43f4818b047217fc3408845031220ec1b8863909e632a20c6c18d0125074642388350aea1fa40c582390c0619440e8884306c633d20e8c8450fd20744487883b06ca11ba0e8c7e9108a0b8c301862b032a0db4077883f1a66009c132883b0542388c181810283432a54021849d17f60e94704418f8ae607da037c03f00dd05de1a384da82eb048427c853482e70f1c3fe85f310a9005600a81ee82cf0054115415b802a33420a9c015181504fe00a8d04827b) (ReplayFast.packedGroup 6 0x105c1318a95058e01440d084f3050a0164557805b00be02d4024405f80ce110423184a50cca085c2f48c0900c236a456183751a11016e01689530b3e1654213805a80932abc033802d152a0b1c02f8d2f0b3a30240248da906ea0ddc6848ac280bf2abc28a850f152a0b1c10b805f0c4217b403080eb1585018606081e680bf12144ae806708820ffc6d482b306ea34cc68486291586042c20d8c2a809302cc4ae8067005a30246d482b306ea34cc684862d15860454024810880b3019c16383ff095205c410c809107820372028ca3515622cd460d84a90882019c2e1899302e230242b580b5025e36a2008c0110a1200fc00582a3009a13cc1ff828500b2260c27e8a3515622d040168c1b089e369428585111976172c2e28049016a106420d863d0b0e014409982eb0c9218e4623833f06d101661ff8517159a32f457a404d85be1a6c0a583e5075e052c1238c131a7201b4705803503e20a0a005c9d100162a541638043082e098c0d08d2d007e0ffc4f789ed13a6280c4f280370952024410b8393109a3424502403f93a22efc01f8b3d0a2e2f0201fca95058e010c20b8263034234b459e8b9b149a2c94564840b006e12a40488217072621346848baa80232ce428b8bb68007000c008403b8882107411f83ff0cae013411f8c090b0209bc0868da88023000400f8039007600fc28b8bc107fe0a6c5c689d100160a14008403f853627bc59e8b33078a2ac201dc29b13a22e2c5068bbf078a2b2a01cc001003e03fc1a9803913de2ac427e8ae1167a021401888d48073015c1a9804304ba09841fe803907d2005c1fc803b06c232bc1cc8d7906bd00ee01d836509622bd45668cbd141d00ee1b1836511ee33b426a4039858e005c5788bb7158a2ecc5da85171bee09e42e3860d08ce0f7c50383fb009610c4227401f800200e401d801f15ea03ac18e8aee807703ac01f803b063a2b0a01dc03b007e137414880eb063a281201fc03b003e2b3407a8a0e8077005c5df801f17822b24207804301ae071c0e68b09149a110c01b8c1b0b86172c2e385d70b46183468a81c103ae2ee40a68bfb164a124406d83d90cce11442728d1b17fe06142da8c20803f0d4c20b8355008600a402780e1003e031407d80d1054612ec15584bd01e214ac02f83a28073000401c80ff17662bc45628bb706a60a1405c8a068073000407f803901fa03ac00b8bb315e22c845628ba7176a100420f8491048600ec5038d4103be170c1428657005611041698b96807712ac0354039808604f2005ca0d099e27ba000c00b1602000416381c9007e30c401c8c2308aa01ec1bc82ef16c62ad451c8c1b0b86160c5b089f5125e2d4417c80d080730004163800b1602072401f8c31184613345ad8d4303f6071c55a8b2d04ee29e42098325007200ea000c00b1602071c596803f16c604d4000403996ca000e28484ba8003002c58081c9007e00041738d4316c62ad451c8c1b0b8e18341ee8c8907be10fc0fd8003038e048c2098a79007201642ea8b6480b300fc5b18ab500162c040e48a3919120f7c60d85c90cda2d841a280ff16b900e601f8b6316c212140fd8ab500162c040e48a39183617242fb85c30bd200cc0e38b2d04ee2c6c105884d03c6086c5ad81671a120eac5b24003807e2d8c55a800b1602072451c8c1b0b96168c019808d000a00fc5b18ab500162c040e48a391836172c2cc803300b227d2000c03f16c62ad40058b01039228e460d85c70c1a172c2d185c30c5e173c01981c7165a2d8401c8b5504ae0dd405d800100060234095812700c200140318b5f07ba32242668487090a0f7c21f8b5b061e064c04a40bb80162c040e481c700722d546a181fb01aa2d8401f8b63156a28e460d85c70c1a0f742438485165a17242fb85c30b9e086c05d80ee824700fc5b18ab500162c040e48a39183617242fb81c7043a2cb206ac00b1602071c01f8b63026a2cb204ac1b715c901860058b01038e2cb428481230b1100e601f8b63156a002c58081c91472306c2e18c09006611040338039056a139460b8b5e807f002c0e58b008017002c00b8b62801727d40058095147200a401f8ab500620354205806116ca175458d884d17ea2d6a030c00b012a28e40e68b2d00522ad401880d50886181c2e185c70bae18340e18c4300c20b1c6514095956a00c406a840b1255002e4fa80d5156a2d846a085c30bae345451c812d14f22d844c58ab50816110c4fa8d410b8e18342e285870b96166406a85c30bae070c0028407037e2b940eb841f001630fc04a85e11a2a17242fb81350076086c29784c705ae0b4209ac5090a2e12ec5b2409588c2025421940d5826a035451c8137007e04f60148bfa826f29e409b8b65026a07ec192869516b504de09a81fb093a07aa09ac0d514722c6c0fe812d839a2cb206ac0d50102115c0dc81d316ca176c5af40f5853202e206ac1fb01ea29e406a8cdb1635035607a8a79156a00dc0fd844303ca08042488c41165a2d7c0a68ab5081606a42e4866d131603fc1138b5d0a120d1426184b508f615c406a40f5956a102c221803700ca04d464781b9025a2cb429f8b5f0b86035c25581fb027a1a5458d8137047e090425880f516a22d5464482c708e504f655a853f0b9219b4040840b08ae04f464484b5186212442ee8b1a827b048c0fd8509044d)))) (q (q (ReplayFast.packedGroup 6 0x1104022808105d234a41cc841d07fe220402b8c11109e1314278801480ab003440d80531106221401184790fe20614052857719c20994001887b011601d4002402980461fc4442800d1036014c4418069054e06142bb83c90c9211e40528ce100aa21fc1ab88810052003440d805311061fc444281850aee0f24326863900aa21fc073886280ab1424001836f093e12ec5db40538006010444484bb093e0dc45db4041995e15f4001802305de01041ca8c5e808b15dc3c04029860a0cd4655813f10d5008e43e800300ae008c0148363110500a6487835b10fd008e3f8800d103606140018057110a008c014888306e22eca014c9751aee151c1c54023808a179c2f788850ae210bc21580530c8e0a14006881b110622143f8818511b207a46bb864d0c6a1c8c393884f0052028c0ed81d9061a021c041804b086e017401180d90b260cc4156832e80a70a14487837110fe281c43181f9023a2b12022c7f1001a206c0c288850ae219543428d77110631b448783710afa21fc00b8bb5134a22242648ba508fe142c24280c88007015c43c8045110a10c4001887b195e222425d849f1781000e163800d00050116442805911050036004800c8007206c43c887b00061fc2020c87b0fe22214440887d05521894337804108da2222020c7f11102221443d887d055218943248c5b110618b42d684230062206a014c05311050036020802903220034022838280830034441810702220894444856d1902192c33d804104221464277821f10d501060888225093e2222006c883001a21e408387f106aa0dbc02b887f0ae613241e5864d0c92193c340863f17e203e46c48ba5111212ac02a80811b1a010202ac0290322065c6d7822314dd014e3f88d3b109d01461ae84c9067a05942144003849e000a027c7e514fa1fba024c16d018500c60c280308023085c0084041802e033a01bc02900dd00be00b8c2c804305dc184401f802e2eb2006c021050a003401480991bc603b400f8040804300340048029189a378c2128211050a0d7c01b400d850a00bc1aa8009002e00dc1088049001a008429283d50a79008626883a509250036163800d0041012600480370422015c00b802908920bc42498053086237ca017c02f0092013c04e8029005e056410883550012015c26b8a00809f003c039404986aa12ec142816100ae12c4024402f80120d54017804f006f015c178822f006e0b541718106809f0a1400481910052013c028402f850a053c292802f00a22dd2017c029014e015409d83bd005d010609080410235013e1088a6f0b72015c5be804f022e0166083809280ab02840a880810d061e044068807101e20142188367011d01461088009032200a403b85d114de022404087fd03de064401484c106210106020825e809f238c0c688108007022c0018c9d0001013600b81d2807f03a4082803f013d012644c88c9100611bc444404798623534611404390ea309a01fc18b0fd500e61a38120806b00e401a8cff010203dc00080570152093c116403980a6108c02b8029039a0204017845d06aa02a42bd8021849e000200fc04f012d007625884c906b61c7a009c3930575001e51b8321065a2a22002c9d3000609346bd8a2b082232f45164003800628840028a5100920cac524400594562934003801d149e28e40018a2117c2012452481ab0b86172c18f8c090b32301c6ee8a471496274c00982c705a60a6412589f714860014139401d9472342c5254007850a001c51c8417000628840248a49063e291c525849b0a6612fa003ca2b149a10140018a2117c201245248933146a069c2e5859913a600fc0038129024a011a001c049149228e400f80390006010c00e8021149e013420b8a95058e28ac20581a70b8e18342338de9088228bc521826300fa12ec06f80f1060d01365288a390092292418e80eb148d012607f8a2b144201344e98a4d0092012c516404d945629445268051009a03fc5104051850a00e4510853f0b8628e42078325148e066452580551a16290c5278241088205fc1a08a2d062e107c65b8a32809b294451c8325148e292c0268a4f05ba1082026ca3917c206ac2e184050332292c02a8a4304821104516841f044212bc32b404994722f840d585c70c1a172c2cc805d082e35a45198017149e10145f0828502fe301c12d8013058e1384523849514960b4c5218c0f085a0cea01fc9d3149a06ac3448406806f015c500809305aa03cc441403181161d1a008c4ef02f1002e2588c528007000c2848039003e007425d81d11675000e01c801f0002000c00589d1176a010c0088b9d04c6015420b8bad063a2f0a008c9d115962ed459f803f0a1200445858031149e01341514031880a27440d680310b862f0c2eb81a115f22c9a008c03f13a22b2c2028bb5167e14240088a4f006e00c45e18a9503420b1c59384a9042e21342068bac806310140d685c50b0e00dc4dc82850a26143426e8cbb017a0baa008c2df00e2304a005c001003e00e4001803f0a12010c00582a3009a004420b81a104c601245218a2b146600c40758a47092a0cec20f8a2c809300fc1ff800b0022010c20b826313a2068407e828500922afc58e80c70b8617142c380eb172a090c24a8051061610d2028c41f15d90126005802d01ae00fc1ff85090546013400884ab0086) (ReplayFast.packedGroup 5 0x1e342be8cad072a31b4009807900023774015800f0202051a000c57d18da108c00b801f00f232b40098395000200840028c30800300046ab8315000e010c00d4021984630c41e78021008e0eec1f98604804310f409c8000803f108c0b1857d10f6111403c8c6d1116007c2ff88a100ae11f444e401f9aba370447f401b8002369c19184148033217446e8813112a0b8c2fd8c330c0616ac14688f7001220f423d8ce90b1a23e446684d5036206bc00c842f003601fc475401b91ba0a3447b8009107a1e8c40987a1112a0b1c2fd85f10c0616ac2c88c8b0022327a00cc8f911ba204c14688f7001220f40c28cf302310016002887505560b4c1cc82c700520084016818900320a041a58347003e000429a831b02dd00662948521000a0e6443a8029004200641d282d30046006c34780af1c0e0dcc1af820680330b1400c8438805b0bdc4c28d628043001416982a50052148429483eb07460082014c00505a60b6c1638531006627844f9800104a6183c2cd85cd022606a44f24005804614a42998029005e0014696802d13e60a7c44a881d0fe6222c4498a9b10a100b62948533005200bc0028d2d1a72091c155837f00460fac0c4802d054a00d4140402d805e09941aa834700ae00fc040809b000607244aa8da308e21164028804e803f00e410140058a6214cc014837f070e00dc62b849d097a105c01680050002007c4f985d50272222a00fc029070e14cc01b8c57093a12f420b85310a5214841bf83eb000212742ea80210242007c103858b041100b601483870a6600dc62b85310a52148401688750582127425e841703060a9401081ce806f14c429982b9005b01f40e9402990ea00a200fc001000a00f41678323003d00a612b85330a62309c0e94023873e0e54021839f072a14cc12b804c802b231422f88c08027004c07f851a802703fc3c684bb192600dc00980170c35004e0098dfd0026222c07f8c9309760a4a009c0ff0f190036487800c8023110c032802d00ba10dc2c985970bae195c14a81e108d5003608f81950012032c02484b28007015c01187f1110a01141328d330c4e19040148883002a000c006804106b621fc00880d318da0c142a680e48023003440d80230fe2221402282651a66189c33d802911060104444801110d600540ca835b10fe141408f84b300461fc4442804504ca34cc312866f0052220c177884f01620774009887a808b00a4441801500ae0d6c056887e805300541b18056802b003440d80531106221401187f1030a389402a82c70052222401187f1110a003440d8053110601a415381850aee0f243288479014a338400b87230e4e)) (q (ReplayFast.packedGroup 4 0x17fc31c8333000a001c000837106b613cc12a4015801a062c455810f1135002605b800c800b015c00680150316001c0008005002e0064394888d08f20294004881d09aa325c098894304ce057c3018087010616ac2fc862b0d32324417a8d4b0076164a00cc017000a00540038009001a009c43283d11041005e002800d002a001c0008019004e22b2002c00d002a062c0038001000a00642188009002e001c0008005002a003400c84310316119442c4005802a15e4006801b10b617fc30086810ce200142188dbd0a8e127c1b284de800b006c00a800d000e0004004881d0262222c46580051121006e00680150316001c0008219003620742dc83bf07c202ac428401b801a00540c58007000210c40048017804a0bb200ac895000e000446480091052015c1e88866801b000c02b80070002200c00987e50c26038c24f87ed003a139c11a87f909da13bc1b287fb0fde00343f940138012001a008c355001f13cc0ea4007800e1a0c001400790aa003c3fe88c100060b8c30086710bf617c461986030b56001c14287390e7a11ec2c88ce9033a163464581b907fe107c0258081009a00443fe801501160894413400f8ffa230400182e30c0219c42bc8d0710a9001e44988c10ffa015c00182e30c0219c427d8854800b33cc0664001995e) (q (ReplayFast.packedGroup 3 0x325c45580bf0c0622ec2d5803104622282004c017000a00340038001001222dc1b8890f001e22b2004c0170026001400680070002002400581630962208c0de890f07262084412847909da03340b3823280170024002800d000e086464b86030bfa1804315867b0ce2004444e872d0e6205e4005851d121e30bc00a854509d213ac081845b0106029430f4011992e17f433d8219000e00141b881bd0726002c0068007000212ec00288af093e243c5db8011114d00260098005001a001c09880091046243c41040178026001c0008017119220a41ad823510cd005e00682e30bfe1a0400b84c906b6362200bc00d05c6) (ReplayFast.packedGroup 0 0xc02b8013000a00340c580070002005c00488c9116620a4487849f0432))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18982 : (runProg 6 (evenMask 217) (s18982,get4 s18982 0) p18982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h46 h76 h84 h86 h88 h92 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4824 u26 26) u72 72) u90 90) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1465,(R Z6851 u68 68),Z1465,Z1465⟩,(R u49 Z2543 49),Z3617⟩,⟨⟨Z247,(R (R (R Z5537 u26 26) u90 90) u96 96),Z247,Z247⟩,⟨Z1815,(R Z7134 u116 116),Z1815,Z1815⟩,(R u127 Z2849 127),Z3860⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z5828,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z2027 u104 104),(R (R Z7446 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3162 127),Z4188⟩,⟨⟨(R u79 Z757 79),(R (R Z6423 u40 40) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2327,Z7768,Z2327,Z2327⟩,Z3317,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5107 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1535 86),(R (R Z6894 u40 40) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2608 49),Z3670⟩,⟨⟨Z300,(R (R (R Z5556 u26 26) u90 90) u120 120),Z300,Z300⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z7167 u46 46) u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u113 Z2953 113),(R Z3895 u72 72)⟩,⟨⟨Z669,(R (R Z6014 u46 46) u68 68),Z669,Z669⟩,⟨(R u42 Z2144 42),(R (R Z7613 u40 40) u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3209,(R (R Z4376 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6630 u40 40) u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2389,(R Z7804 u46 46),Z2389,Z2389⟩,Z3375,Z4585⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5159,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7002 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2706 49),Z3735⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1920,(R (R Z7268 u46 46) u82 82),Z1920,Z1920⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z710,Z6098,Z710,Z710⟩,⟨Z2217,(R (R Z7717 u40 40) u104 104),Z2217,Z2217⟩,(R u63 Z3232 63),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨(R Z1046 u22 22),(R (R Z6649 u40 40) u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2454,(R (R (R Z7831 u40 40) u104 104) u116 116),Z2454,Z2454⟩,Z3467,Z4676⟩⟩,⟨⟨⟨Z194,(R (R (R Z5509 u26 26) u90 90) u91 91),Z194,Z194⟩,⟨(R Z1762 u106 106),(R Z7043 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2775 u22 22),Z3793⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5749 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1969,(R (R (R Z7346 u40 40) u83 83) u104 104),Z1969,Z1969⟩,(R Z3093 u28 28),Z4144⟩,⟨⟨(R u15 Z731 15),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u42 Z2253 42),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u127 Z3260 127),Z4476⟩,⟨⟨Z1254,(R Z6747 u68 68),Z1254,Z1254⟩,(R u49 Z2522 49),Z3536,(R Z4728 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4850 u72 72) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1495,(R (R (R (R Z6865 u40 40) u46 46) u68 68) u104 104),Z1495,Z1495⟩,(R u49 Z2547 49),Z3632⟩,⟨⟨Z260,(R (R (R Z5541 u26 26) u90 90) u96 96),Z260,Z260⟩,⟨Z1821,(R (R Z7152 u40 40) u104 104),Z1821,Z1821⟩,(R (R Z2883 u24 24) u40 40),Z3868⟩,⟨⟨(R u15 Z622 15),(R Z5871 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u42 Z2087 42),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u42 Z2087 42),(R u42 Z2087 42)⟩,Z3177,(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R u15 Z762 15),Z6540,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2342,(R (R (R Z7779 u40 40) u104 104) u116 116),Z2342,Z2342⟩,Z3325,(R Z4540 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1553,(R Z6909 u82 82),Z1553,Z1553⟩,(R u113 Z2634 113),Z3684⟩,⟨⟨(R u15 Z317 15),(R (R Z5562 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1873,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z1873,Z1873⟩,Z2961,Z3938⟩,⟨⟨Z683,Z6032,Z683,Z683⟩,⟨(R u42 Z2151 42),(R Z7623 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3215,(R (R Z4381 u26 26) u90 90)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z6635 u40 40) u104 104),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2396 u106 106),(R (R (R Z7819 u40 40) u46 46) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3395,Z4604⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5189,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7017 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2731 113),Z3758⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1930,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z1930,Z1930⟩,(R u63 Z3024 63),(R Z4028 u72 72)⟩,⟨⟨Z714,Z6130,Z714,Z714⟩,⟨Z2224,(R (R Z7727 u46 46) u116 116),Z2224,Z2224⟩,(R u63 Z3247 63),(R (R Z4418 u26 26) u90 90)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6706 u116 116),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2478 u40 40) u46 46),Z7835,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3493,Z4692⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5520 u26 26) u90 90) u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1786,(R Z7058 u83 83),Z1786,Z1786⟩,(R Z2779 u22 22),Z3816⟩,⟨⟨(R u15 Z531 15),(R Z5759 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1974 u104 104),(R Z7361 u83 83),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z3125 63),Z4154⟩,⟨⟨(R u79 Z742 79),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2267 u12 12),(R Z7755 u46 46),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u63 Z3265 63),Z4496⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z6786 u40 40) u68 68) u104 104),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u113 Z2527 113),Z3553,(R Z4759 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4858 u72 72) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1500,(R Z6869 u68 68),Z1500,Z1500⟩,(R u49 Z2551 49),Z3642⟩,⟨⟨(R Z272 u22 22),(R (R Z5546 u26 26) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1828,(R (R Z7156 u40 40) u104 104),Z1828,Z1828⟩,(R u49 Z2921 49),Z3879⟩,⟨⟨(R u79 Z645 79),(R Z5958 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2128,(R Z7485 u46 46),Z2128,Z2128⟩,Z3188,(R Z4352 u87 87)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z6544 u40 40) u104 104),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2347,(R Z7784 u116 116),Z2347,Z2347⟩,Z3341,(R (R Z4548 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6960,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2664,Z3706⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5573 u26 26) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1893,(R (R (R Z7241 u40 40) u82 82) u104 104),Z1893,Z1893⟩,(R u42 Z2977 42),(R Z3978 u72 72)⟩,⟨⟨(R Z695 u46 46),Z6070,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R u42 Z2162 42) u46 46),Z7696,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,Z3220,(R (R Z4387 u26 26) u90 90)⟩,⟨⟨Z935,(R (R (R Z6640 u40 40) u46 46) u104 104),Z935,Z935⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7823 u40 40) u46 46) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3418,(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5421 u26 26) u87 87) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u42 Z1729 42),(R (R Z7021 u40 40) u104 104),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u113 Z2739 113),Z3762⟩,⟨⟨(R u65 Z450 65),(R (R Z5661 u96 96) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z7283 u46 46) u82 82),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u63 Z3037 63),(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z718,(R (R Z6144 u40 40) u104 104),Z718,Z718⟩,⟨Z2240,(R (R Z7734 u40 40) u104 104),Z2240,Z2240⟩,(R u127 Z3251 127),(R Z4440 u91 91)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6721 u68 68),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2501 u104 104),(R Z7841 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3500,Z4708⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5528 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1796,(R (R Z7075 u40 40) u104 104),Z1796,Z1796⟩,(R u86 Z2798 86),Z3829⟩,⟨⟨(R u79 Z551 79),Z5778,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1989,(R (R (R Z7378 u40 40) u83 83) u104 104),Z1989,Z1989⟩,(R u63 Z3136 63),Z4168⟩,⟨⟨(R u79 Z746 79),Z6318,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u76 Z2286 76),(R Z7759 u46 46),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u63 Z3269 63),(R Z4504 u120 120)⟩,⟨⟨Z1355,(R (R Z6835 u46 46) u68 68),Z1355,Z1355⟩,(R u113 Z2531 113),Z3589,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5103 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1516,(R Z6877 u68 68),Z1516,Z1516⟩,(R u49 Z2595 49),Z3651⟩,⟨⟨(R u86 Z290 86),(R (R Z5550 u26 26) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1838,(R Z7160 u116 116),Z1838,Z1838⟩,(R u113 Z2943 113),Z3883⟩,⟨⟨(R u79 Z656 79),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2134 u106 106),Z7586,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3200 u46 46),(R Z4368 u87 87)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6603 u40 40) u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2382,(R (R (R Z7799 u40 40) u46 46) u104 104),Z2382,Z2382⟩,Z3357,Z4568⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5146 u96 96) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6994 u40 40) u104 104),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R Z2672 u20 20),Z3719⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5577 u26 26) u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1899,(R (R Z7254 u82 82) u116 116),Z1899,Z1899⟩,(R (R Z3013 u90 90) u124 124),(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨Z705,(R (R Z6076 u40 40) u104 104),Z705,Z705⟩,⟨Z2211,(R (R Z7713 u40 40) u104 104),Z2211,Z2211⟩,Z3226,(R (R Z4405 u26 26) u90 90)⟩,⟨⟨Z1023,(R (R Z6645 u40 40) u104 104),Z1023,Z1023⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z7827 u40 40) u46 46) u104 104) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3458,Z4636⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5430 u26 26) u87 87) u90 90),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1757,Z7030,Z1757,Z1757⟩,Z2755,Z3767⟩,⟨⟨(R u42 Z466 42),(R Z5707 u124 124),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1958,(R Z7296 u83 83),Z1958,Z1958⟩,Z3074,(R Z4132 u87 87)⟩,⟨⟨Z722,(R Z6194 u82 82),Z722,Z722⟩,⟨(R u42 Z2244 42),(R Z7744 u46 46),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u127 Z3255 127),(R (R Z4460 u91 91) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R Z6738 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2505 u104 104),Z7848,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3519,Z4718⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5532 u26 26) u90 90) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1809,(R (R Z7130 u40 40) u104 104),Z1809,Z1809⟩,(R u63 Z2814 63),Z3842⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z5788 u124 124),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z2016,(R (R Z7396 u83 83) u116 116),Z2016,Z2016⟩,(R u127 Z3151 127),(R Z4178 u120 120)⟩,⟨⟨(R u79 Z750 79),Z6342,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2318 u46 46),(R Z7764 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3273 63),(R Z4520 u96 96)⟩,⟨⟨(R Z1366 u28 28),(R Z6843 u68 68),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2538 113),Z3613,(R (R (R Z4820 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1470,(R (R (R Z6856 u40 40) u68 68) u104 104),Z1470,Z1470⟩,(R u49 Z2544 49),Z3618⟩,⟨⟨Z249,(R (R (R Z5538 u26 26) u90 90) u96 96),Z249,Z249⟩,⟨Z1817,Z7136,Z1817,Z1817⟩,(R (R Z2855 u87 87) u120 120),Z3861⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z5853,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z2028 u104 104),Z7462,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3164 127),(R (R (R Z4314 u26 26) u87 87) u90 90)⟩,⟨⟨Z758,(R (R Z6505 u40 40) u104 104),Z758,Z758⟩,⟨Z2328,(R (R Z7776 u40 40) u104 104),Z2328,Z2328⟩,Z3318,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5109 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1536,Z6895,Z1536,Z1536⟩,(R u49 Z2609 49),Z3672⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5557 u26 26) u90 90) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z7169 u46 46),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R u113 Z2955 113),Z3902⟩,⟨⟨Z671,(R Z6022 u68 68),Z671,Z671⟩,⟨(R u42 Z2145 42),(R (R (R Z7614 u40 40) u46 46) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3211,(R (R (R Z4377 u26 26) u90 90) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6631 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2390,Z7811,Z2390,Z2390⟩,Z3378,Z4587⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5161,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7009 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2707 49),Z3738⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5582 u26 26) u90 90) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1922,(R (R (R Z7272 u40 40) u82 82) u104 104),Z1922,Z1922⟩,Z3018,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z711,Z6100,Z711,Z711⟩,⟨Z2218,Z7722,Z2218,Z2218⟩,(R u63 Z3237 63),(R (R (R Z4412 u26 26) u90 90) u120 120)⟩,⟨⟨(R Z1048 u22 22),(R (R Z6650 u40 40) u104 104),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R Z7832 u40 40) u104 104),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,Z3488,Z4680⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5510 u26 26) u90 90) u91 91) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2776 u22 22),Z3794⟩,⟨⟨Z512,(R (R Z5751 u96 96) u120 120),Z512,Z512⟩,⟨(R Z1971 u104 104),(R Z7351 u83 83),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3094 u28 28),(R Z4146 u96 96)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u42 Z2254 42),(R (R Z7752 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u127 Z3261 127),Z4480⟩,⟨⟨(R Z1257 u26 26),(R (R Z6754 u68 68) u82 82),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u49 Z2524 49),Z3540,(R Z4732 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4855 u72 72) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1496,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z1496,Z1496⟩,(R u49 Z2548 49),Z3633⟩,⟨⟨Z262,(R (R Z5542 u26 26) u90 90),Z262,Z262⟩,⟨Z1822,(R (R Z7153 u40 40) u104 104),Z1822,Z1822⟩,(R (R Z2884 u24 24) u40 40),Z3873⟩,⟨⟨(R u15 Z630 15),(R (R Z5872 u120 120) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u42 Z2089 42),(R (R Z7472 u40 40) u104 104),(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3182,(R Z4336 u87 87)⟩,⟨⟨(R u15 Z766 15),(R (R Z6541 u40 40) u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2343,(R (R Z7780 u40 40) u104 104),Z2343,Z2343⟩,Z3326,(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5113 u26 26) u90 90) u124 124),Z35,Z35⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2652,Z3686⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1885,(R Z7191 u82 82),Z1885,Z1885⟩,Z2965,Z3939⟩,⟨⟨Z685,Z6042,Z685,Z685⟩,⟨(R u42 Z2152 42),(R Z7629 u46 46),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3216,(R (R Z4384 u26 26) u90 90)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z6636 u40 40) u104 104),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),(R (R (R Z7820 u40 40) u104 104) u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3397,Z4606⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5192 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7018 u40 40) u46 46) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2732 113),Z3759⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1931,(R (R (R Z7276 u40 40) u82 82) u104 104),Z1931,Z1931⟩,(R u63 Z3025 63),(R Z4032 u72 72)⟩,⟨⟨Z715,Z6138,Z715,Z715⟩,⟨Z2229,(R Z7729 u46 46),Z2229,Z2229⟩,(R u127 Z3248 127),(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6710,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2479 u40 40),Z7836,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3495,Z4696⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1787,(R (R (R Z7061 u40 40) u83 83) u104 104),Z1787,Z1787⟩,(R u86 Z2788 86),Z3817⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5760,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1975,(R (R (R Z7363 u40 40) u83 83) u104 104),Z1975,Z1975⟩,(R u63 Z3126 63),Z4156⟩,⟨⟨(R u79 Z743 79),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2273,(R Z7756 u116 116),Z2273,Z2273⟩,(R u63 Z3266 63),Z4498⟩,⟨⟨(R (R Z1283 u90 90) u91 91),(R Z6807 u68 68),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,(R u113 Z2528 113),Z3557,(R Z4764 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4867 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1503,(R (R Z6871 u68 68) u116 116),Z1503,Z1503⟩,(R u113 Z2572 113),Z3644⟩,⟨⟨(R Z273 u22 22),(R (R Z5547 u26 26) u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1832,(R (R Z7157 u40 40) u104 104),Z1832,Z1832⟩,(R u49 Z2927 49),Z3880⟩,⟨⟨(R u79 Z646 79),(R (R Z5962 u68 68) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2130 u106 106),(R Z7487 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3190,(R Z4356 u87 87)⟩,⟨⟨(R u79 Z788 79),(R Z6558 u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2376,(R Z7788 u116 116),Z2376,Z2376⟩,Z3351,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5136 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6964 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2669 u20 20),Z3708⟩,⟨⟨Z354,(R (R (R Z5574 u26 26) u90 90) u120 120),Z354,Z354⟩,⟨Z1894,(R Z7249 u82 82),Z1894,Z1894⟩,(R u42 Z2979 42),(R Z3980 u72 72)⟩,⟨⟨Z702,(R (R Z6073 u40 40) u104 104),Z702,Z702⟩,⟨Z2189,(R (R Z7698 u40 40) u104 104),Z2189,Z2189⟩,Z3222,(R (R Z4388 u26 26) u90 90)⟩,⟨⟨Z937,(R (R (R Z6642 u40 40) u104 104) u116 116),Z937,Z937⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452,Z4620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5422 u26 26) u87 87) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1735,(R Z7023 u46 46),Z1735,Z1735⟩,(R u113 Z2743 113),Z3763⟩,⟨⟨(R u65 Z452 65),Z5671,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1955,(R (R Z7290 u82 82) u116 116),Z1955,Z1955⟩,(R u127 Z3056 127),(R (R Z4044 u72 72) u124 124)⟩,⟨⟨Z719,Z6162,Z719,Z719⟩,⟨Z2241,Z7736,Z2241,Z2241⟩,(R u127 Z3252 127),(R Z4448 u91 91)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2502 u104 104),Z7842,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3501,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1798,(R (R Z7121 u40 40) u104 104),Z1798,Z1798⟩,(R u86 Z2799 86),Z3830⟩,⟨⟨(R u79 Z556 79),Z5779,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2001 u40 40),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3137 63),Z4172⟩,⟨⟨(R u79 Z747 79),(R (R Z6323 u40 40) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7760 u116 116),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u63 Z3270 63),Z4512⟩,⟨⟨Z1356,(R Z6839 u68 68),Z1356,Z1356⟩,(R u113 Z2534 113),Z3595,(R (R (R Z4816 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z6882 u68 68) u116 116),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u49 Z2596 49),Z3661⟩,⟨⟨Z291,(R (R Z5551 u26 26) u90 90),Z291,Z291⟩,⟨Z1846,Z7162,Z1846,Z1846⟩,(R u113 Z2946 113),Z3884⟩,⟨⟨(R u79 Z657 79),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u42 Z2138 42),(R (R Z7590 u40 40) u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z3201 u46 46),(R (R (R Z4370 u26 26) u90 90) u91 91)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6604 u40 40) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2383,(R (R (R Z7800 u40 40) u104 104) u116 116),Z2383,Z2383⟩,Z3359,Z4572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5148,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1659,Z6995,Z1659,Z1659⟩,(R Z2673 u20 20),Z3722⟩,⟨⟨Z406,(R (R (R Z5578 u26 26) u90 90) u120 120),Z406,Z406⟩,⟨Z1906,(R Z7255 u82 82),Z1906,Z1906⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z4000 u72 72) u91 91)⟩,⟨⟨Z706,Z6080,Z706,Z706⟩,⟨Z2212,(R (R (R Z7714 u40 40) u46 46) u104 104),Z2212,Z2212⟩,Z3227,(R (R Z4406 u26 26) u90 90)⟩,⟨⟨Z1037,(R (R Z6646 u40 40) u104 104),Z1037,Z1037⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7828 u40 40) u46 46) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3460,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5453 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1759 u106 106),(R (R Z7031 u46 46) u116 116),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2764,Z3769⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5708 u96 96),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1959,(R Z7321 u83 83),Z1959,Z1959⟩,Z3082,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨Z723,(R Z6202 u82 82),Z723,Z723⟩,⟨(R u42 Z2245 42),(R (R Z7748 u40 40) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3256 127),(R Z4468 u91 91)⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z6741 u40 40) u68 68) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2509 49),(R Z7851 u46 46),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3521,Z4720⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5533 u26 26) u90 90) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1812,Z7131,Z1812,Z1812⟩,(R u63 Z2815 63),Z3847⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z5792,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z2022,Z7412,Z2022,Z2022⟩,(R u127 Z3152 127),(R Z4180 u120 120)⟩,⟨⟨(R u79 Z751 79),Z6346,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2319 u46 46),(R Z7765 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3274 63),(R Z4522 u96 96)⟩,⟨⟨Z1447,(R Z6847 u68 68),Z1447,Z1447⟩,(R u113 Z2540 113),Z3614,(R (R (R Z4821 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4827 u72 72) u91 91) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1471,(R (R (R Z6863 u40 40) u68 68) u104 104),Z1471,Z1471⟩,(R u49 Z2545 49),Z3619⟩,⟨⟨Z251,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z251,Z251⟩,⟨Z1818,(R (R Z7138 u40 40) u104 104),Z1818,Z1818⟩,Z2860,Z3864⟩,⟨⟨Z618,(R Z5861 u120 120),Z618,Z618⟩,⟨Z2083,(R (R Z7469 u40 40) u104 104),Z2083,Z2083⟩,(R u127 Z3166 127),(R (R Z4320 u87 87) u91 91)⟩,⟨⟨(R u15 Z760 15),(R (R Z6506 u40 40) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2329,(R (R Z7777 u40 40) u104 104),Z2329,Z2329⟩,Z3319,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5110 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1546 86),Z6900,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2610 49),Z3680⟩,⟨⟨(R u15 Z309 15),(R (R Z5558 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z7171 u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R u113 Z2956 113),(R Z3930 u96 96)⟩,⟨⟨Z677,(R Z6026 u68 68),Z677,Z677⟩,⟨(R u42 Z2146 42),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3213,(R (R (R Z4378 u26 26) u90 90) u96 96)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z6633 u40 40) u104 104),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2394,(R Z7813 u46 46),Z2394,Z2394⟩,Z3380,Z4588⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5162 u120 120),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7012 u46 46),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2719 49),Z3739⟩,⟨⟨(R u65 Z437 65),(R (R Z5583 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1923,(R (R (R Z7273 u40 40) u82 82) u104 104),Z1923,Z1923⟩,(R u63 Z3019 63),(R Z4012 u72 72)⟩,⟨⟨Z712,(R Z6102 u82 82),Z712,Z712⟩,⟨Z2219,(R Z7723 u46 46),Z2219,Z2219⟩,(R u63 Z3238 63),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨(R Z1075 u87 87),(R (R Z6651 u40 40) u104 104),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z7833 u46 46),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,Z3489,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5513 u26 26) u90 90) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1765,(R Z7047 u82 82),Z1765,Z1765⟩,(R Z2777 u22 22),Z3810⟩,⟨⟨(R u15 Z524 15),(R (R Z5752 u96 96) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1972 u104 104),(R (R (R Z7355 u40 40) u83 83) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3096 u28 28),(R Z4148 u96 96)⟩,⟨⟨(R u15 Z735 15),(R (R Z6222 u82 82) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u42 Z2256 42),(R (R Z7753 u40 40) u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u127 Z3263 127),Z4484⟩,⟨⟨(R Z1259 u26 26),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2525 113),Z3542,(R (R (R Z4754 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1497,(R (R (R Z6867 u40 40) u68 68) u104 104),Z1497,Z1497⟩,(R u49 Z2549 49),Z3639⟩,⟨⟨(R Z270 u22 22),(R (R Z5543 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1826,(R (R (R Z7154 u40 40) u46 46) u104 104),Z1826,Z1826⟩,(R u49 Z2914 49),Z3874⟩,⟨⟨(R u15 Z631 15),Z5883,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2099,(R (R Z7473 u40 40) u104 104),Z2099,Z2099⟩,Z3184,(R Z4340 u87 87)⟩,⟨⟨(R u15 Z767 15),(R (R Z6542 u40 40) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2344,(R (R Z7781 u40 40) u104 104),Z2344,Z2344⟩,Z3328,(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5114 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2653,Z3688⟩,⟨⟨(R u79 Z341 79),(R (R Z5565 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1886,(R Z7216 u82 82),Z1886,Z1886⟩,Z2966,Z3950⟩,⟨⟨Z688,Z6050,Z688,Z688⟩,⟨(R u42 Z2156 42),(R (R Z7690 u40 40) u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3217,(R (R Z4385 u26 26) u90 90)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z6638 u40 40) u46 46) u104 104),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2399 u106 106),(R (R Z7821 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3399,Z4608⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1712,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1712,Z1712⟩,(R u113 Z2733 113),Z3760⟩,⟨⟨(R u65 Z447 65),(R Z5616 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1934,(R (R (R Z7277 u40 40) u82 82) u104 104),Z1934,Z1934⟩,(R u63 Z3030 63),(R Z4034 u72 72)⟩,⟨⟨Z716,(R (R Z6142 u40 40) u104 104),Z716,Z716⟩,⟨Z2237,(R Z7731 u116 116),Z2237,Z2237⟩,(R u127 Z3249 127),(R (R Z4428 u91 91) u96 96)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z6713 u68 68),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2492,(R Z7838 u46 46),Z2492,Z2492⟩,Z3496,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5522 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1788,(R Z7062 u83 83),Z1788,Z1788⟩,(R u86 Z2789 86),Z3823⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5775,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1976 u104 104),(R (R (R Z7370 u40 40) u83 83) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z3127 63),Z4158⟩,⟨⟨(R u79 Z744 79),Z6310,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u76 Z2275 76),Z7757,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u63 Z3267 63),Z4500⟩,⟨⟨(R (R Z1285 u90 90) u91 91),(R (R (R Z6811 u40 40) u68 68) u104 104),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,(R u113 Z2529 113),Z3561,(R (R (R (R Z4813 u26 26) u72 72) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1504,(R Z6873 u68 68),Z1504,Z1504⟩,(R u113 Z2573 113),Z3645⟩,⟨⟨(R u86 Z281 86),(R (R (R Z5548 u26 26) u90 90) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1833,Z7158,Z1833,Z1833⟩,(R u49 Z2932 49),Z3881⟩,⟨⟨(R u79 Z647 79),(R Z5986 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2131 u106 106),(R (R Z7581 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3192,(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6575 u40 40) u104 104),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2377,(R (R Z7797 u40 40) u104 104),Z2377,Z2377⟩,Z3352,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5139 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1629 u28 28),(R (R Z6985 u40 40) u104 104),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R Z2670 u20 20),Z3710⟩,⟨⟨Z364,(R (R (R Z5575 u26 26) u90 90) u124 124),Z364,Z364⟩,⟨Z1896,(R (R (R Z7250 u40 40) u82 82) u104 104),Z1896,Z1896⟩,(R Z2987 u26 26),(R (R Z3992 u72 72) u87 87)⟩,⟨⟨Z703,(R (R Z6074 u40 40) u104 104),Z703,Z703⟩,⟨Z2203,(R (R Z7705 u40 40) u104 104),Z2203,Z2203⟩,Z3223,(R (R Z4390 u26 26) u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7825 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3455,Z4632⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R Z5427 u26 26) u87 87) u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1751,Z7026,Z1751,Z1751⟩,(R u113 Z2745 113),Z3764⟩,⟨⟨Z455,Z5704,Z455,Z455⟩,⟨Z1956,(R (R Z7291 u82 82) u116 116),Z1956,Z1956⟩,(R u127 Z3061 127),(R Z4046 u72 72)⟩,⟨⟨Z720,Z6166,Z720,Z720⟩,⟨Z2242,(R (R Z7741 u40 40) u104 104),Z2242,Z2242⟩,(R u127 Z3253 127),(R Z4452 u91 91)⟩,⟨⟨Z1141,(R (R Z6727 u46 46) u68 68),Z1141,Z1141⟩,⟨Z2503,(R Z7845 u46 46),Z2503,Z2503⟩,Z3506,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1799,(R Z7124 u46 46),Z1799,Z1799⟩,(R Z2800 u120 120),Z3831⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5784 u124 124),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z2002 u40 40),(R (R (R Z7382 u40 40) u83 83) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3139 63),Z4174⟩,⟨⟨(R u79 Z748 79),Z6326,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2295,Z7761,Z2295,Z2295⟩,(R u63 Z3271 63),(R Z4516 u96 96)⟩,⟨⟨Z1357,(R (R (R Z6841 u40 40) u68 68) u104 104),Z1357,Z1357⟩,(R u113 Z2535 113),Z3601,(R (R (R Z4817 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5105 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6884 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u49 Z2597 49),Z3665⟩,⟨⟨(R u86 Z293 86),(R (R Z5553 u26 26) u90 90),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z7164 u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u113 Z2947 113),Z3885⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u42 Z2139 42),(R (R Z7605 u40 40) u104 104),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R Z3203 u46 46),(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6622,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2384,(R (R Z7801 u40 40) u104 104),Z2384,Z2384⟩,Z3372,Z4576⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5156,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6997 u46 46),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2700,Z3730⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1918,(R Z7256 u82 82),Z1918,Z1918⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z4002 u72 72)⟩,⟨⟨Z707,(R Z6086 u46 46),Z707,Z707⟩,⟨Z2214,(R (R (R Z7715 u40 40) u104 104) u116 116),Z2214,Z2214⟩,Z3228,(R (R Z4407 u26 26) u90 90)⟩,⟨⟨Z1038,(R (R Z6647 u40 40) u104 104),Z1038,Z1038⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7829 u40 40) u46 46) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3464,Z4646⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5472 u87 87),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1760 u106 106),(R Z7032 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2765,Z3773⟩,⟨⟨(R u76 Z486 76),(R Z5716 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1967,(R Z7343 u83 83),Z1967,Z1967⟩,Z3085,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2248,(R (R Z7749 u40 40) u104 104),Z2248,Z2248⟩,(R u127 Z3257 127),(R Z4470 u96 96)⟩,⟨⟨Z1247,(R Z6742 u68 68),Z1247,Z1247⟩,⟨(R u49 Z2510 49),(R Z7852 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3524,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1813,Z7132,Z1813,Z1813⟩,(R u63 Z2826 63),Z3854⟩,⟨⟨(R u76 Z604 76),Z5807,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z2024 u104 104),(R (R Z7437 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3153 127),(R Z4184 u124 124)⟩,⟨⟨(R u79 Z752 79),Z6410,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2321,(R Z7766 u116 116),Z2321,Z2321⟩,(R u127 Z3293 127),(R Z4524 u96 96)⟩,⟨⟨Z1452,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1452,Z1452⟩,Z2541,Z3615,(R (R (R Z4822 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4849 u72 72) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1494,(R (R (R Z6864 u40 40) u68 68) u104 104),Z1494,Z1494⟩,(R u49 Z2546 49),Z3620⟩,⟨⟨Z258,(R (R (R (R Z5540 u26 26) u90 90) u96 96) u124 124),Z258,Z258⟩,⟨Z1820,(R (R Z7145 u40 40) u104 104),Z1820,Z1820⟩,Z2870,Z3866⟩,⟨⟨(R u15 Z621 15),(R (R Z5869 u120 120) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u42 Z2084 42),(R (R (R Z7470 u40 40) u46 46) u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3175,(R Z4324 u87 87)⟩,⟨⟨(R u15 Z761 15),Z6530,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2330,(R (R (R Z7778 u40 40) u46 46) u104 104),Z2330,Z2330⟩,Z3320,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5111 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6907 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2632 113),Z3682⟩,⟨⟨(R u15 Z314 15),(R (R Z5561 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1871,(R (R Z7177 u82 82) u83 83),Z1871,Z1871⟩,(R u113 Z2958 113),(R Z3931 u96 96)⟩,⟨⟨Z679,Z6030,Z679,Z679⟩,⟨(R u42 Z2150 42),(R (R Z7616 u40 40) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3214,(R (R (R Z4379 u26 26) u90 90) u96 96)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z6634 u40 40) u104 104),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2395 u106 106),(R (R Z7818 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3392,Z4600⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5163 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7016 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2727 113),Z3756⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1924,(R (R (R (R Z7274 u40 40) u46 46) u82 82) u104 104),Z1924,Z1924⟩,(R u63 Z3023 63),(R Z4016 u72 72)⟩,⟨⟨Z713,Z6110,Z713,Z713⟩,⟨Z2223,Z7726,Z2223,Z2223⟩,(R u63 Z3241 63),(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6666,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2477 u46 46),(R Z7834 u116 116),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3491,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5518 u26 26) u90 90) u91 91) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1770,(R Z7052 u82 82),Z1770,Z1770⟩,(R Z2778 u22 22),Z3813⟩,⟨⟨(R u15 Z525 15),Z5757,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1973 u104 104),(R Z7356 u83 83),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3124,Z4152⟩,⟨⟨(R u15 Z741 15),(R Z6226 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2259,Z7754,Z2259,Z2259⟩,Z3264,Z4492⟩,⟨⟨(R Z1260 u26 26),(R Z6782 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2526 113),Z3543,(R (R Z4757 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4857 u72 72) u96 96) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1499,(R (R (R Z6868 u40 40) u68 68) u104 104),Z1499,Z1499⟩,(R u49 Z2550 49),Z3641⟩,⟨⟨(R Z271 u22 22),(R (R Z5545 u26 26) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1827,(R (R (R Z7155 u40 40) u104 104) u116 116),Z1827,Z1827⟩,(R u49 Z2920 49),Z3875⟩,⟨⟨(R u15 Z634 15),Z5915,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2109,(R Z7479 u46 46),Z2109,Z2109⟩,Z3186,(R Z4348 u87 87)⟩,⟨⟨(R u15 Z768 15),(R (R Z6543 u40 40) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2345,Z7782,Z2345,Z2345⟩,Z3335,(R (R Z4546 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5118 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6939 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2658,Z3697⟩,⟨⟨(R u79 Z344 79),(R (R Z5572 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1892,(R (R (R Z7220 u40 40) u82 82) u104 104),Z1892,Z1892⟩,(R u42 Z2968 42),Z3954⟩,⟨⟨(R Z694 u46 46),Z6062,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z7693 u46 46),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,Z3219,(R (R Z4386 u26 26) u90 90)⟩,⟨⟨Z934,(R (R (R Z6639 u40 40) u46 46) u104 104),Z934,Z934⟩,⟨(R Z2400 u106 106),(R (R Z7822 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3417,(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u42 Z1723 42),(R (R Z7020 u40 40) u104 104),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u113 Z2738 113),Z3761⟩,⟨⟨(R u65 Z449 65),(R Z5659 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1943,(R Z7282 u82 82),Z1943,Z1943⟩,(R u63 Z3031 63),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z717,(R (R Z6143 u40 40) u104 104),Z717,Z717⟩,⟨Z2238,Z7733,Z2238,Z2238⟩,(R u127 Z3250 127),(R Z4436 u91 91)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z6714 u68 68) u82 82),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2493,(R Z7839 u46 46),Z2493,Z2493⟩,Z3498,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5526 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1789,(R Z7067 u83 83),Z1789,Z1789⟩,(R u86 Z2797 86),Z3826⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5777 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1977,(R (R (R Z7377 u40 40) u83 83) u104 104),Z1977,Z1977⟩,(R u63 Z3128 63),Z4160⟩,⟨⟨(R u79 Z745 79),Z6312,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u76 Z2277 76),Z7758,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u63 Z3268 63),(R Z4502 u120 120)⟩,⟨⟨(R Z1286 u90 90),(R (R (R Z6832 u40 40) u68 68) u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2530 113),Z3579,(R (R (R Z4814 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5102 u26 26) u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1510,(R (R Z6875 u68 68) u116 116),Z1510,Z1510⟩,(R u113 Z2575 113),Z3649⟩,⟨⟨Z282,(R (R (R Z5549 u26 26) u90 90) u124 124),Z282,Z282⟩,⟨Z1834,(R Z7159 u46 46),Z1834,Z1834⟩,(R u113 Z2940 113),Z3882⟩,⟨⟨(R u79 Z648 79),(R Z5998 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2133 u106 106),(R Z7585 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3195,(R (R Z4364 u87 87) u124 124)⟩,⟨⟨Z811,(R (R Z6602 u40 40) u104 104),Z811,Z811⟩,⟨Z2378,(R (R Z7798 u40 40) u104 104),Z2378,Z2378⟩,Z3353,Z4556⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5144 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1630 u24 24),Z6993,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2671 u20 20),Z3718⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5576 u26 26) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1897,(R Z7251 u82 82),Z1897,Z1897⟩,(R (R Z3012 u106 106) u124 124),(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨Z704,(R (R Z6075 u40 40) u104 104),Z704,Z704⟩,⟨Z2210,(R (R Z7712 u40 40) u104 104),Z2210,Z2210⟩,Z3225,(R (R Z4402 u26 26) u90 90)⟩,⟨⟨(R Z941 u20 20),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7826 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3456,Z4634⟩⟩,⟨⟨⟨Z154,(R (R (R (R Z5429 u26 26) u87 87) u90 90) u124 124),Z154,Z154⟩,⟨Z1754,(R Z7027 u46 46),Z1754,Z1754⟩,Z2753,Z3765⟩,⟨⟨Z459,(R Z5706 u120 120),Z459,Z459⟩,⟨Z1957,(R Z7292 u82 82),Z1957,Z1957⟩,(R (R Z3068 u91 91) u124 124),(R Z4048 u72 72)⟩,⟨⟨Z721,(R Z6190 u82 82),Z721,Z721⟩,⟨(R u42 Z2243 42),Z7742,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u127 Z3254 127),(R Z4456 u91 91)⟩,⟨⟨Z1142,(R (R Z6731 u68 68) u82 82),Z1142,Z1142⟩,⟨(R Z2504 u104 104),(R Z7847 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3517,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5531 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1800,Z7127,Z1800,Z1800⟩,Z2806,Z3832⟩,⟨⟨(R u76 Z595 76),Z5785,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z2015,(R Z7387 u83 83),Z2015,Z2015⟩,(R u63 Z3140 63),Z4176⟩,⟨⟨(R u79 Z749 79),(R Z6334 u46 46),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2313,Z7762,Z2313,Z2313⟩,(R u63 Z3272 63),(R Z4518 u96 96)⟩,⟨⟨Z1361,(R Z6842 u68 68),Z1361,Z1361⟩,(R u113 Z2537 113),Z3602,(R (R (R Z4818 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5106 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1534 86),Z6891,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2598 49),Z3668⟩,⟨⟨(R Z295 u72 72),(R (R Z5555 u26 26) u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7166,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u113 Z2952 113),Z3886⟩,⟨⟨(R u79 Z660 79),(R Z6006 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u42 Z2140 42),(R Z7608 u46 46),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3208,(R (R Z4375 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6626,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2388,(R (R Z7802 u40 40) u104 104),Z2388,Z2388⟩,Z3373,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5157,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7000,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2705 49),Z3733⟩,⟨⟨(R u1 Z415 1),(R (R Z5580 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1919,(R (R (R Z7265 u40 40) u82 82) u104 104),Z1919,Z1919⟩,(R (R Z3016 u90 90) u106 106),(R Z4004 u72 72)⟩,⟨⟨Z708,Z6094,Z708,Z708⟩,⟨Z2215,(R (R Z7716 u40 40) u104 104),Z2215,Z2215⟩,Z3229,(R (R Z4408 u26 26) u90 90)⟩,⟨⟨(R Z1045 u22 22),(R (R Z6648 u40 40) u104 104),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3465,Z4648⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5498 u87 87),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1761,(R Z7035 u116 116),Z1761,Z1761⟩,Z2767,Z3774⟩,⟨⟨(R u76 Z496 76),(R (R Z5747 u96 96) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1968,(R Z7345 u83 83),Z1968,Z1968⟩,Z3092,(R Z4140 u91 91)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2250,(R (R (R Z7750 u40 40) u46 46) u104 104),Z2250,Z2250⟩,(R u127 Z3259 127),(R Z4472 u96 96)⟩,⟨⟨Z1248,(R (R Z6744 u46 46) u68 68),Z1248,Z1248⟩,(R u49 Z2518 49),Z3525,(R Z4726 u120 120)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5536 u26 26) u90 90) u96 96),Z244,Z244⟩,⟨Z1814,(R Z7133 u46 46),Z1814,Z1814⟩,(R u127 Z2846 127),Z3858⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z5814 u120 120) u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R Z2025 u104 104),(R Z7441 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3154 127),Z4186⟩,⟨⟨(R u79 Z754 79),(R (R Z6422 u40 40) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2326,(R Z7767 u116 116),Z2326,Z2326⟩,(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z4530 u96 96)⟩,⟨⟨Z1464,(R Z6850 u68 68),Z1464,Z1464⟩,(R u49 Z2542 49),Z3616,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18982 ok18982)
